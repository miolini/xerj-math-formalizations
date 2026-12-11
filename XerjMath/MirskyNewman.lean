module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mirsky–Newman Theorem

This file formalizes the **Mirsky–Newman theorem** (`Q2993319`): if a finite collection of
arithmetic progressions `a_i + d_i ℤ` (with moduli `d_i ≥ 2`) partitions `ℤ` (a disjoint
covering system), then the largest modulus `d_max` must occur at least twice. In particular,
there is no exact (disjoint) covering system of `ℤ` with distinct moduli `≥ 2`.

The proof evaluates the polynomial generating-function identity
`∑_{i ∈ I} ∑_{m < M / d_i} z^{r_i + m d_i} = ∑_{n < M} z^n` (where `M = lcm_{i ∈ I} d_i`)
at the primitive `d_max`-th root of unity `ζ = exp(2πi / d_max)`. Every progression with
`d_i < d_max` contributes `0`, while each progression with `d_i = d_max` contributes
`(M / d_max) * ζ^{r_i}`, yielding `∑_{d_i = d_max} ζ^{r_i} = 0`, which cannot be a single
nonzero term.

## Main Results

* `MirskyNewman.mirsky_newman_nat`: for a finite disjoint covering of `ℕ` by arithmetic
  progressions `n ≡ r_i [MOD d_i]` with `d_i ≥ 2`, the largest modulus occurs at least twice.
* `MirskyNewman.mirsky_newman`: **Mirsky–Newman theorem** for a finite disjoint covering of `ℤ`
  by congruence classes `n ≡ a_i [ZMOD d_i]` with `d_i ≥ 2`: there exist `i ≠ j` in `I` both
  achieving the maximum modulus.
* `MirskyNewman.mirsky_newman_card`: the number of indices achieving the maximum modulus is
  at least `2`.
* `MirskyNewman.mirsky_newman_not_injOn`: the moduli of a finite disjoint covering of `ℤ`
  (with `d_i ≥ 2`) cannot be pairwise distinct.
* `MirskyNewman.mirsky_newman_fin`: `Fin k`-indexed version stating that if `k ≥ 2` arithmetic
  progressions `a_i + d_i ℤ` (`d_i ≥ 1`) partition `ℤ`, then the largest modulus occurs at least
  twice and `d` is not injective.
-/

public section

namespace MirskyNewman

private lemma exp_two_pi_I_div_pow (D : ℕ) (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) ^ k =
    Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (D : ℂ)) := by
  rw [← Complex.exp_natCast_mul]
  congr 1
  ring

private lemma exp_two_pi_I_div_pow_self {D : ℕ} (hD : D ≠ 0) :
    (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) ^ D = 1 := by
  rw [exp_two_pi_I_div_pow]
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  rw [mul_div_cancel_right₀ _ hD']
  exact Complex.exp_two_pi_mul_I

private lemma exp_two_pi_I_div_pow_ne_one {D k : ℕ} (hk0 : 0 < k) (hkD : k < D) :
    (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) ^ k ≠ 1 := by
  intro h
  rw [exp_two_pi_I_div_pow, Complex.exp_eq_one_iff] at h
  rcases h with ⟨n, hn⟩
  have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  have hD' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (D : ℂ)) =
      (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by
    calc (2 * Real.pi * Complex.I : ℂ) * ((k : ℂ) / (D : ℂ))
        = 2 * Real.pi * Complex.I * (k : ℂ) / (D : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
  have hkd : (k : ℂ) / (D : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI hmul
  have hkd' : (k : ℂ) = (n : ℂ) * (D : ℂ) := (div_eq_iff hD').mp hkd
  have hreal : (k : ℝ) = (n : ℝ) * (D : ℝ) := by
    have := congr_arg Complex.re hkd'
    simpa using this
  have hlt1 : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
  have hlt2 : (k : ℝ) < (D : ℝ) := Nat.cast_lt.mpr hkD
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_lt1 : (n : ℝ) < 1 := by nlinarith
  have hn_ge1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := Int.cast_pos.mp hn_pos
    omega
  have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  linarith

/-- Polynomial generating-function identity for a disjoint covering of `ℕ` by arithmetic
progressions `n % d_i = r_i` (`r_i < d_i`), truncated to any common multiple `M` of the `d_i`. -/
private lemma geom_sum_partition {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (r d : ι → ℕ) (M : ℕ)
    (hr : ∀ i ∈ I, r i < d i)
    (hdM : ∀ i ∈ I, d i ∣ M)
    (hpart : ∀ n : ℕ, ∃! i ∈ I, n % d i = r i)
    (z : ℂ) :
    ∑ i ∈ I, z ^ r i * ∑ m ∈ Finset.range (M / d i), (z ^ d i) ^ m =
    ∑ n ∈ Finset.range M, z ^ n := by
  have hrew :
      ∑ i ∈ I, z ^ r i * ∑ m ∈ Finset.range (M / d i), (z ^ d i) ^ m =
      ∑ x ∈ I.sigma (fun i => Finset.range (M / d i)), z ^ (r x.1 + x.2 * d x.1) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [← pow_mul, ← pow_add, mul_comm (d i) m]
  rw [hrew]
  refine Finset.sum_bij (fun x _ => r x.1 + x.2 * d x.1) ?_ ?_ ?_ ?_
  · intro ⟨i, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    obtain ⟨hi, hm⟩ := hx
    have hri : r i < d i := hr i hi
    have hmul : d i * (M / d i) = M := Nat.mul_div_cancel' (hdM i hi)
    have hle : m + 1 ≤ M / d i := hm
    calc r i + m * d i < d i + m * d i := by omega
      _ = d i * (m + 1) := by ring
      _ ≤ d i * (M / d i) := Nat.mul_le_mul_left (d i) hle
      _ = M := hmul
  · intro ⟨i₁, m₁⟩ hx₁ ⟨i₂, m₂⟩ hx₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hx₁ hx₂
    have hmod1 : (r i₁ + m₁ * d i₁) % d i₁ = r i₁ := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hr i₁ hx₁.1)]
    have hmod2 : (r i₁ + m₁ * d i₁) % d i₂ = r i₂ := by
      rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hr i₂ hx₂.1)]
    obtain ⟨i, _, huniq⟩ := hpart (r i₁ + m₁ * d i₁)
    have hi12 : i₁ = i₂ :=
      (huniq i₁ ⟨hx₁.1, hmod1⟩).trans (huniq i₂ ⟨hx₂.1, hmod2⟩).symm
    subst hi12
    have hdpos : 0 < d i₁ := by have := hr i₁ hx₁.1; omega
    have hm12 : m₁ = m₂ := by
      dsimp only at heq
      have : m₁ * d i₁ = m₂ * d i₁ := by omega
      exact Nat.eq_of_mul_eq_mul_right hdpos this
    subst hm12
    rfl
  · intro n hn
    rw [Finset.mem_range] at hn
    obtain ⟨i, ⟨hi, hmod⟩, _⟩ := hpart n
    have hmul : d i * (M / d i) = M := Nat.mul_div_cancel' (hdM i hi)
    have hdiv_lt : n / d i < M / d i := by
      rw [Nat.div_lt_iff_lt_mul (by have := hr i hi; omega)]
      rw [mul_comm]; rwa [hmul]
    refine ⟨⟨i, n / d i⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_range.mpr hdiv_lt⟩, ?_⟩
    have hdiv := Nat.div_add_mod n (d i)
    rw [hmod] at hdiv
    linarith
  · intro _ _
    rfl

/-- **Roots-of-unity vanishing identity**: in any finite disjoint covering of `ℕ` by arithmetic
progressions `n % d_i = r_i` (`r_i < d_i`, `d_i ≥ 2`), let `D` be the maximum modulus and
`ζ = exp(2πi / D)`. Then `∑_{d_i = D} ζ^{r_i} = 0`. -/
theorem sum_roots_of_unity_max_modulus {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (r d : ι → ℕ) (D : ℕ)
    (hr : ∀ i ∈ I, r i < d i)
    (hd : ∀ i ∈ I, 2 ≤ d i)
    (hD_le : ∀ i ∈ I, d i ≤ D)
    (hD_mem : ∃ i ∈ I, d i = D)
    (hpart : ∀ n : ℕ, ∃! i ∈ I, n % d i = r i) :
    ∑ i ∈ I.filter (fun i => d i = D),
      (Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))) ^ r i = 0 := by
  obtain ⟨i₀, hi₀, hdi₀⟩ := hD_mem
  have hD2 : 2 ≤ D := hdi₀ ▸ hd i₀ hi₀
  have hDpos : 0 < D := by omega
  let M : ℕ := I.lcm d
  have hdM : ∀ i ∈ I, d i ∣ M := fun i hi => Finset.dvd_lcm hi
  have hDM : D ∣ M := hdi₀ ▸ hdM i₀ hi₀
  have hMpos : 0 < M := by
    apply Nat.pos_of_ne_zero
    intro hM0
    have h1 : ∀ i ∈ I, d i ≠ 0 := fun i hi => by have := hd i hi; omega
    have h2 : M ≠ 0 := by
      simp only [M]
      exact Finset.lcm_ne_zero_iff.mpr h1
    exact h2 hM0
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (D : ℂ))
  have hζD : ζ ^ D = 1 := exp_two_pi_I_div_pow_self (by omega)
  have hζM : ζ ^ M = 1 := by
    obtain ⟨k, hk⟩ := hDM
    rw [hk, pow_mul, hζD, one_pow]
  have hζ_ne1 : ζ ≠ 1 := by
    have := exp_two_pi_I_div_pow_ne_one (D := D) (k := 1) (by omega) (by omega)
    simpa using this
  have hRHS : ∑ n ∈ Finset.range M, ζ ^ n = 0 := by
    have hgs := geom_sum_mul ζ M
    rw [hζM, sub_self] at hgs
    exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hζ_ne1)
  have hid := geom_sum_partition I r d M hr hdM hpart ζ
  rw [hRHS] at hid
  have hterm : ∀ i ∈ I,
      ζ ^ r i * ∑ m ∈ Finset.range (M / d i), (ζ ^ d i) ^ m =
      if d i = D then ζ ^ r i * ((M / D : ℕ) : ℂ) else 0 := by
    intro i hi
    split_ifs with hdi
    · rw [hdi, hζD]
      simp
    · have hlt : d i < D := lt_of_le_of_ne (hD_le i hi) hdi
      have hdpos : 0 < d i := by have := hd i hi; omega
      have hne1 : ζ ^ d i ≠ 1 := exp_two_pi_I_div_pow_ne_one hdpos hlt
      have hgs := geom_sum_mul (ζ ^ d i) (M / d i)
      rw [← pow_mul, Nat.mul_div_cancel' (hdM i hi), hζM, sub_self] at hgs
      have hsum0 : ∑ m ∈ Finset.range (M / d i), (ζ ^ d i) ^ m = 0 :=
        (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hne1)
      rw [hsum0, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.sum_mul] at hid
  have hMD_ne : ((M / D : ℕ) : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    have : 0 < M / D := Nat.div_pos (Nat.le_of_dvd hMpos hDM) hDpos
    omega
  exact (mul_eq_zero.mp hid).resolve_right hMD_ne

/-- **Mirsky–Newman Theorem (`ℕ` version)**: if a finite family of arithmetic progressions
`n % d_i = r_i` (`r_i < d_i`, `d_i ≥ 2`) partitions `ℕ`, then the maximum modulus `D` occurs
at least twice. -/
theorem mirsky_newman_nat {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (r d : ι → ℕ)
    (hr : ∀ i ∈ I, r i < d i)
    (hd : ∀ i ∈ I, 2 ≤ d i)
    (hpart : ∀ n : ℕ, ∃! i ∈ I, n % d i = r i) :
    ∃ D : ℕ, (∀ i ∈ I, d i ≤ D) ∧ 2 ≤ (I.filter (fun i => d i = D)).card := by
  have hI_ne : I.Nonempty := by
    obtain ⟨i, ⟨hi, _⟩, _⟩ := hpart 0
    exact ⟨i, hi⟩
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image I d hI_ne
  refine ⟨d i₀, hmax, ?_⟩
  have hsum := sum_roots_of_unity_max_modulus I r d (d i₀) hr hd hmax ⟨i₀, hi₀, rfl⟩ hpart
  have hmem0 : i₀ ∈ I.filter (fun i => d i = d i₀) := Finset.mem_filter.mpr ⟨hi₀, rfl⟩
  have hpos : 1 ≤ (I.filter (fun i => d i = d i₀)).card :=
    Finset.card_pos.mpr ⟨i₀, hmem0⟩
  by_contra hlt
  have hcard1 : (I.filter (fun i => d i = d i₀)).card = 1 := by omega
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
  rw [hj, Finset.sum_singleton] at hsum
  exact pow_ne_zero (r j) (Complex.exp_ne_zero _) hsum

/-- **Mirsky–Newman Theorem (cardinality form on `ℤ`)**: if a finite family of arithmetic
progressions `n ≡ a_i [ZMOD d_i]` with moduli `d_i ≥ 2` partitions `ℤ`, then the maximum
modulus occurs at least twice. -/
theorem mirsky_newman_card {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (a : ι → ℤ) (d : ι → ℕ)
    (hd : ∀ i ∈ I, 2 ≤ d i)
    (hpart : ∀ n : ℤ, ∃! i ∈ I, n ≡ a i [ZMOD (d i : ℤ)]) :
    ∃ D : ℕ, (∀ i ∈ I, d i ≤ D) ∧ 2 ≤ (I.filter (fun i => d i = D)).card := by
  let r : ι → ℕ := fun i => (a i % (d i : ℤ)).toNat
  have hr : ∀ i ∈ I, r i < d i := by
    intro i hi
    have hdpos : (0 : ℤ) < (d i : ℤ) := by have := hd i hi; positivity
    have hlt := Int.emod_lt_of_pos (a i) hdpos
    have hnn := Int.emod_nonneg (a i) (ne_of_gt hdpos)
    dsimp [r]
    omega
  have hpart_nat : ∀ n : ℕ, ∃! i ∈ I, n % d i = r i := by
    intro n
    obtain ⟨i, ⟨hi, hmod⟩, huniq⟩ := hpart (n : ℤ)
    have hiff : ∀ j ∈ I, n % d j = r j ↔ (n : ℤ) ≡ a j [ZMOD (d j : ℤ)] := by
      intro j hj
      have hdpos : (0 : ℤ) < (d j : ℤ) := by have := hd j hj; positivity
      have hnn := Int.emod_nonneg (a j) (ne_of_gt hdpos)
      rw [Int.ModEq]
      constructor
      · intro h
        have hcast : ((n % d j : ℕ) : ℤ) = (r j : ℤ) := congr_arg Nat.cast h
        rw [Int.natCast_emod] at hcast
        dsimp [r] at hcast
        rwa [Int.toNat_of_nonneg hnn] at hcast
      · intro h
        have hcast : ((n % d j : ℕ) : ℤ) = (r j : ℤ) := by
          rw [Int.natCast_emod, h]
          dsimp [r]
          rw [Int.toNat_of_nonneg hnn]
        exact_mod_cast hcast
    refine ⟨i, ⟨hi, (hiff i hi).mpr hmod⟩, fun j ⟨hj, hjmod⟩ =>
      huniq j ⟨hj, (hiff j hj).mp hjmod⟩⟩
  exact mirsky_newman_nat I r d hr hd hpart_nat

/-- **Mirsky–Newman Theorem (`ℤ` form)**: if a finite collection of arithmetic progressions
`n ≡ a_i [ZMOD d_i]` with moduli `d_i ≥ 2` partitions `ℤ`, then there exist two distinct
indices `i ≠ j` in `I` both achieving the maximum modulus. -/
theorem mirsky_newman {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (a : ι → ℤ) (d : ι → ℕ)
    (hd : ∀ i ∈ I, 2 ≤ d i)
    (hpart : ∀ n : ℤ, ∃! i ∈ I, n ≡ a i [ZMOD (d i : ℤ)]) :
    ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ d i = d j ∧ ∀ k ∈ I, d k ≤ d i := by
  obtain ⟨D, hmax, hcard⟩ := mirsky_newman_card I a d hd hpart
  have h1 : 1 < (I.filter (fun i => d i = D)).card := by omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1
  obtain ⟨hiI, hdi⟩ := Finset.mem_filter.mp hi
  obtain ⟨hjI, hdj⟩ := Finset.mem_filter.mp hj
  exact ⟨i, hiI, j, hjI, hij, hdi.trans hdj.symm, fun k hk => hdi ▸ hmax k hk⟩

/-- **Corollary (no disjoint covering system with distinct moduli)**: in any finite disjoint
covering of `ℤ` by arithmetic progressions with moduli `d_i ≥ 2`, the moduli are not pairwise
distinct. -/
theorem mirsky_newman_not_injOn {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (a : ι → ℤ) (d : ι → ℕ)
    (hd : ∀ i ∈ I, 2 ≤ d i)
    (hpart : ∀ n : ℤ, ∃! i ∈ I, n ≡ a i [ZMOD (d i : ℤ)]) :
    ¬ Set.InjOn d I := by
  intro hinj
  obtain ⟨i, hi, j, hj, hij, hdeq, _⟩ := mirsky_newman I a d hd hpart
  exact hij (hinj hi hj hdeq)

/-- **Mirsky–Newman Theorem (`Fin k` form with `k ≥ 2` and `d_i ≥ 1`)**: if `k ≥ 2` arithmetic
progressions `a_i + d_i ℤ` (`d_i ≥ 1`) partition `ℤ`, then the largest modulus occurs at least
twice (and in particular `d` is not injective). -/
theorem mirsky_newman_fin {k : ℕ} (hk : 2 ≤ k) (a : Fin k → ℤ) (d : Fin k → ℕ)
    (hd : ∀ i, 1 ≤ d i)
    (hpart : ∀ n : ℤ, ∃! i : Fin k, n ≡ a i [ZMOD (d i : ℤ)]) :
    (∃ i j : Fin k, i ≠ j ∧ d i = d j ∧ ∀ m : Fin k, d m ≤ d i) ∧
    ¬ Function.Injective d := by
  have hd2 : ∀ i ∈ (Finset.univ : Finset (Fin k)), 2 ≤ d i := by
    intro i _
    by_contra hlt
    have hdi1 : d i = 1 := by have := hd i; omega
    have hj_ex : ∃ j : Fin k, j ≠ i := by
      have h1 : 1 < (Finset.univ : Finset (Fin k)).card := by simp; omega
      obtain ⟨x, _, y, _, hxy⟩ := Finset.one_lt_card.mp h1
      by_cases hxi : x = i
      · exact ⟨y, by rw [← hxi]; exact hxy.symm⟩
      · exact ⟨x, hxi⟩
    obtain ⟨j, hji⟩ := hj_ex
    obtain ⟨m, _, huniq⟩ := hpart (a j)
    have hmi : i = m := huniq i (by dsimp only; rw [hdi1]; exact Int.modEq_one)
    have hmj : j = m := huniq j Int.ModEq.rfl
    exact hji (hmj.trans hmi.symm)
  have hpart' : ∀ n : ℤ, ∃! i ∈ (Finset.univ : Finset (Fin k)), n ≡ a i [ZMOD (d i : ℤ)] := by
    intro n
    obtain ⟨i, hi, huniq⟩ := hpart n
    exact ⟨i, ⟨Finset.mem_univ i, hi⟩, fun j ⟨_, hj⟩ => huniq j hj⟩
  obtain ⟨i, _, j, _, hij, hdeq, hmax⟩ := mirsky_newman Finset.univ a d hd2 hpart'
  refine ⟨⟨i, j, hij, hdeq, fun m => hmax m (Finset.mem_univ m)⟩, ?_⟩
  intro hinj
  exact hij (hinj hdeq)

end MirskyNewman
