module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.GCD.Basic

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star of David Theorem (Gould 1972)

This file formalizes **Gould's Star of David theorem** (`Q7601243`) for binomial coefficients
in Pascal's triangle: for all integers `n, k : ℕ` with `1 ≤ k` and `k + 1 ≤ n`, the six
neighbors of `C(n, k)` form two interlocking triangles
* `A = {C(n - 1, k - 1), C(n, k + 1), C(n + 1, k)}`
* `B = {C(n - 1, k), C(n + 1, k + 1), C(n, k - 1)}`

which satisfy:
1. **Product identity** (`StarOfDavid.starOfDavid_prod`):
   `C(n - 1, k - 1) * C(n, k + 1) * C(n + 1, k) = C(n - 1, k) * C(n + 1, k + 1) * C(n, k - 1)`.
2. **Star of David GCD theorem** (`StarOfDavid.starOfDavid_gcd`):
   `Nat.gcd (C(n - 1, k - 1)) (Nat.gcd (C(n, k + 1)) (C(n + 1, k))) =`
   `Nat.gcd (C(n - 1, k)) (Nat.gcd (C(n + 1, k + 1)) (C(n, k - 1)))`.
3. **LCM non-equality** (`StarOfDavid.starOfDavid_lcm_ne`):
   Unlike `Nat.gcd`, the corresponding `Nat.lcm` equality does *not* hold in general;
   at `(n, k) = (6, 2)`, `lcm(C(5, 1), C(6, 3), C(7, 2)) = 420 ≠ 210 = lcm(C(5, 2), C(7, 3), C(6, 1))`.
-/

public section

namespace StarOfDavid

/-- **Star of David Product Identity**:
For all `n, k : ℕ` with `1 ≤ k` and `k + 1 ≤ n`,
`C(n - 1, k - 1) * C(n, k + 1) * C(n + 1, k) = C(n - 1, k) * C(n + 1, k + 1) * C(n, k - 1)`. -/
theorem starOfDavid_prod {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Nat.choose (n - 1) (k - 1) * Nat.choose n (k + 1) * Nat.choose (n + 1) k =
    Nat.choose (n - 1) k * Nat.choose (n + 1) (k + 1) * Nat.choose n (k - 1) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r, n = (k' + 1) + (r + 1) := ⟨n - (k' + 2), by omega⟩
  subst hr
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k' ≤ k' + (r + 1))
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : k' + 2 ≤ k' + 1 + (r + 1))
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : k' + 1 ≤ k' + 1 + (r + 1) + 1)
  have h4 := Nat.choose_mul_factorial_mul_factorial (by omega : k' + 1 ≤ k' + (r + 1))
  have h5 := Nat.choose_mul_factorial_mul_factorial (by omega : k' + 2 ≤ k' + 1 + (r + 1) + 1)
  have h6 := Nat.choose_mul_factorial_mul_factorial (by omega : k' ≤ k' + 1 + (r + 1))
  have hpos : Nat.factorial k' * Nat.factorial (r + 1) * Nat.factorial (k' + 2) *
      Nat.factorial r * Nat.factorial (k' + 1) * Nat.factorial (r + 2) ≠ 0 := by
    repeat apply mul_ne_zero
    all_goals exact Nat.factorial_ne_zero _
  apply mul_right_cancel₀ hpos
  have hL :
      (Nat.choose (k' + 1 + (r + 1) - 1) (k' + 1 - 1) *
        Nat.choose (k' + 1 + (r + 1)) (k' + 1 + 1) *
        Nat.choose (k' + 1 + (r + 1) + 1) (k' + 1)) *
        (Nat.factorial k' * Nat.factorial (r + 1) * Nat.factorial (k' + 2) *
          Nat.factorial r * Nat.factorial (k' + 1) * Nat.factorial (r + 2)) =
      Nat.factorial (k' + (r + 1)) * Nat.factorial (k' + 1 + (r + 1)) *
        Nat.factorial (k' + 1 + (r + 1) + 1) := by
    have ha : k' + 1 + (r + 1) - 1 = k' + (r + 1) := by omega
    have hb : k' + 1 - 1 = k' := by omega
    have hc : k' + (r + 1) - k' = r + 1 := by omega
    have hd : k' + 1 + (r + 1) - (k' + 2) = r := by omega
    have he : k' + 1 + (r + 1) + 1 - (k' + 1) = r + 2 := by omega
    rw [ha, hb]
    rw [hc] at h1
    rw [hd] at h2
    rw [he] at h3
    calc (Nat.choose (k' + (r + 1)) k' * Nat.choose (k' + 1 + (r + 1)) (k' + 2) *
            Nat.choose (k' + 1 + (r + 1) + 1) (k' + 1)) *
            (Nat.factorial k' * Nat.factorial (r + 1) * Nat.factorial (k' + 2) *
              Nat.factorial r * Nat.factorial (k' + 1) * Nat.factorial (r + 2))
        = (Nat.choose (k' + (r + 1)) k' * Nat.factorial k' * Nat.factorial (r + 1)) *
            (Nat.choose (k' + 1 + (r + 1)) (k' + 2) * Nat.factorial (k' + 2) * Nat.factorial r) *
            (Nat.choose (k' + 1 + (r + 1) + 1) (k' + 1) * Nat.factorial (k' + 1) *
              Nat.factorial (r + 2)) := by ring
      _ = Nat.factorial (k' + (r + 1)) * Nat.factorial (k' + 1 + (r + 1)) *
            Nat.factorial (k' + 1 + (r + 1) + 1) := by
          rw [h1, h2, h3]
  have hR :
      (Nat.choose (k' + 1 + (r + 1) - 1) (k' + 1) *
        Nat.choose (k' + 1 + (r + 1) + 1) (k' + 1 + 1) *
        Nat.choose (k' + 1 + (r + 1)) (k' + 1 - 1)) *
        (Nat.factorial k' * Nat.factorial (r + 1) * Nat.factorial (k' + 2) *
          Nat.factorial r * Nat.factorial (k' + 1) * Nat.factorial (r + 2)) =
      Nat.factorial (k' + (r + 1)) * Nat.factorial (k' + 1 + (r + 1)) *
        Nat.factorial (k' + 1 + (r + 1) + 1) := by
    have ha : k' + 1 + (r + 1) - 1 = k' + (r + 1) := by omega
    have hb : k' + 1 - 1 = k' := by omega
    have hc : k' + (r + 1) - (k' + 1) = r := by omega
    have hd : k' + 1 + (r + 1) + 1 - (k' + 2) = r + 1 := by omega
    have he : k' + 1 + (r + 1) - k' = r + 2 := by omega
    rw [ha, hb]
    rw [hc] at h4
    rw [hd] at h5
    rw [he] at h6
    calc (Nat.choose (k' + (r + 1)) (k' + 1) * Nat.choose (k' + 1 + (r + 1) + 1) (k' + 2) *
            Nat.choose (k' + 1 + (r + 1)) k') *
            (Nat.factorial k' * Nat.factorial (r + 1) * Nat.factorial (k' + 2) *
              Nat.factorial r * Nat.factorial (k' + 1) * Nat.factorial (r + 2))
        = (Nat.choose (k' + (r + 1)) (k' + 1) * Nat.factorial (k' + 1) * Nat.factorial r) *
            (Nat.choose (k' + 1 + (r + 1) + 1) (k' + 2) * Nat.factorial (k' + 2) *
              Nat.factorial (r + 1)) *
            (Nat.choose (k' + 1 + (r + 1)) k' * Nat.factorial k' * Nat.factorial (r + 2)) := by ring
      _ = Nat.factorial (k' + (r + 1)) * Nat.factorial (k' + 1 + (r + 1)) *
            Nat.factorial (k' + 1 + (r + 1) + 1) := by
          rw [h4, h5, h6]; ring
  exact hL.trans hR.symm

/-- Factorization of a sum: `min (v_p x) (v_p y) ≤ v_p (x + y)`, with equality when `v_p x ≠ v_p y`. -/
private lemma min_factorization_le_add {p x y : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    min (x.factorization p) (y.factorization p) ≤ (x + y).factorization p := by
  have hxy : x + y ≠ 0 := by omega
  rw [← hp.pow_dvd_iff_le_factorization hxy]
  exact dvd_add
    ((hp.pow_dvd_iff_le_factorization hx).mpr (min_le_left _ _))
    ((hp.pow_dvd_iff_le_factorization hy).mpr (min_le_right _ _))

private lemma factorization_add_eq_left_of_lt {p x y : ℕ} (hp : p.Prime)
    (hx : x ≠ 0) (hy : y ≠ 0) (hlt : x.factorization p < y.factorization p) :
    (x + y).factorization p = x.factorization p := by
  have hle : x.factorization p ≤ (x + y).factorization p := by
    have := min_factorization_le_add hp hx hy
    rwa [min_eq_left (le_of_lt hlt)] at this
  have hnot : ¬ (x.factorization p + 1 ≤ (x + y).factorization p) := by
    intro hle1
    have hdvd_sum : p ^ (x.factorization p + 1) ∣ x + y :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mpr hle1
    have hdvd_y : p ^ (x.factorization p + 1) ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy).mpr hlt
    have hdvd_x : p ^ (x.factorization p + 1) ∣ x := (Nat.dvd_add_left hdvd_y).mp hdvd_sum
    have hle_x := (hp.pow_dvd_iff_le_factorization hx).mp hdvd_x
    omega
  omega

private lemma factorization_succ_eq_zero {p x : ℕ} (hp : p.Prime)
    (hx : 1 ≤ x.factorization p) :
    (x + 1).factorization p = 0 := by
  by_contra hne
  have h1 : 1 ≤ (x + 1).factorization p := by omega
  have hdvd1 : p ∣ x := by
    simpa using (hp.pow_dvd_iff_le_factorization (by intro h0; subst h0; simp at hx)).mpr hx
  have hdvd2 : p ∣ x + 1 := by
    simpa using (hp.pow_dvd_iff_le_factorization (by omega)).mpr h1
  have hdvd : p ∣ 1 := (Nat.dvd_add_right hdvd1).mp hdvd2
  exact hp.not_dvd_one hdvd

private lemma dvd_of_one_le_fact {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (h : 1 ≤ x.factorization p) : p ∣ x := by
  simpa using (hp.pow_dvd_iff_le_factorization hx).mpr h

private lemma one_le_fact_of_dvd {p x : ℕ} (hp : p.Prime) (hx : x ≠ 0)
    (h : p ∣ x) : 1 ≤ x.factorization p :=
  (hp.pow_dvd_iff_le_factorization hx).mp (by simpa using h)

private lemma choose_ne_zero {n k : ℕ} (h : k ≤ n) : Nat.choose n k ≠ 0 :=
  Nat.ne_of_gt (Nat.choose_pos h)

/-- Helper: `n * C(n - 1, k - 1) = k * C(n, k)`? No, `(n) * C(n - 1, k - 1) = k * C(n, k)`.
Wait: let's prove the 6 exact scaling identities relating the 6 Star-of-David entries to
`M = C(n, k)`! -/
private lemma six_scaling_identities {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    let n := k + r
    let M := Nat.choose n k
    (n * Nat.choose (n - 1) (k - 1) = k * M) ∧
    ((k + 1) * Nat.choose n (k + 1) = r * M) ∧
    ((r + 1) * Nat.choose (n + 1) k = (n + 1) * M) ∧
    (n * Nat.choose (n - 1) k = r * M) ∧
    ((k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * M) ∧
    ((r + 1) * Nat.choose n (k - 1) = k * M) := by
  intro n M
  have h_a1 : n * Nat.choose (n - 1) (k - 1) = k * M := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have h := Nat.add_one_mul_choose_eq (k' + (r' + 1)) k'
    have hn1 : k' + 1 + r' = k' + (r' + 1) := by omega
    have hn2 : k' + (r' + 1) + 1 = k' + 1 + (r' + 1) := by omega
    dsimp [n, M]
    rw [hn1, ← hn2]
    linarith
  have h_a2 : (k + 1) * Nat.choose n (k + 1) = r * M := by
    have h := Nat.choose_succ_right_eq n k
    have hnr : n - k = r := by omega
    rw [hnr] at h
    linarith
  have h_a3 : (r + 1) * Nat.choose (n + 1) k = (n + 1) * M := by
    have h := Nat.choose_succ_right_eq (n + 1) r
    have hsym1 : Nat.choose (n + 1) (r + 1) = Nat.choose (n + 1) k := by
      rw [← Nat.choose_symm (by omega : r + 1 ≤ n + 1)]
      congr 1; omega
    have hsym2 : Nat.choose (n + 1) r = Nat.choose (n + 1) (k + 1) := by
      rw [← Nat.choose_symm (by omega : r ≤ n + 1)]
      congr 1; omega
    have hnr : n + 1 - r = k + 1 := by omega
    rw [hsym1, hsym2, hnr] at h
    have h_m : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * M := by
      have hm := Nat.add_one_mul_choose_eq n k
      linarith
    linarith
  have h_b1 : n * Nat.choose (n - 1) k = r * M := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : n - (k - 1) = r + 1 := by omega
    -- Easier: `n * C(n-1, k) = (n - k) * C(n, k)`!
    have hm := Nat.add_one_mul_choose_eq (n - 1) k
    have hnp : n - 1 + 1 = n := by omega
    -- Wait: `(n - 1 + 1) * C(n - 1, k) = (n - k) * C(n, k)` is from `Nat.choose_succ_right_eq` on `n - r`
    have hsym1 : Nat.choose (n - 1) k = Nat.choose (n - 1) (r - 1) := by
      rw [← Nat.choose_symm (by omega : k ≤ n - 1)]
      congr 1; omega
    have hsym2 : M = Nat.choose n r := by
      dsimp [M]; rw [← Nat.choose_symm (by omega : k ≤ n)]; congr 1; omega
    have hm2 := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
    have hrp : r - 1 + 1 = r := by omega
    rw [hnp, hrp, ← hsym1, ← hsym2] at hm2
    linarith
  have h_b2 : (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * M := by
    have hm := Nat.add_one_mul_choose_eq n k
    linarith
  have h_b3 : (r + 1) * Nat.choose n (k - 1) = k * M := by
    have h := Nat.choose_succ_right_eq n (k - 1)
    have h1 : k - 1 + 1 = k := by omega
    have h2 : n - (k - 1) = r + 1 := by omega
    rw [h1, h2] at h
    linarith
  exact ⟨h_a1, h_a2, h_a3, h_b1, h_b2, h_b3⟩

/-- **Star of David GCD Theorem**:
For all `n, k : ℕ` with `1 ≤ k` and `k + 1 ≤ n`,
`gcd(C(n - 1, k - 1), C(n, k + 1), C(n + 1, k)) = gcd(C(n - 1, k), C(n + 1, k + 1), C(n, k - 1))`. -/
theorem starOfDavid_gcd {n k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) :
    Nat.gcd (Nat.choose (n - 1) (k - 1)) (Nat.gcd (Nat.choose n (k + 1)) (Nat.choose (n + 1) k)) =
    Nat.gcd (Nat.choose (n - 1) k) (Nat.gcd (Nat.choose (n + 1) (k + 1)) (Nat.choose n (k - 1))) := by
  obtain ⟨r, hr, rfl⟩ : ∃ r, 1 ≤ r ∧ n = k + r := ⟨n - k, by omega, by omega⟩
  let a₁ := Nat.choose (k + r - 1) (k - 1)
  let a₂ := Nat.choose (k + r) (k + 1)
  let a₃ := Nat.choose (k + r + 1) k
  let b₁ := Nat.choose (k + r - 1) k
  let b₂ := Nat.choose (k + r + 1) (k + 1)
  let b₃ := Nat.choose (k + r) (k - 1)
  have ha₁ : a₁ ≠ 0 := choose_ne_zero (by omega)
  have ha₂ : a₂ ≠ 0 := choose_ne_zero (by omega)
  have ha₃ : a₃ ≠ 0 := choose_ne_zero (by omega)
  have hb₁ : b₁ ≠ 0 := choose_ne_zero (by omega)
  have hb₂ : b₂ ≠ 0 := choose_ne_zero (by omega)
  have hb₃ : b₃ ≠ 0 := choose_ne_zero (by omega)
  have hgL : Nat.gcd a₁ (Nat.gcd a₂ a₃) ≠ 0 := by
    intro h0; exact ha₁ (Nat.gcd_eq_zero_iff.mp h0).1
  have hgR : Nat.gcd b₁ (Nat.gcd b₂ b₃) ≠ 0 := by
    intro h0; exact hb₁ (Nat.gcd_eq_zero_iff.mp h0).1
  apply Nat.eq_of_factorization_eq hgL hgR
  intro p
  by_cases hp : p.Prime
  · have hgcd23L : Nat.gcd a₂ a₃ ≠ 0 := fun h0 => ha₂ (Nat.gcd_eq_zero_iff.mp h0).1
    have hgcd23R : Nat.gcd b₂ b₃ ≠ 0 := fun h0 => hb₂ (Nat.gcd_eq_zero_iff.mp h0).1
    rw [Nat.factorization_gcd ha₁ hgcd23L, Nat.factorization_gcd ha₂ ha₃,
      Nat.factorization_gcd hb₁ hgcd23R, Nat.factorization_gcd hb₂ hb₃]
    simp only [Finsupp.inf_apply]
    let M := Nat.choose (k + r) k
    have hM : M ≠ 0 := choose_ne_zero (by omega)
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := six_scaling_identities hk hr
    have hk0 : k ≠ 0 := by omega
    have hr0 : r ≠ 0 := by omega
    have hkr0 : k + r ≠ 0 := by omega
    have hfa₁ : (k + r).factorization p + a₁.factorization p = k.factorization p + M.factorization p := by
      have := congr_arg (fun x => x.factorization p) s1
      rwa [Nat.factorization_mul hkr0 ha₁, Nat.factorization_mul hk0 hM] at this
    have hfa₂ : (k + 1).factorization p + a₂.factorization p = r.factorization p + M.factorization p := by
      have := congr_arg (fun x => x.factorization p) s2
      rwa [Nat.factorization_mul (Nat.succ_ne_zero k) ha₂, Nat.factorization_mul hr0 hM] at this
    have hfa₃ : (r + 1).factorization p + a₃.factorization p = (k + r + 1).factorization p + M.factorization p := by
      have := congr_arg (fun x => x.factorization p) s3
      rwa [Nat.factorization_mul (Nat.succ_ne_zero r) ha₃, Nat.factorization_mul (Nat.succ_ne_zero _) hM] at this
    have hfb₁ : (k + r).factorization p + b₁.factorization p = r.factorization p + M.factorization p := by
      have := congr_arg (fun x => x.factorization p) s4
      rwa [Nat.factorization_mul hkr0 hb₁, Nat.factorization_mul hr0 hM] at this
    have hfb₂ : (k + 1).factorization p + b₂.factorization p = (k + r + 1).factorization p + M.factorization p := by
      have := congr_arg (fun x => x.factorization p) s5
      rwa [Nat.factorization_mul (Nat.succ_ne_zero k) hb₂, Nat.factorization_mul (Nat.succ_ne_zero _) hM] at this
    have hfb₃ : (r + 1).factorization p + b₃.factorization p = k.factorization p + M.factorization p := by
      have := congr_arg (fun x => x.factorization p) s6
      rwa [Nat.factorization_mul (Nat.succ_ne_zero r) hb₃, Nat.factorization_mul hk0 hM] at this
    -- Move to `ℤ` so we can reason uniformly about `α - u`, etc.
    let α : ℤ := (k.factorization p : ℤ)
    let β : ℤ := (r.factorization p : ℤ)
    let γ : ℤ := ((k + 1).factorization p : ℤ)
    let δ : ℤ := ((r + 1).factorization p : ℤ)
    let u : ℤ := ((k + r).factorization p : ℤ)
    let w : ℤ := ((k + r + 1).factorization p : ℤ)
    let m : ℤ := (M.factorization p : ℤ)
    zify
    have ha1_eq : (a₁.factorization p : ℤ) = m + α - u := by linarith
    have ha2_eq : (a₂.factorization p : ℤ) = m + β - γ := by linarith
    have ha3_eq : (a₃.factorization p : ℤ) = m + w - δ := by linarith
    have hb1_eq : (b₁.factorization p : ℤ) = m + β - u := by linarith
    have hb2_eq : (b₂.factorization p : ℤ) = m + w - γ := by linarith
    have hb3_eq : (b₃.factorization p : ℤ) = m + α - δ := by linarith
    rw [ha1_eq, ha2_eq, ha3_eq, hb1_eq, hb2_eq, hb3_eq]
    have hα_γ : α = 0 ∨ γ = 0 := by
      by_cases h : k.factorization p = 0
      · left; exact Int.ofNat_eq_zero.mpr h
      · right; exact Int.ofNat_eq_zero.mpr (factorization_succ_eq_zero hp (by omega))
    have hβ_δ : β = 0 ∨ δ = 0 := by
      by_cases h : r.factorization p = 0
      · left; exact Int.ofNat_eq_zero.mpr h
      · right; exact Int.ofNat_eq_zero.mpr (factorization_succ_eq_zero hp (by omega))
    have hu_w : u = 0 ∨ w = 0 := by
      by_cases h : (k + r).factorization p = 0
      · left; exact Int.ofNat_eq_zero.mpr h
      · right; exact Int.ofNat_eq_zero.mpr (factorization_succ_eq_zero hp (by omega))
    have huv_min : min α β ≤ u := by
      have h := min_factorization_le_add hp hk0 hr0
      dsimp only [α, β, u]; omega
    have huv_lt1 : α < β → u = α := fun h => by
      have h1 := factorization_add_eq_left_of_lt hp hk0 hr0 (by dsimp only [α, β] at h; omega)
      dsimp only [α, u]; omega
    have huv_lt2 : β < α → u = β := fun h => by
      have h1 := factorization_add_eq_left_of_lt hp hr0 hk0 (by dsimp only [α, β] at h; omega)
      rw [add_comm] at h1
      dsimp only [β, u]; omega
    have hw_min1 : min γ β ≤ w := by
      have h := min_factorization_le_add hp (by omega : k + 1 ≠ 0) hr0
      rw [show k + 1 + r = k + r + 1 by omega] at h
      dsimp only [γ, β, w]; omega
    have hw_lt1 : γ < β → w = γ := fun h => by
      have h1 := factorization_add_eq_left_of_lt hp (by omega : k + 1 ≠ 0) hr0
        (by dsimp only [γ, β] at h; omega)
      rw [show k + 1 + r = k + r + 1 by omega] at h1
      dsimp only [γ, w]; omega
    have hw_lt2 : β < γ → w = β := fun h => by
      have h1 := factorization_add_eq_left_of_lt hp hr0 (by omega : k + 1 ≠ 0)
        (by dsimp only [γ, β] at h; omega)
      rw [show r + (k + 1) = k + r + 1 by omega] at h1
      dsimp only [β, w]; omega
    have hw_min2 : min α δ ≤ w := by
      have h := min_factorization_le_add hp hk0 (by omega : r + 1 ≠ 0)
      rw [show k + (r + 1) = k + r + 1 by omega] at h
      dsimp only [α, δ, w]; omega
    have hw_lt3 : α < δ → w = α := fun h => by
      have h1 := factorization_add_eq_left_of_lt hp hk0 (by omega : r + 1 ≠ 0)
        (by dsimp only [α, δ] at h; omega)
      rw [show k + (r + 1) = k + r + 1 by omega] at h1
      dsimp only [α, w]; omega
    have hw_lt4 : δ < α → w = δ := fun h => by
      have h1 := factorization_add_eq_left_of_lt hp (by omega : r + 1 ≠ 0) hk0
        (by dsimp only [α, δ] at h; omega)
      rw [show r + 1 + k = k + r + 1 by omega] at h1
      dsimp only [δ, w]; omega
    -- Nonnegativity of `α, β, γ, δ, u, w`
    have hnn_α : 0 ≤ α := Int.natCast_nonneg _
    have hnn_β : 0 ≤ β := Int.natCast_nonneg _
    have hnn_γ : 0 ≤ γ := Int.natCast_nonneg _
    have hnn_δ : 0 ≤ δ := Int.natCast_nonneg _
    have hnn_u : 0 ≤ u := Int.natCast_nonneg _
    have hnn_w : 0 ≤ w := Int.natCast_nonneg _
    -- Case split on which of `u, γ, δ` are `> 0`:
    by_cases hu0 : u = 0 <;> by_cases hγ0 : γ = 0 <;> by_cases hδ0 : δ = 0
    · -- All three `u = γ = δ = 0`
      simp only [hu0, hγ0, hδ0, sub_zero]
      omega
    · -- `u = 0, γ = 0, δ > 0` => `β = 0`
      have hβ0 : β = 0 := hβ_δ.resolve_right hδ0
      simp only [hu0, hγ0, hβ0, sub_zero, add_zero]
      by_cases hαδ : α < δ
      · have hwα : w = α := hw_lt3 hαδ
        omega
      · have hle : δ ≤ α := by omega
        have hwδ : δ ≤ w := by
          have := hw_min2
          rw [min_eq_right hle] at this
          exact this
        omega
    · -- `u = 0, γ > 0, δ = 0` => `α = 0`
      have hα0 : α = 0 := hα_γ.resolve_right hγ0
      simp only [hu0, hδ0, hα0, sub_zero, add_zero]
      by_cases hβγ : β < γ
      · have hwβ : w = β := hw_lt2 hβγ
        omega
      · have hle : γ ≤ β := by omega
        have hwγ : γ ≤ w := by
          have := hw_min1
          rw [min_eq_left hle] at this
          exact this
        omega
    · -- `u = 0, γ > 0, δ > 0` => `α = 0, β = 0, w = 0`
      have hα0 : α = 0 := hα_γ.resolve_right hγ0
      have hβ0 : β = 0 := hβ_δ.resolve_right hδ0
      have hw0 : w = 0 := by
        -- `k + r + 1 ≡ -1 (mod p)`? Actually `γ > 0, δ > 0` => `k + 1` and `r + 1` div by `p`, so `w = 0`!
        by_contra hw_ne
        have hp1 : p ∣ k + 1 :=
          dvd_of_one_le_fact hp (Nat.succ_ne_zero k) (by dsimp [γ] at hγ0; omega)
        have hp2 : p ∣ r + 1 :=
          dvd_of_one_le_fact hp (Nat.succ_ne_zero r) (by dsimp [δ] at hδ0; omega)
        have hp3 : p ∣ k + r + 1 :=
          dvd_of_one_le_fact hp (Nat.succ_ne_zero _) (by dsimp [w] at hw_ne; omega)
        have hp_sum : p ∣ (k + 1) + (r + 1) := dvd_add hp1 hp2
        have h1 : p ∣ 1 := by
          have heq : (k + 1) + (r + 1) = (k + r + 1) + 1 := by omega
          rw [heq] at hp_sum
          exact (Nat.dvd_add_right hp3).mp hp_sum
        exact hp.not_dvd_one h1
      simp only [hu0, hα0, hβ0, hw0, add_zero, sub_zero]
    · -- `u > 0, γ = 0, δ = 0` => `w = 0`
      have hw0 : w = 0 := hu_w.resolve_left hu0
      simp only [hγ0, hδ0, hw0, sub_zero, add_zero]
      by_cases hαβ : α < β
      · have huα : u = α := huv_lt1 hαβ
        omega
      · by_cases hβα : β < α
        · have huβ : u = β := huv_lt2 hβα
          omega
        · have hαβ_eq : α = β := by omega
          have hu_ge : α ≤ u := by
            have := huv_min
            rw [← hαβ_eq, min_self] at this
            exact this
          omega
    · -- `u > 0, γ = 0, δ > 0` => `β = 0, w = 0`, and `p ∣ k + r`, `p ∣ r + 1` => `p ∣ k - 1`... wait: `p ∤ k`!
      have hβ0 : β = 0 := hβ_δ.resolve_right hδ0
      have hw0 : w = 0 := hu_w.resolve_left hu0
      have hα0 : α = 0 := by
        by_contra hα_ne
        have hp1 : p ∣ k := dvd_of_one_le_fact hp hk0 (by dsimp [α] at hα_ne; omega)
        have hp2 : p ∣ k + r := dvd_of_one_le_fact hp hkr0 (by dsimp [u] at hu0; omega)
        have hp_r : p ∣ r := (Nat.dvd_add_right hp1).mp hp2
        have hβ_pos : 1 ≤ r.factorization p := one_le_fact_of_dvd hp hr0 hp_r
        dsimp [β] at hβ0; omega
      simp only [hγ0, hα0, hβ0, hw0, add_zero, sub_zero]
    · -- `u > 0, γ > 0, δ = 0` => `α = 0, β = 0, w = 0`
      have hα0 : α = 0 := hα_γ.resolve_right hγ0
      have hw0 : w = 0 := hu_w.resolve_left hu0
      have hβ0 : β = 0 := by
        by_contra hβ_ne
        have hp1 : p ∣ r := dvd_of_one_le_fact hp hr0 (by dsimp [β] at hβ_ne; omega)
        have hp2 : p ∣ k + r := dvd_of_one_le_fact hp hkr0 (by dsimp [u] at hu0; omega)
        have hp_k : p ∣ k := (Nat.dvd_add_left hp1).mp hp2
        have hα_pos : 1 ≤ k.factorization p := one_le_fact_of_dvd hp hk0 hp_k
        dsimp [α] at hα0; omega
      simp only [hδ0, hα0, hβ0, hw0, add_zero, sub_zero]
    · -- `u > 0, γ > 0, δ > 0` => `α = 0, β = 0, w = 0`
      have hα0 : α = 0 := hα_γ.resolve_right hγ0
      have hβ0 : β = 0 := hβ_δ.resolve_right hδ0
      have hw0 : w = 0 := hu_w.resolve_left hu0
      simp only [hα0, hβ0, hw0, add_zero]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Counterexample to the Star of David LCM equality**:
Unlike `Nat.gcd`, the `Nat.lcm` equality does not hold in general; for `(n, k) = (6, 2)`,
`lcm(C(5, 1), C(6, 3), C(7, 2)) = 420 ≠ 210 = lcm(C(5, 2), C(7, 3), C(6, 1))`. -/
theorem starOfDavid_lcm_ne :
    Nat.lcm (Nat.choose (6 - 1) (2 - 1)) (Nat.lcm (Nat.choose 6 (2 + 1)) (Nat.choose (6 + 1) 2)) ≠
    Nat.lcm (Nat.choose (6 - 1) 2) (Nat.lcm (Nat.choose (6 + 1) (2 + 1)) (Nat.choose 6 (2 - 1))) := by
  decide

end StarOfDavid
