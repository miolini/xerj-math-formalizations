module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Behrend's Theorem

This file formalizes **Behrend's theorem** (`Q62051012`) on large subsets of `{0, ..., N - 1}`
without non-trivial three-term arithmetic progressions:

1. `BehrendTheorem.Is3APFree`: `a + c = 2 * b` implies `a = b ∧ b = c`.
2. `BehrendTheorem.spherePoints_ap_free`: lattice points in `{0, ..., m - 1}^d` on a common
   sphere `∑ i, x_i^2 = r` contain no non-trivial 3-term arithmetic progression.
3. `BehrendTheorem.baseEncode_ap`: the base-`2m` encoding maps `{0, ..., m - 1}^d`
   injectively into `{0, ..., (2m)^d - 1}` without carries for `x + z = 2 y`.
4. `BehrendTheorem.behrend_explicit`: pigeonhole over `r ≤ d * m^2` produces a 3-AP-free
   subset `A ⊆ Finset.range ((2 * m)^d)` with `A.card * (d * m^2 + 1) ≥ m^d`.
5. `BehrendTheorem.behrend_theorem`: explicit `N * exp(-c * √(log N))` lower bound for all
   `N ≥ 2`.
-/

public section

namespace BehrendTheorem

/-- A finite set of natural numbers is 3-AP-free if it contains no non-trivial 3-term
arithmetic progression `a + c = 2 * b`. -/
def Is3APFree (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b ∧ b = c

/-- Lattice points in `{0, ..., m - 1}^d` lying on the sphere of squared radius `r`. -/
def spherePoints (m d r : ℕ) : Finset (Fin d → Fin m) :=
  Finset.univ.filter fun x => (∑ i : Fin d, (x i : ℕ) ^ 2) = r

/-- Base-`2m` encoding of a lattice point `x : Fin d → Fin m`. -/
def baseEncode (m d : ℕ) (x : Fin d → Fin m) : ℕ :=
  ∑ i : Fin d, (x i : ℕ) * (2 * m) ^ (i : ℕ)

/-- Strict convexity of `x ↦ ∑ i, x_i^2` implies that `spherePoints m d r` has no
non-trivial 3-term arithmetic progression. -/
theorem spherePoints_ap_free (m d r : ℕ) :
    ∀ x ∈ spherePoints m d r, ∀ y ∈ spherePoints m d r, ∀ z ∈ spherePoints m d r,
      (∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ)) → x = y ∧ y = z := by
  intro x hx y hy z hz hxyz
  simp only [spherePoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy hz
  have hxZ : (∑ i : Fin d, ((x i : ℕ) : ℤ) ^ 2) = (r : ℤ) := by exact_mod_cast hx
  have hyZ : (∑ i : Fin d, ((y i : ℕ) : ℤ) ^ 2) = (r : ℤ) := by exact_mod_cast hy
  have hzZ : (∑ i : Fin d, ((z i : ℕ) : ℤ) ^ 2) = (r : ℤ) := by exact_mod_cast hz
  have hdiff_sq : ∑ i : Fin d, (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 = 0 := by
    have hid : ∑ i : Fin d, (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 =
        2 * ∑ i : Fin d, ((x i : ℕ) : ℤ) ^ 2 +
        2 * ∑ i : Fin d, ((z i : ℕ) : ℤ) ^ 2 -
        4 * ∑ i : Fin d, ((y i : ℕ) : ℤ) ^ 2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : ((x i : ℕ) : ℤ) + ((z i : ℕ) : ℤ) = 2 * ((y i : ℕ) : ℤ) := by
        exact_mod_cast hxyz i
      linarith [sq (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)),
        sq (((x i : ℕ) : ℤ) + ((z i : ℕ) : ℤ)),
        sq ((2 : ℤ) * ((y i : ℕ) : ℤ)),
        show (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 +
          (((x i : ℕ) : ℤ) + ((z i : ℕ) : ℤ)) ^ 2 =
          2 * ((x i : ℕ) : ℤ) ^ 2 + 2 * ((z i : ℕ) : ℤ) ^ 2 by ring,
        show (((x i : ℕ) : ℤ) + ((z i : ℕ) : ℤ)) ^ 2 = 4 * ((y i : ℕ) : ℤ) ^ 2 by
          rw [hi]; ring]
    rw [hid, hxZ, hyZ, hzZ]
    ring
  have hzero : ∀ i ∈ (Finset.univ : Finset (Fin d)),
      (((x i : ℕ) : ℤ) - ((z i : ℕ) : ℤ)) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp hdiff_sq
  have hxz : x = z := by
    ext i
    have hi := sq_eq_zero_iff.mp (hzero i (Finset.mem_univ i))
    have h1 : (x i : ℕ) = (z i : ℕ) := by omega
    exact h1
  subst hxz
  have hxy : x = y := by
    ext i
    have hi := hxyz i
    omega
  exact ⟨hxy, hxy.symm⟩

private lemma baseEncode_succ (m d : ℕ) (x : Fin (d + 1) → Fin m) :
    baseEncode m (d + 1) x =
      (x 0 : ℕ) + (2 * m) * baseEncode m d (fun i => x i.succ) := by
  simp only [baseEncode, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']
  ring

/-- The base-`2m` encoding of any `x : Fin d → Fin m` is strictly less than `(2 * m) ^ d`
when `m ≥ 1`. -/
theorem baseEncode_lt {m d : ℕ} (hm : 0 < m) (x : Fin d → Fin m) :
    baseEncode m d x < (2 * m) ^ d := by
  induction d with
  | zero => simp [baseEncode]
  | succ d ih =>
    rw [baseEncode_succ, pow_succ']
    have hx0 : (x 0 : ℕ) < m := (x 0).2
    have hrest : baseEncode m d (fun i => x i.succ) < (2 * m) ^ d := ih _
    nlinarith

/-- Base-`2m` encoding preserves the 3-AP equation without carries. -/
theorem baseEncode_ap {m d : ℕ} (x y z : Fin d → Fin m)
    (h : baseEncode m d x + baseEncode m d z = 2 * baseEncode m d y) :
    ∀ i : Fin d, (x i : ℕ) + (z i : ℕ) = 2 * (y i : ℕ) := by
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    rw [baseEncode_succ, baseEncode_succ, baseEncode_succ] at h
    have hx0 : (x 0 : ℕ) < m := (x 0).2
    have hy0 : (y 0 : ℕ) < m := (y 0).2
    have hz0 : (z 0 : ℕ) < m := (z 0).2
    have hmod : ((x 0 : ℕ) + (z 0 : ℕ)) % (2 * m) = (2 * (y 0 : ℕ)) % (2 * m) := by
      have h1 : (x 0 : ℕ) + (z 0 : ℕ) +
          (2 * m) * (baseEncode m d (fun i => x i.succ) + baseEncode m d (fun i => z i.succ)) =
          2 * (y 0 : ℕ) + (2 * m) * (2 * baseEncode m d (fun i => y i.succ)) := by
        linarith
      have hmod1 := congr_arg (· % (2 * m)) h1
      simpa [Nat.add_mul_mod_self_left] using hmod1
    have h0 : (x 0 : ℕ) + (z 0 : ℕ) = 2 * (y 0 : ℕ) := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod
    have hm_pos : 0 < 2 * m := by omega
    have htail : baseEncode m d (fun i => x i.succ) + baseEncode m d (fun i => z i.succ) =
        2 * baseEncode m d (fun i => y i.succ) := by
      nlinarith
    intro i
    refine Fin.cases h0 (fun j => ih (fun k => x k.succ) (fun k => y k.succ)
      (fun k => z k.succ) htail j) i

/-- Base-`2m` encoding is injective on `Fin d → Fin m`. -/
theorem baseEncode_inj (m d : ℕ) : Function.Injective (baseEncode m d) := by
  intro x z hxz
  have hap := baseEncode_ap x x z (by omega)
  ext i
  have hi := hap i
  omega

/-- Explicit finite Behrend construction: for any `m ≥ 1` and `d : ℕ`, there exists a
3-AP-free subset `A ⊆ Finset.range ((2 * m) ^ d)` with `A.card * (d * m ^ 2 + 1) ≥ m ^ d`. -/
theorem behrend_explicit {m : ℕ} (hm : 0 < m) (d : ℕ) :
    ∃ A ⊆ Finset.range ((2 * m) ^ d), Is3APFree A ∧
      m ^ d ≤ A.card * (d * m ^ 2 + 1) := by
  have hsum : ∑ r ∈ Finset.range (d * m ^ 2 + 1), (spherePoints m d r).card = m ^ d := by
    have hpart : Finset.biUnion (Finset.range (d * m ^ 2 + 1)) (spherePoints m d) =
        (Finset.univ : Finset (Fin d → Fin m)) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, spherePoints, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      refine ⟨∑ i : Fin d, (x i : ℕ) ^ 2, ?_, rfl⟩
      have hle : ∀ i ∈ (Finset.univ : Finset (Fin d)), (x i : ℕ) ^ 2 ≤ m ^ 2 := by
        intro i _
        exact Nat.pow_le_pow_left (x i).2.le 2
      have hsum_le : (∑ i : Fin d, (x i : ℕ) ^ 2) ≤ ∑ _i : Fin d, m ^ 2 :=
        Finset.sum_le_sum hle
      simpa using Nat.lt_succ_of_le hsum_le
    have hdisj : Set.PairwiseDisjoint (Finset.range (d * m ^ 2 + 1)) (spherePoints m d) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [spherePoints, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      exact hne (hx₁.symm.trans hx₂)
    rw [← Finset.card_biUnion hdisj, hpart, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hex : ∃ r ∈ Finset.range (d * m ^ 2 + 1),
      m ^ d ≤ (spherePoints m d r).card * (d * m ^ 2 + 1) := by
    by_contra hnone
    push Not at hnone
    have hlt : (∑ r ∈ Finset.range (d * m ^ 2 + 1), (spherePoints m d r).card) *
        (d * m ^ 2 + 1) < (d * m ^ 2 + 1) * m ^ d := by
      rw [Finset.sum_mul]
      calc
        ∑ r ∈ Finset.range (d * m ^ 2 + 1), (spherePoints m d r).card * (d * m ^ 2 + 1)
          < ∑ _r ∈ Finset.range (d * m ^ 2 + 1), m ^ d :=
            Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero _))
              hnone
        _ = (d * m ^ 2 + 1) * m ^ d := by simp
    rw [hsum] at hlt
    nlinarith
  rcases hex with ⟨r, _, hr⟩
  let S := spherePoints m d r
  let A := S.image (baseEncode m d)
  refine ⟨A, ?_, ?_, ?_⟩
  · intro a ha
    rw [Finset.mem_image] at ha
    rcases ha with ⟨x, _, rfl⟩
    rw [Finset.mem_range]
    exact baseEncode_lt hm x
  · intro a ha b hb c hc habc
    rw [Finset.mem_image] at ha hb hc
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rcases hc with ⟨z, hz, rfl⟩
    have hxyz := spherePoints_ap_free m d r x hx y hy z hz (baseEncode_ap x y z habc)
    rw [hxyz.1, hxyz.2]
    exact ⟨rfl, rfl⟩
  · rw [Finset.card_image_of_injective S (baseEncode_inj m d)]
    exact hr

/-- **Behrend's theorem**: there exist constants `c₁ > 0` and `c₂ > 0` such that for every
`N ≥ 2`, there is a 3-AP-free subset `A ⊆ Finset.range N` with
`(A.card : ℝ) ≥ c₁ * N * Real.exp (-c₂ * Real.sqrt (Real.log N))`. -/
theorem behrend_theorem :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ N : ℕ, 2 ≤ N →
      ∃ A ⊆ Finset.range N, Is3APFree A ∧
        c₁ * (N : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log N)) ≤ (A.card : ℝ) := by
  refine ⟨(1 : ℝ) / 55, by positivity, 4 + Real.log 4, by positivity, fun N hN => ?_⟩
  by_cases hsmall : N < 55
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_singleton] at ha
      subst ha
      rw [Finset.mem_range]
      omega
    · intro a ha b hb c hc _
      rw [Finset.mem_singleton] at ha hb hc
      exact ⟨ha.trans hb.symm, hb.trans hc.symm⟩
    · have hN_le : (N : ℝ) ≤ 55 := by exact_mod_cast hsmall.le
      have hexp_le : Real.exp (-(4 + Real.log 4) * Real.sqrt (Real.log N)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ 4 + Real.log 4 := by positivity
        have h2 : 0 ≤ Real.sqrt (Real.log N) := Real.sqrt_nonneg _
        nlinarith
      have hcard : (({0} : Finset ℕ).card : ℝ) = 1 := by simp
      rw [hcard]
      calc
        (1 : ℝ) / 55 * (N : ℝ) * Real.exp (-(4 + Real.log 4) * Real.sqrt (Real.log N))
          ≤ (1 : ℝ) / 55 * 55 * 1 := by gcongr
        _ = 1 := by norm_num
  · push Not at hsmall
    have hN55 : (55 : ℝ) ≤ N := by exact_mod_cast hsmall
    have hL4 : 4 ≤ Real.log N := by
      have hexp4 : Real.exp 4 < 55 := by
        have h := Real.exp_one_lt_d9
        calc
          Real.exp 4 = Real.exp (4 * 1) := by ring_nf
          _ = (Real.exp 1) ^ 4 := Real.exp_natCast_mul 4 1
          _ < (2.7182818286 : ℝ) ^ 4 := by gcongr
          _ < 55 := by norm_num
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith
    let L : ℝ := Real.log N
    let s : ℝ := Real.sqrt L
    have hs2 : 2 ≤ s := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    let d : ℕ := Nat.floor s
    have hd2 : 2 ≤ d := Nat.le_floor hs2
    have hd_le : (d : ℝ) ≤ s := Nat.floor_le (Real.sqrt_nonneg _)
    have hs_lt_d : s - 1 < (d : ℝ) := Nat.sub_one_lt_floor s
    let x : ℝ := Real.exp s / 2
    have hx2 : 2 ≤ x := by
      have hexp2 : (4 : ℝ) ≤ Real.exp s := by
        have h2s : (4 : ℝ) < Real.exp 2 := by
          have h1 := Real.exp_one_gt_d9
          calc
            (4 : ℝ) < (2.7182818283 : ℝ) ^ 2 := by norm_num
            _ < (Real.exp 1) ^ 2 := by gcongr
            _ = Real.exp 2 := by rw [← Real.exp_natCast_mul]; norm_num
        exact h2s.le.trans (Real.exp_le_exp.mpr hs2)
      dsimp only [x]
      linarith
    let m : ℕ := Nat.floor x
    have hm2 : 2 ≤ m := Nat.le_floor hx2
    have hm_pos : 0 < m := by omega
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_div_le_m : x / 2 ≤ (m : ℝ) := by
      have h1 : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
      linarith
    have h2m_pow_le : (2 * m) ^ d ≤ N := by
      suffices h : ((2 * m : ℕ) : ℝ) ^ d ≤ (N : ℝ) by exact_mod_cast h
      have h2m_le : ((2 * m : ℕ) : ℝ) ≤ Real.exp s := by
        push_cast
        dsimp only [x] at hm_le
        linarith
      calc
        ((2 * m : ℕ) : ℝ) ^ d ≤ (Real.exp s) ^ d := by gcongr
        _ = Real.exp ((d : ℝ) * s) := by rw [← Real.exp_natCast_mul]
        _ ≤ Real.exp (s * s) := by gcongr
        _ = Real.exp L := by rw [Real.mul_self_sqrt (by linarith)]
        _ = N := Real.exp_log (by linarith)
    rcases behrend_explicit hm_pos d with ⟨A, hA_sub, hA_ap, hA_card⟩
    refine ⟨A, hA_sub.trans (Finset.range_mono h2m_pow_le), hA_ap, ?_⟩
    have hA_cardR : (m : ℝ) ^ d ≤ (A.card : ℝ) * ((d : ℝ) * (m : ℝ) ^ 2 + 1) := by
      exact_mod_cast hA_card
    have hden_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) ^ 2 + 1 := by positivity
    have hden_le : (d : ℝ) * (m : ℝ) ^ 2 + 1 ≤ Real.exp (3 * s) := by
      have hm_le_exp : (m : ℝ) ≤ Real.exp s / 2 := hm_le
      have h1 : (d : ℝ) * (m : ℝ) ^ 2 + 1 ≤ 2 * (d : ℝ) * (m : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) * (m : ℝ) ^ 2 := by
          have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm_pos
          nlinarith
        linarith
      have h2 : 2 * (d : ℝ) * (m : ℝ) ^ 2 ≤ (s / 2) * Real.exp (2 * s) := by
        calc
          2 * (d : ℝ) * (m : ℝ) ^ 2 ≤ 2 * s * (Real.exp s / 2) ^ 2 := by gcongr
          _ = (s / 2) * (Real.exp s) ^ 2 := by ring
          _ = (s / 2) * Real.exp (2 * s) := by rw [← Real.exp_natCast_mul]; ring_nf
      have h3 : s / 2 ≤ Real.exp s := by
        have hs_exp : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
        linarith
      calc
        (d : ℝ) * (m : ℝ) ^ 2 + 1 ≤ (s / 2) * Real.exp (2 * s) := h1.trans h2
        _ ≤ Real.exp s * Real.exp (2 * s) := by gcongr
        _ = Real.exp (3 * s) := by rw [← Real.exp_add]; ring_nf
    have hnum_ge : (N : ℝ) * Real.exp (-(1 + Real.log 4) * s) ≤ (m : ℝ) ^ d := by
      have hm_ge : Real.exp s / 4 ≤ (m : ℝ) := by
        dsimp only [x] at hx_div_le_m
        linarith
      have h4pow : (4 : ℝ) ^ d ≤ Real.exp (Real.log 4 * s) := by
        calc
          (4 : ℝ) ^ d = (Real.exp (Real.log 4)) ^ d := by rw [Real.exp_log (by norm_num)]
          _ = Real.exp ((d : ℝ) * Real.log 4) := (Real.exp_natCast_mul d (Real.log 4)).symm
          _ ≤ Real.exp (s * Real.log 4) := by gcongr
          _ = Real.exp (Real.log 4 * s) := by ring_nf
      have hN_le_exp : (N : ℝ) * Real.exp (-s) ≤ Real.exp ((d : ℝ) * s) := by
        have hN_eq : (N : ℝ) = Real.exp (s * s) := by
          rw [Real.mul_self_sqrt (by linarith), Real.exp_log (by linarith)]
        rw [hN_eq, ← Real.exp_add]
        gcongr
        nlinarith
      calc
        (N : ℝ) * Real.exp (-(1 + Real.log 4) * s)
          = ((N : ℝ) * Real.exp (-s)) / Real.exp (Real.log 4 * s) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
            ring_nf
        _ ≤ Real.exp ((d : ℝ) * s) / (4 : ℝ) ^ d := by
            gcongr
        _ = (Real.exp s / 4) ^ d := by
            rw [div_pow, ← Real.exp_natCast_mul]
        _ ≤ (m : ℝ) ^ d := by gcongr
    have hfinal : (1 : ℝ) / 55 * (N : ℝ) * Real.exp (-(4 + Real.log 4) * s) ≤
        (m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2 + 1) := by
      calc
        (1 : ℝ) / 55 * (N : ℝ) * Real.exp (-(4 + Real.log 4) * s)
          ≤ (N : ℝ) * Real.exp (-(4 + Real.log 4) * s) := by
            gcongr
            linarith
        _ = ((N : ℝ) * Real.exp (-(1 + Real.log 4) * s)) / Real.exp (3 * s) := by
            rw [div_eq_mul_inv, ← Real.exp_neg, mul_assoc, ← Real.exp_add]
            ring_nf
        _ ≤ (m : ℝ) ^ d / ((d : ℝ) * (m : ℝ) ^ 2 + 1) := by
            gcongr
    rw [le_div_iff₀ hden_pos] at hfinal
    nlinarith

end BehrendTheorem

end
