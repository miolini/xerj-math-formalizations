module

public import Mathlib

/-!
# Gauss's Multiplication Theorem for the Gamma Function

This file formalizes **Gauss's multiplication theorem** (`Q98831`) for the Gamma function:
1. The finite sine product identity:
   `∏ j ∈ Finset.Ico 1 n, Real.sin (j * π / n) = n / 2 ^ (n - 1)`.
2. Real Gauss multiplication theorem (via Bohr-Mollerup log-convexity uniqueness):
   for `n ≥ 1` and `z > 0`,
   `∏ k ∈ Finset.range n, Real.Gamma (z + k / n) = (2 * π) ^ ((n - 1) / 2) * n ^ (1 / 2 - n * z) * Real.Gamma (n * z)`.
3. Complex Gauss multiplication theorem (by analytic continuation off nonpositive rationals `-m / n`):
   for `n ≥ 1` and `z : ℂ` with `∀ m : ℕ, (n : ℂ) * z ≠ -m`,
   `∏ k ∈ Finset.range n, Complex.Gamma (z + k / n) = (2 * π) ^ ((n - 1) / 2) * n ^ (1 / 2 - n * z) * Complex.Gamma (n * z)`.
-/

public section

namespace GaussMultiplication

open Real Complex Filter Topology Finset Polynomial

/-- Finite sine product identity: `∏ j ∈ Ico 1 n, sin (j * π / n) = n / 2 ^ (n - 1)`
for every `n ≥ 1`. -/
theorem prod_sin_nat_div (n : ℕ) (hn : 0 < n) :
    ∏ j ∈ Finset.Ico 1 n, Real.sin ((j : ℝ) * Real.pi / n) = (n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  -- In `ℂ[X]`, `X^n - 1 = ∏ j ∈ range n, (X - ζ^j)` where `ζ = exp (2 * π * I / n)`
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hζ_prim : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hpoly : (Polynomial.X : ℂ[X]) ^ n - 1 =
      ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    have hdvd : (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j))) ∣
        ((Polynomial.X : ℂ[X]) ^ n - 1) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i hi j hj hij
        have hne : ζ ^ i ≠ ζ ^ j := fun heq =>
          hij (hζ_prim.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) heq)
        refine ⟨Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹), -Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹), ?_⟩
        have hsub_ne : ζ ^ j - ζ ^ i ≠ 0 := sub_ne_zero.2 hne.symm
        calc Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹) * (Polynomial.X - Polynomial.C (ζ ^ i)) +
              -Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹) * (Polynomial.X - Polynomial.C (ζ ^ j))
            = Polynomial.C ((ζ ^ j - ζ ^ i)⁻¹ * (ζ ^ j - ζ ^ i)) := by
              rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hsub_ne, map_one]
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm j n,
          pow_mul, hζ_prim.pow_eq_one, one_pow, sub_self]
    obtain ⟨q, hq⟩ := hdvd
    have hmonic_lhs : ((Polynomial.X : ℂ[X]) ^ n - 1).Monic := by
      rw [← Polynomial.C_1]
      exact Polynomial.monic_X_pow_sub_C 1 hn.ne'
    have hmonic_prod : (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdeg_lhs : ((Polynomial.X : ℂ[X]) ^ n - 1).natDegree = n := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [hn]), Polynomial.natDegree_X_pow]
    have hdeg_prod : (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree = n := by
      rw [Polynomial.natDegree_prod _ _ fun j _ => (Polynomial.monic_X_sub_C _).ne_zero]
      trans ∑ _j ∈ Finset.range n, 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        exact Polynomial.natDegree_X_sub_C _
      · simp
    have hprod_ne : (∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j))) ≠ 0 :=
      hmonic_prod.ne_zero
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hmonic_lhs.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [hdeg_lhs, Polynomial.natDegree_mul hprod_ne hq_ne, hdeg_prod] at hdeg
      omega
    have hq_C : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
    have hq_lead : q.leadingCoeff = 1 := by
      have hlead := congrArg Polynomial.leadingCoeff hq
      rw [hmonic_lhs.leadingCoeff, Polynomial.leadingCoeff_mul, hmonic_prod.leadingCoeff,
        one_mul] at hlead
      exact hlead.symm
    have hq_one : q = 1 := by
      rw [hq_C, Polynomial.leadingCoeff_C] at hq_lead
      rw [hq_C, hq_lead, map_one]
    rw [hq, hq_one, mul_one]
  have hgeom : (Polynomial.X : ℂ[X]) ^ n - 1 =
      (Polynomial.X - Polynomial.C 1) * ∑ k ∈ Finset.range n, Polynomial.X ^ k := by
    rw [Polynomial.C_1, ← geom_sum_mul (Polynomial.X : ℂ[X]) n]
    ring
  have hprod_split : ∏ j ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ j)) =
      (Polynomial.X - Polynomial.C 1) * ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    rw [← Finset.prod_range_mul_prod_Ico _ hn]
    simp
  have hcancel : ∑ k ∈ Finset.range n, (Polynomial.X : ℂ[X]) ^ k =
      ∏ j ∈ Finset.Ico 1 n, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
    apply mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1 : ℂ))
    rw [← hgeom, hpoly, hprod_split]
  have heval := congrArg (Polynomial.eval (1 : ℂ)) hcancel
  simp [Polynomial.eval_prod] at heval
  have hterm : ∀ j ∈ Finset.Ico 1 n,
      ‖1 - ζ ^ j‖ = 2 * Real.sin ((j : ℝ) * Real.pi / n) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    let θ : ℝ := (j : ℝ) * Real.pi / n
    have hθ_pos : 0 < θ := div_pos (mul_pos (by exact_mod_cast hj.1) Real.pi_pos) (by positivity)
    have hθ_lt : θ < Real.pi := by
      have hj_lt : (j : ℝ) < n := by exact_mod_cast hj.2
      dsimp only [θ]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    have hζ_pow : ζ ^ j = Complex.exp (2 * θ * Complex.I) := by
      simp only [ζ, ← Complex.exp_natCast_mul, θ]
      congr 1
      push_cast
      ring
    have hfac : 1 - ζ ^ j =
        Complex.exp (θ * Complex.I) * (Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I)) := by
      rw [hζ_pow, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : (θ : ℂ) * Complex.I + -(θ * Complex.I) = 0 := by ring
      have h2 : (θ : ℂ) * Complex.I + θ * Complex.I = 2 * θ * Complex.I := by ring
      rw [h1, h2, Complex.exp_zero]
    rw [hfac, norm_mul]
    have hnorm_e : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]; simp
    have hsin_c : Complex.exp (-(θ * Complex.I)) - Complex.exp (θ * Complex.I) =
        (-2 * Complex.I) * Complex.sin θ := by
      rw [Complex.sin]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hnorm_e, one_mul, hsin_c, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
      Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_of_nonneg hsin_pos.le]
  have hprod_mul : ∏ j ∈ Finset.Ico 1 n, (2 * Real.sin ((j : ℝ) * Real.pi / n)) =
      (2 : ℝ) ^ (n - 1) * ∏ j ∈ Finset.Ico 1 n, Real.sin ((j : ℝ) * Real.pi / n) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  have hnorm' : (n : ℝ) = ∏ j ∈ Finset.Ico 1 n, (2 * Real.sin ((j : ℝ) * Real.pi / n)) := by
    have h1 := congrArg norm heval
    rw [Complex.norm_natCast, norm_prod, Finset.prod_congr rfl hterm] at h1
    exact h1
  rw [hprod_mul] at hnorm'
  have h2_ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  field_simp [h2_ne]
  linarith [hnorm']

/-- Auxiliary function `multGamma n s` whose Bohr-Mollerup uniqueness proves Gauss's
multiplication theorem. -/
noncomputable def multGamma (n : ℕ) (s : ℝ) : ℝ :=
  (∏ k ∈ Finset.range n, Real.Gamma ((s + k) / n)) * (n : ℝ) ^ (s - 1 / 2) /
    (2 * Real.pi) ^ (((n : ℝ) - 1) / 2)

theorem multGamma_add_one (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : s ≠ 0) :
    multGamma n (s + 1) = s * multGamma n s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  simp only [multGamma]
  have hprod_shift : ∏ k ∈ Finset.range n, Real.Gamma ((s + 1 + k) / n) =
      (∏ k ∈ Finset.range n, Real.Gamma ((s + k) / n)) * (s / n) := by
    have h_eq : ∀ k ∈ Finset.range n,
        Real.Gamma ((s + 1 + k) / n) = Real.Gamma ((s + ((k + 1 : ℕ) : ℝ)) / n) := by
      intro k _; congr 2; push_cast; ring
    rw [Finset.prod_congr rfl h_eq]
    have h1 : ∏ k ∈ Finset.range n, Real.Gamma ((s + ((k + 1 : ℕ) : ℝ)) / n) =
        (∏ j ∈ Finset.Ico 1 n, Real.Gamma ((s + j) / n)) * Real.Gamma ((s + n) / n) := by
      have h_rng : ∀ m : ℕ, ∏ k ∈ Finset.range m, Real.Gamma ((s + ((k + 1 : ℕ) : ℝ)) / n) =
          ∏ j ∈ Finset.Ico 1 (m + 1), Real.Gamma ((s + j) / n) := by
        intro m
        rw [Finset.prod_Ico_eq_prod_range]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        refine Finset.prod_congr rfl fun k _ => by ring_nf
      rw [h_rng n, Finset.prod_Ico_succ_top hn]
    have h2 : ∏ k ∈ Finset.range n, Real.Gamma ((s + k) / n) =
        Real.Gamma (s / n) * ∏ j ∈ Finset.Ico 1 n, Real.Gamma ((s + j) / n) := by
      rw [← Finset.prod_range_mul_prod_Ico _ hn]
      simp
    have hG : Real.Gamma ((s + n) / n) = (s / n) * Real.Gamma (s / n) := by
      rw [show (s + n) / n = s / n + 1 by field_simp [hn_ne],
        Real.Gamma_add_one (div_ne_zero hs hn_ne)]
    rw [h1, h2, hG]
    ring
  have hrpow : (n : ℝ) ^ (s + 1 - 1 / 2) = (n : ℝ) * (n : ℝ) ^ (s - 1 / 2) := by
    rw [show s + 1 - 1 / 2 = 1 + (s - 1 / 2) by ring, Real.rpow_add hn_pos, Real.rpow_one]
  rw [hprod_shift, hrpow]
  field_simp [hn_ne]

theorem multGamma_pos (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : 0 < s) : 0 < multGamma n s := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold multGamma
  refine div_pos (mul_pos (Finset.prod_pos fun k _ => ?_) (Real.rpow_pos_of_pos hn_pos _))
    (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
  exact Real.Gamma_pos_of_pos (div_pos (by positivity) hn_pos)

theorem multGamma_one (n : ℕ) (hn : 0 < n) : multGamma n 1 = 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  unfold multGamma
  have hprod_eq : ∏ k ∈ Finset.range n, Real.Gamma ((1 + (k : ℝ)) / n) =
      ∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n) := by
    have h1 : ∏ k ∈ Finset.range n, Real.Gamma ((1 + (k : ℝ)) / n) =
        ∏ j ∈ Finset.Ico 1 (n + 1), Real.Gamma ((j : ℝ) / n) := by
      rw [Finset.prod_Ico_eq_prod_range]
      simp only [Nat.add_sub_cancel]
      refine Finset.prod_congr rfl fun k _ => by congr 2; push_cast; ring
    rw [h1, Finset.prod_Ico_succ_top hn, div_self hn_pos.ne', Real.Gamma_one, mul_one]
  have hP_pos : 0 < ∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n) :=
    Finset.prod_pos fun j hj => by
      rw [Finset.mem_Ico] at hj
      exact Real.Gamma_pos_of_pos (div_pos (by exact_mod_cast hj.1) hn_pos)
  have hP_sq : (∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n)) ^ 2 =
      (2 * Real.pi) ^ (n - 1) / (n : ℝ) := by
    have hflip : ∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n) =
        ∏ j ∈ Finset.Ico 1 n, Real.Gamma (1 - (j : ℝ) / n) := by
      refine Finset.prod_bij (fun j _ => n - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        omega
      · intro j₁ hj₁ j₂ hj₂ heq
        rw [Finset.mem_Ico] at hj₁ hj₂
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        exact ⟨n - j, Finset.mem_Ico.2 ⟨by omega, by omega⟩, Nat.sub_sub_self hj.2.le⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        congr 1
        rw [Nat.cast_sub hj.2.le]
        field_simp [hn_pos.ne']
        ring
    calc (∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n)) ^ 2
        = (∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n)) *
            (∏ j ∈ Finset.Ico 1 n, Real.Gamma (1 - (j : ℝ) / n)) := by
          rw [sq, ← hflip]
      _ = ∏ j ∈ Finset.Ico 1 n, (Real.Gamma ((j : ℝ) / n) * Real.Gamma (1 - (j : ℝ) / n)) := by
          rw [Finset.prod_mul_distrib]
      _ = ∏ j ∈ Finset.Ico 1 n, (Real.pi / Real.sin (Real.pi * ((j : ℝ) / n))) := by
          refine Finset.prod_congr rfl fun j _ => Real.Gamma_mul_Gamma_one_sub _
      _ = (∏ _j ∈ Finset.Ico 1 n, Real.pi) /
            (∏ j ∈ Finset.Ico 1 n, Real.sin ((j : ℝ) * Real.pi / n)) := by
          rw [Finset.prod_div_distrib]
          congr 1
          refine Finset.prod_congr rfl fun j _ => by congr 1; ring
      _ = Real.pi ^ (n - 1) / ((n : ℝ) / (2 : ℝ) ^ (n - 1)) := by
          rw [Finset.prod_const, Nat.card_Ico, prod_sin_nat_div n hn]
      _ = (2 * Real.pi) ^ (n - 1) / (n : ℝ) := by
          rw [mul_pow]
          field_simp [hn_pos.ne']
  have hP_val : ∏ j ∈ Finset.Ico 1 n, Real.Gamma ((j : ℝ) / n) =
      (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    have hRHS_nonneg : 0 ≤ (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) / (n : ℝ) ^ ((1 : ℝ) / 2) := by
      positivity
    rw [← Real.sqrt_sq hP_pos.le, ← Real.sqrt_sq hRHS_nonneg, hP_sq]
    congr 1
    rw [div_pow, ← Real.rpow_natCast ((2 * Real.pi) ^ (((n : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 2)) 2,
      ← Real.rpow_mul hn_pos.le]
    have h1 : (((n : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn]
      simp only [Nat.cast_ofNat]
      ring
    have h2 : ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 := by
      simp only [Nat.cast_ofNat]
      ring
    rw [h1, h2, Real.rpow_natCast, Real.rpow_one]
  rw [hprod_eq, hP_val, show (1 : ℝ) - 1 / 2 = 1 / 2 by ring]
  have h2pi_ne : (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _).ne'
  have hn_rpow_ne : (n : ℝ) ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  field_simp [h2pi_ne, hn_rpow_ne]

theorem multGamma_log_convex_Ioi (n : ℕ) (hn : 0 < n) :
    ConvexOn ℝ (Set.Ioi (0 : ℝ)) (Real.log ∘ multGamma n) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog_eq : Set.EqOn (Real.log ∘ multGamma n)
      (fun s => (∑ k ∈ Finset.range n, Real.log (Real.Gamma ((s + k) / n))) +
        s * Real.log n - ((1 / 2 : ℝ) * Real.log n + (((n : ℝ) - 1) / 2) * Real.log (2 * Real.pi)))
      (Set.Ioi 0) := by
    intro s hs
    rw [Set.mem_Ioi] at hs
    have hprod_pos : 0 < ∏ k ∈ Finset.range n, Real.Gamma ((s + k) / n) :=
      Finset.prod_pos fun k _ => Real.Gamma_pos_of_pos (div_pos (by positivity) hn_pos)
    have hrpow1 : 0 < (n : ℝ) ^ (s - 1 / 2) := Real.rpow_pos_of_pos hn_pos _
    have hrpow2 : 0 < (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) :=
      Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _
    rw [Function.comp_apply, multGamma, Real.log_div (mul_pos hprod_pos hrpow1).ne' hrpow2.ne',
      Real.log_mul hprod_pos.ne' hrpow1.ne',
      Real.log_prod fun k _ => (Real.Gamma_pos_of_pos (div_pos (by positivity) hn_pos)).ne',
      Real.log_rpow hn_pos, Real.log_rpow (mul_pos two_pos Real.pi_pos)]
    ring
  have hsum_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ))
      (fun s => ∑ k ∈ Finset.range n, Real.log (Real.Gamma ((s + k) / n))) := by
    have h_each : ∀ k ∈ Finset.range n,
        ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s => Real.log (Real.Gamma ((s + k) / n))) := by
      intro k _
      refine ConvexOn.subset ?_ (Set.Ioi_subset_Ioi (by linarith [Nat.cast_nonneg (α := ℝ) k] : -(k : ℝ) ≤ 0)) (convex_Ioi 0)
      convert Real.convexOn_log_Gamma.comp_affineMap
        ((DistribSMul.toLinearMap ℝ ℝ (1 / (n : ℝ))).toAffineMap +
          AffineMap.const ℝ ℝ ((k : ℝ) / n)) using 1
      · ext1 s
        simp only [Set.mem_preimage, Set.mem_Ioi, FunLike.coe_add, Pi.add_apply,
          LinearMap.coe_toAffineMap, DistribSMul.toLinearMap_apply, smul_eq_mul,
          AffineMap.const_apply]
        constructor <;> intro h
        · have : 0 < (1 / (n : ℝ)) * s + (k : ℝ) / n := by
            rw [show (1 / (n : ℝ)) * s + (k : ℝ) / n = (s + k) / n by ring]
            exact div_pos (by linarith) hn_pos
          exact this
        · have : 0 < (s + k) / n := by
            rw [show (s + k) / n = (1 / (n : ℝ)) * s + (k : ℝ) / n by ring]
            exact h
          nlinarith [(div_pos_iff_of_pos_right hn_pos).1 this]
      · ext1 s
        simp only [Function.comp_apply, FunLike.coe_add, Pi.add_apply, LinearMap.coe_toAffineMap,
          DistribSMul.toLinearMap_apply, smul_eq_mul, AffineMap.const_apply]
        congr 2; ring
    have h_ind : ∀ m : ℕ, m ≤ n → ConvexOn ℝ (Set.Ioi (0 : ℝ))
        (fun s => ∑ k ∈ Finset.range m, Real.log (Real.Gamma ((s + k) / n))) := by
      intro m hm
      induction m with
      | zero => simpa using (convexOn_const (0 : ℝ) (convex_Ioi (0 : ℝ)))
      | succ m ihm =>
        simp_rw [Finset.sum_range_succ]
        exact (ihm (by omega)).add (h_each m (Finset.mem_range.2 (by omega)))
    exact h_ind n le_rfl
  have hlin_conv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun s => s * Real.log n) := by
    have hn_ge_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simpa only [smul_eq_mul, id_eq, mul_comm (Real.log n)] using
      (convexOn_id (convex_Ioi (0 : ℝ))).smul (Real.log_nonneg hn_ge_one)
  exact ((hsum_conv.add hlin_conv).add_const _).congr (fun s hs => (hlog_eq hs).symm)

theorem multGamma_eq_Gamma (n : ℕ) (hn : 0 < n) {s : ℝ} (hs : 0 < s) :
    multGamma n s = Real.Gamma s :=
  Real.eq_Gamma_of_log_convex (multGamma_log_convex_Ioi n hn)
    (fun hy => multGamma_add_one n hn hy.ne')
    (fun hy => multGamma_pos n hn hy) (multGamma_one n hn) hs

/-- **Gauss's multiplication theorem** (real version, `Q98831`): for `n ≥ 1` and `z > 0`,
`∏ k ∈ Finset.range n, Real.Gamma (z + k / n) = (2 * π) ^ ((n - 1) / 2) * n ^ (1 / 2 - n * z) * Real.Gamma (n * z)`. -/
theorem gauss_multiplication_real (n : ℕ) (hn : 0 < n) {z : ℝ} (hz : 0 < z) :
    ∏ k ∈ Finset.range n, Real.Gamma (z + (k : ℝ) / n) =
      (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 - n * z) *
        Real.Gamma (n * z) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmg := multGamma_eq_Gamma n hn (mul_pos hn_pos hz)
  simp only [multGamma] at hmg
  have harg : ∀ k ∈ Finset.range n, Real.Gamma (((n : ℝ) * z + k) / n) = Real.Gamma (z + k / n) := by
    intro k _; congr 1; field_simp [hn_pos.ne']
  rw [Finset.prod_congr rfl harg] at hmg
  have h2pi_ne : (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _).ne'
  have hrpow_inv : (n : ℝ) ^ ((1 : ℝ) / 2 - n * z) = ((n : ℝ) ^ (n * z - 1 / 2))⁻¹ := by
    rw [← Real.rpow_neg hn_pos.le]
    congr 1; ring
  rw [div_eq_iff h2pi_ne] at hmg
  have hn_rpow_ne : (n : ℝ) ^ (n * z - 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
  have hmg' : ∏ k ∈ Finset.range n, Real.Gamma (z + (k : ℝ) / n) =
      Real.Gamma ((n : ℝ) * z) * (2 * Real.pi) ^ (((n : ℝ) - 1) / 2) /
        (n : ℝ) ^ ((n : ℝ) * z - 1 / 2) :=
    (eq_div_iff hn_rpow_ne).2 hmg
  rw [hmg', hrpow_inv]
  ring

/-- **Gauss's multiplication theorem** (complex analytic continuation version, `Q98831`):
for `n ≥ 1` and every `z : ℂ` off the nonpositive rationals `-m / n` (`m : ℕ`),
`∏ k ∈ Finset.range n, Complex.Gamma (z + k / n) = (2 * π) ^ ((n - 1) / 2) * n ^ (1 / 2 - n * z) * Complex.Gamma (n * z)`. -/
theorem gauss_multiplication_complex (n : ℕ) (hn : 0 < n) {z : ℂ}
    (hz : ∀ m : ℕ, (n : ℂ) * z ≠ -(m : ℂ)) :
    ∏ k ∈ Finset.range n, Complex.Gamma (z + (k : ℂ) / n) =
      (2 * Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) * (n : ℂ) ^ ((1 : ℂ) / 2 - n * z) *
        Complex.Gamma (n * z) := by
  let LHS : ℂ → ℂ := fun w => ∏ k ∈ Finset.range n, Complex.Gamma (w + (k : ℂ) / n)
  let RHS : ℂ → ℂ := fun w =>
    (2 * Real.pi : ℂ) ^ (((n : ℂ) - 1) / 2) * (n : ℂ) ^ ((1 : ℂ) / 2 - n * w) *
      Complex.Gamma (n * w)
  let U : Set ℂ := {w : ℂ | ∀ m : ℕ, (n : ℂ) * w ≠ -(m : ℂ)}
  have hU_open : IsOpen U := by
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    have h_each : ∀ m : ℕ, (w : ℂ) ≠ -(m : ℂ) / n := by
      intro m h
      apply hw m
      rw [h]
      field_simp [hn_ne]
    -- Choose a small ball around `w` avoiding `{-m / n | m : ℕ}`
    let M : ℕ := Nat.ceil (‖(n : ℂ) * w‖) + 1
    let S : Finset ℕ := Finset.range (M + 1)
    let r : ℝ := min (1 / (2 * (n : ℝ))) (S.inf' (Finset.nonempty_range_iff.2 (Nat.succ_ne_zero M))
      fun m => ‖w - (-(m : ℂ) / n)‖)
    have hr_pos : 0 < r := by
      refine lt_min (by positivity) ?_
      rw [Finset.lt_inf'_iff]
      intro m _
      exact norm_pos_iff.2 (sub_ne_zero.2 (h_each m))
    refine ⟨Metric.ball w r, fun u hu m hum => ?_, Metric.isOpen_ball, Metric.mem_ball_self hr_pos⟩
    have hu_eq : u = -(m : ℂ) / n := by
      apply mul_left_cancel₀ hn_ne
      rw [hum]
      field_simp [hn_ne]
    rw [Metric.mem_ball, dist_eq_norm] at hu
    by_cases hm : m ∈ S
    · have hle : r ≤ ‖w - (-(m : ℂ) / n)‖ :=
        (min_le_right _ _).trans (Finset.inf'_le _ hm)
      rw [hu_eq, norm_sub_rev] at hu
      linarith
    · rw [Finset.mem_range, not_lt] at hm
      have hM_ge : ‖(n : ℂ) * w‖ + 1 < m := by
        have h1 : ‖(n : ℂ) * w‖ ≤ Nat.ceil (‖(n : ℂ) * w‖) := Nat.le_ceil _
        have h2 : M + 1 ≤ m := hm
        have h3 : (Nat.ceil (‖(n : ℂ) * w‖) : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : Nat.ceil _ + 2 ≤ m)
        linarith
      have hnorm_diff : ‖(n : ℂ) * w - (-(m : ℂ))‖ < 1 / 2 := by
        have h1 : ‖u - w‖ < 1 / (2 * (n : ℝ)) := lt_of_lt_of_le hu (min_le_left _ _)
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        calc ‖(n : ℂ) * w - (-(m : ℂ))‖ = ‖(n : ℂ) * (w - (-(m : ℂ) / n))‖ := by
              congr 1; field_simp [hn_ne]
          _ = (n : ℝ) * ‖u - w‖ := by
              rw [norm_mul, Complex.norm_natCast, hu_eq, norm_sub_rev]
          _ < (n : ℝ) * (1 / (2 * (n : ℝ))) := mul_lt_mul_of_pos_left h1 hn_pos
          _ = 1 / 2 := by field_simp [hn_pos.ne']
      have htri : (m : ℝ) - ‖(n : ℂ) * w‖ ≤ ‖(n : ℂ) * w - (-(m : ℂ))‖ := by
        calc (m : ℝ) - ‖(n : ℂ) * w‖ = ‖-(m : ℂ)‖ - ‖(n : ℂ) * w‖ := by
              rw [norm_neg, Complex.norm_natCast]
          _ ≤ ‖-(m : ℂ) - (n : ℂ) * w‖ := norm_sub_norm_le _ _
          _ = ‖(n : ℂ) * w - (-(m : ℂ))‖ := norm_sub_rev _ _
      linarith
  have hLHS_diff : DifferentiableOn ℂ LHS U := by
    intro w hw
    have h_ind : ∀ m : ℕ, m ≤ n →
        DifferentiableWithinAt ℂ (fun u => ∏ k ∈ Finset.range m, Complex.Gamma (u + (k : ℂ) / n)) U w := by
      intro m hm
      induction m with
      | zero => simpa using (differentiableWithinAt_const (1 : ℂ))
      | succ m ihm =>
        simp_rw [Finset.prod_range_succ]
        refine (ihm (by omega)).mul ?_
        have hne : ∀ q : ℕ, w + (m : ℂ) / n ≠ -(q : ℂ) := by
          intro q heq
          apply hw (q * n + m)
          have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
          have h1 : (n : ℂ) * (w + (m : ℂ) / n) = (n : ℂ) * w + m := by
            field_simp [hn_ne]
          rw [heq] at h1
          push_cast
          linear_combination -h1
        have hdiff_G : DifferentiableAt ℂ Complex.Gamma (w + (m : ℂ) / n) :=
          Complex.differentiableAt_Gamma _ hne
        exact (hdiff_G.comp w (differentiableAt_id.add_const _)).differentiableWithinAt
    exact h_ind n le_rfl
  have hRHS_diff : DifferentiableOn ℂ RHS U := by
    intro w hw
    have hG : DifferentiableAt ℂ Complex.Gamma ((n : ℂ) * w) :=
      Complex.differentiableAt_Gamma _ (fun m => hw m)
    have hG' : DifferentiableAt ℂ (fun u => Complex.Gamma ((n : ℂ) * u)) w :=
      hG.comp w (differentiableAt_id.const_mul _)
    have hcpow : DifferentiableAt ℂ (fun u => (n : ℂ) ^ ((1 : ℂ) / 2 - (n : ℂ) * u)) w := by
      have hn_slit : (n : ℂ) ∈ Complex.slitPlane := Or.inl (by exact_mod_cast hn)
      exact (differentiableAt_const _).cpow ((differentiableAt_const _).sub
        (differentiableAt_id.const_mul _)) hn_slit
    exact ((differentiableAt_const _).mul hcpow |>.mul hG').differentiableWithinAt
  -- Both sides agree on `(0, ∞)`
  have h_real : ∀ x : ℝ, 0 < x → LHS (x : ℂ) = RHS (x : ℂ) := by
    intro x hx
    have hgm := gauss_multiplication_real n hn hx
    have hL : LHS (x : ℂ) = ((∏ k ∈ Finset.range n, Real.Gamma (x + (k : ℝ) / n) : ℝ) : ℂ) := by
      simp only [LHS, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← Complex.Gamma_ofReal]
      push_cast
      rfl
    have hR : RHS (x : ℂ) = (((2 * Real.pi) ^ (((n : ℝ) - 1) / 2) * (n : ℝ) ^ ((1 : ℝ) / 2 - n * x) *
        Real.Gamma (n * x) : ℝ) : ℂ) := by
      simp only [RHS, Complex.ofReal_mul]
      congr 1
      · congr 1
        · rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
            show (((n : ℂ) - 1) / 2) = ((((n : ℝ) - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi)]
        · rw [show (n : ℂ) ^ ((1 : ℂ) / 2 - (n : ℂ) * (x : ℂ)) =
              ((n : ℝ) : ℂ) ^ (((1 : ℝ) / 2 - (n : ℝ) * x : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_cpow (by positivity : 0 ≤ (n : ℝ))]
      · rw [← Complex.Gamma_ofReal]
        push_cast; rfl
    rw [hL, hR, hgm]
  -- By analyticity on open connected sets `{0 < w.re}`, `{0 < w.im}`, `{w.im < 0}`, `LHS = RHS` off `(-∞, 0]`,
  -- and then by continuity on `U`
  have h_re_pos : Set.EqOn LHS RHS {w : ℂ | 0 < w.re} := by
    have hO : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hC : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
    have hsub : {w : ℂ | 0 < w.re} ⊆ U := by
      intro w (hw : 0 < w.re) m hm
      have hre := congrArg Complex.re hm
      have h1 : ((n : ℂ) * w).re = (n : ℝ) * w.re := by simp
      have h2 : (-(m : ℂ)).re = -(m : ℝ) := by simp
      rw [h1, h2] at hre
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hLHS_an : AnalyticOnNhd ℂ LHS {w : ℂ | 0 < w.re} :=
      (hLHS_diff.mono hsub).analyticOnNhd hO
    have hRHS_an : AnalyticOnNhd ℂ RHS {w : ℂ | 0 < w.re} :=
      (hRHS_diff.mono hsub).analyticOnNhd hO
    refine hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hC (z₀ := (1 : ℂ))
      (by simp) ?_
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hs
    refine ⟨((1 + ε / 2 : ℝ) : ℂ), hball ⟨?_, ?_⟩, h_real _ (by linarith)⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show ((1 + ε / 2 : ℝ) : ℂ) - 1 = ((ε / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_of_nonneg (by positivity)]
      linarith
    · intro h1
      have hre := congrArg Complex.re h1
      simp only [Complex.ofReal_re, Complex.one_re] at hre
      linarith
  have h_im_pos : Set.EqOn LHS RHS {w : ℂ | 0 < w.im} := by
    have hO : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
    have hC : IsPreconnected {w : ℂ | 0 < w.im} := (convex_halfSpace_im_gt 0).isPreconnected
    have hsub : {w : ℂ | 0 < w.im} ⊆ U := by
      intro w (hw : 0 < w.im) m hm
      have him := congrArg Complex.im hm
      have h1 : ((n : ℂ) * w).im = (n : ℝ) * w.im := by simp
      have h2 : (-(m : ℂ)).im = 0 := by simp
      rw [h1, h2] at him
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hLHS_an : AnalyticOnNhd ℂ LHS {w : ℂ | 0 < w.im} :=
      (hLHS_diff.mono hsub).analyticOnNhd hO
    have hRHS_an : AnalyticOnNhd ℂ RHS {w : ℂ | 0 < w.im} :=
      (hRHS_diff.mono hsub).analyticOnNhd hO
    refine hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hC (z₀ := 1 + Complex.I)
      (by simp) ?_
    have hev : ∀ᶠ w in 𝓝 (1 + Complex.I), LHS w = RHS w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (0 : ℝ) < (1 + Complex.I).re)] with w hw
      exact h_re_pos hw
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  -- Now for `z ∈ U`: if `0 < z.re` or `0 < z.im`, done; if `z.im ≤ 0` and `z.re ≤ 0`,
  -- wait: `0 < z.im` is dense in `0 ≤ z.im`! And for `z.im < 0`, use `h_im_neg`!
  have h_im_neg : Set.EqOn LHS RHS {w : ℂ | w.im < 0} := by
    have hO : IsOpen {w : ℂ | w.im < 0} := isOpen_lt Complex.continuous_im continuous_const
    have hC : IsPreconnected {w : ℂ | w.im < 0} := (convex_halfSpace_im_lt 0).isPreconnected
    have hsub : {w : ℂ | w.im < 0} ⊆ U := by
      intro w (hw : w.im < 0) m hm
      have him := congrArg Complex.im hm
      have h1 : ((n : ℂ) * w).im = (n : ℝ) * w.im := by simp
      have h2 : (-(m : ℂ)).im = 0 := by simp
      rw [h1, h2] at him
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      nlinarith
    have hLHS_an : AnalyticOnNhd ℂ LHS {w : ℂ | w.im < 0} :=
      (hLHS_diff.mono hsub).analyticOnNhd hO
    have hRHS_an : AnalyticOnNhd ℂ RHS {w : ℂ | w.im < 0} :=
      (hRHS_diff.mono hsub).analyticOnNhd hO
    refine hLHS_an.eqOn_of_preconnected_of_frequently_eq hRHS_an hC (z₀ := 1 - Complex.I)
      (by simp) ?_
    have hev : ∀ᶠ w in 𝓝 (1 - Complex.I), LHS w = RHS w := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (0 : ℝ) < (1 - Complex.I).re)] with w hw
      exact h_re_pos hw
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  rcases lt_trichotomy z.im 0 with him | him | him
  · exact h_im_neg him
  · -- `z.im = 0`: approach `z` from `z + (1 / (k + 1)) * I` using continuity of `LHS` and `RHS` at `z ∈ U`
    have hLHS_cont : ContinuousAt LHS z := (hLHS_diff.differentiableAt (hU_open.mem_nhds hz)).continuousAt
    have hRHS_cont : ContinuousAt RHS z := (hRHS_diff.differentiableAt (hU_open.mem_nhds hz)).continuousAt
    have hseq : Tendsto (fun k : ℕ => z + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 z) := by
      have hinv : Tendsto (fun k : ℕ => ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
      simpa using tendsto_const_nhds.add hinv
    have heq_seq : ∀ k : ℕ, LHS (z + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) =
        RHS (z + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I) := by
      intro k
      apply h_im_pos
      change 0 < (z + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I).im
      simp only [add_im, mul_I_im, ofReal_re, him, zero_add]
      positivity
    exact tendsto_nhds_unique (hLHS_cont.tendsto.comp hseq)
      ((hRHS_cont.tendsto.comp hseq).congr (fun k => (heq_seq k).symm))
  · exact h_im_pos him

end GaussMultiplication
