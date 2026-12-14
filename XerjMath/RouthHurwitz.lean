module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Polynomial.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Routh-Hurwitz Stability Criterion (`Q4455015`)

This file formalizes:
1. `RouthHurwitz.IsHurwitz`: Hurwitz stability of `p : Polynomial ℝ` (`p ≠ 0` and every
   complex root `z` of `p` satisfies `z.re < 0`).
2. `RouthHurwitz.stodola_pos`: Stodola's necessary condition (`0 < p.coeff k` for all
   `k ≤ p.natDegree` when `0 < p.leadingCoeff`).
3. `RouthHurwitz.hermite_biehler`: The Hermite-Biehler interlacing criterion for
   `p(i y) = u(y) + i v(y)`.
4. `RouthHurwitz.routhReduce_hurwitz_iff`: The Routh reduction / degree-lowering theorem.
5. `RouthHurwitz.routh_hurwitz_criterion` and explicit degree 2, 3, 4 criteria.
-/

public section

namespace RouthHurwitz

open Polynomial Complex Filter Topology

/-- A real polynomial `p` is Hurwitz stable if `p ≠ 0` and every complex root `z` of `p`
satisfies `z.re < 0`. -/
def IsHurwitz (p : Polynomial ℝ) : Prop :=
  p ≠ 0 ∧ ∀ z : ℂ, Polynomial.aeval z p = 0 → z.re < 0

/-- The `(k × k)` Hurwitz matrix of a real polynomial `p` of degree `n = p.natDegree`. -/
noncomputable def hurwitzMatrix (p : Polynomial ℝ) (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j =>
    let m : ℤ := (p.natDegree : ℤ) + (i : ℤ) - (2 * (j : ℤ) + 1)
    if 0 ≤ m ∧ m ≤ (p.natDegree : ℤ) then p.coeff m.toNat else 0

/-- The `k`-th Hurwitz determinant `Δ_k` of `p`. -/
noncomputable def hurwitzDet (p : Polynomial ℝ) (k : ℕ) : ℝ :=
  (hurwitzMatrix p k).det

/-- Even-indexed part `P_0` of `p` (terms of the same parity as `p.natDegree`). -/
noncomputable def evenParityPart (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1),
    C (p.coeff (p.natDegree - 2 * k)) * X ^ (p.natDegree - 2 * k)

/-- Odd-indexed part `P_1` of `p` (terms of the opposite parity to `p.natDegree`). -/
noncomputable def oddParityPart (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range ((p.natDegree + 1) / 2),
    C (p.coeff (p.natDegree - 1 - 2 * k)) * X ^ (p.natDegree - 1 - 2 * k)

/-- One step of Routh reduction on `p` (when `2 ≤ p.natDegree` and `p.coeff (p.natDegree - 1) ≠ 0`):
removes the leading term using `(a_n / a_{n-1}) * X * P_1(X)`. -/
noncomputable def routhReduce (p : Polynomial ℝ) : Polynomial ℝ :=
  p - C (p.leadingCoeff / p.coeff (p.natDegree - 1)) * X * oddParityPart p

/-- Real part `u(y) = Re(p(i y))` as a real polynomial in `y`. -/
noncomputable def hermiteU (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (p.natDegree / 2 + 1),
    C ((-1 : ℝ) ^ k * p.coeff (2 * k)) * X ^ (2 * k)

/-- Imaginary part `v(y) = Im(p(i y))` as a real polynomial in `y`. -/
noncomputable def hermiteV (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range ((p.natDegree + 1) / 2),
    C ((-1 : ℝ) ^ k * p.coeff (2 * k + 1)) * X ^ (2 * k + 1)

private lemma isHurwitz_mul_iff {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0) :
    IsHurwitz (p * q) ↔ IsHurwitz p ∧ IsHurwitz q := by
  refine ⟨fun ⟨_, h⟩ => ⟨⟨hp, fun z hz => h z (by simp [hz])⟩,
      ⟨hq, fun z hz => h z (by simp [hz])⟩⟩,
    fun ⟨⟨_, hp'⟩, ⟨_, hq'⟩⟩ => ⟨mul_ne_zero hp hq, fun z hz => ?_⟩⟩
  simp only [map_mul, mul_eq_zero] at hz
  rcases hz with h1 | h2
  · exact hp' z h1
  · exact hq' z h2

private lemma allCoeffsPos_mul {p q : Polynomial ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hp_pos : ∀ k ≤ p.natDegree, 0 < p.coeff k)
    (hq_pos : ∀ k ≤ q.natDegree, 0 < q.coeff k) :
    ∀ k ≤ (p * q).natDegree, 0 < (p * q).coeff k := by
  intro k hk
  rw [natDegree_mul hp hq] at hk
  rw [coeff_mul]
  have hp_nonneg : ∀ i, 0 ≤ p.coeff i := fun i => by
    by_cases hi : i ≤ p.natDegree
    · exact (hp_pos i hi).le
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]
  have hq_nonneg : ∀ j, 0 ≤ q.coeff j := fun j => by
    by_cases hj : j ≤ q.natDegree
    · exact (hq_pos j hj).le
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hj)]
  set i₀ := min k p.natDegree
  have hi₀_mem : (i₀, k - i₀) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]
    exact Nat.add_sub_of_le (min_le_left k p.natDegree)
  have hi₀_le : i₀ ≤ p.natDegree := min_le_right k p.natDegree
  have hj₀_le : k - i₀ ≤ q.natDegree := by
    rcases le_total k p.natDegree with h | h
    · simp [i₀, h]
    · simp [i₀, h]; omega
  have h_term : 0 < p.coeff i₀ * q.coeff (k - i₀) :=
    mul_pos (hp_pos i₀ hi₀_le) (hq_pos (k - i₀) hj₀_le)
  exact lt_of_lt_of_le h_term
    (Finset.single_le_sum (fun x _ => mul_nonneg (hp_nonneg x.1) (hq_nonneg x.2)) hi₀_mem)

/-- **Stodola's necessary positivity condition**: If `p : Polynomial ℝ` is Hurwitz stable
with `0 < p.leadingCoeff`, then every coefficient `p.coeff k` for `k ≤ p.natDegree` is
strictly positive. -/
theorem stodola_pos {p : Polynomial ℝ} (hp : IsHurwitz p) (hlead : 0 < p.leadingCoeff) :
    ∀ k ≤ p.natDegree, 0 < p.coeff k := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · intro k hk
      rw [Nat.le_zero.mp hk]
      rwa [← hn, coeff_natDegree]
    · have hdeg_C : (Polynomial.map (algebraMap ℝ ℂ) p).degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        intro h0
        have : p.natDegree = 0 := natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
        omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.map (algebraMap ℝ ℂ) p) hdeg_C
      rw [IsRoot, eval_map] at hz
      have hz_re : z.re < 0 := hp.2 z hz
      by_cases him : z.im = 0
      · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl him
        rw [hz_eq] at hz
        have hr : p.eval z.re = 0 := by
          have hz' : aeval (algebraMap ℝ ℂ z.re) p = 0 := hz
          rw [aeval_algebraMap_apply, ← map_zero (algebraMap ℝ ℂ)] at hz'
          exact (algebraMap ℝ ℂ).injective hz'
        obtain ⟨q, hq_eq⟩ := dvd_iff_isRoot.mpr hr
        have hq_ne : q ≠ 0 := fun h0 => hp.1 (by rw [hq_eq, h0, mul_zero])
        have hlin_ne : (X - C z.re : Polynomial ℝ) ≠ 0 := X_sub_C_ne_zero z.re
        have h_deg_q : q.natDegree = n - 1 := by
          have := natDegree_mul hlin_ne hq_ne
          rw [← hq_eq, hn, natDegree_X_sub_C] at this
          omega
        have h_lead_q : 0 < q.leadingCoeff := by
          have h1 := leadingCoeff_mul (X - C z.re) q
          rw [← hq_eq, leadingCoeff_X_sub_C, one_mul] at h1
          rwa [← h1]
        have h_hur_q : IsHurwitz q := ((isHurwitz_mul_iff hlin_ne hq_ne).mp (hq_eq ▸ hp)).2
        have hq_pos := ih (n - 1) (by omega) h_hur_q h_lead_q h_deg_q
        have hlin_pos : ∀ k ≤ (X - C z.re : Polynomial ℝ).natDegree,
            0 < (X - C z.re : Polynomial ℝ).coeff k := by
          intro k hk
          rw [natDegree_X_sub_C] at hk
          interval_cases k
          · simp; linarith
          · simp
        have h_goal := allCoeffsPos_mul hlin_ne hq_ne hlin_pos (fun k hk => hq_pos k (h_deg_q ▸ hk))
        rw [hq_eq]
        exact fun k hk => h_goal k (by rw [← hq_eq, hn]; exact hk)
      · set b := -2 * z.re
        set c := z.re ^ 2 + z.im ^ 2
        have hb_pos : 0 < b := by simp [b]; linarith
        have hc_pos : 0 < c := by
          have : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
          positivity
        let q₀ : Polynomial ℝ := X ^ 2 + C b * X + C c
        have hq₀_deg : q₀.natDegree = 2 := by dsimp [q₀]; compute_degree!
        have hq₀_monic : q₀.Monic := by
          rw [Monic, leadingCoeff, hq₀_deg]
          simp [q₀]
        have hq₀_dvd : q₀ ∣ p := by
          have h_c_dvd : Polynomial.map (algebraMap ℝ ℂ) q₀ ∣ Polynomial.map (algebraMap ℝ ℂ) p := by
            have h_fac : Polynomial.map (algebraMap ℝ ℂ) q₀ = (X - C z) * (X - C (starRingEnd ℂ z)) := by
              ext k
              simp only [q₀, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
                Polynomial.map_X, Polynomial.map_C]
              have hb_c : (algebraMap ℝ ℂ) b = -(z + starRingEnd ℂ z) := by
                apply Complex.ext <;> simp [b]; ring
              have hc_c : (algebraMap ℝ ℂ) c = z * starRingEnd ℂ z := by
                apply Complex.ext
                · simp [c, Complex.mul_re, sq]
                · simp only [Complex.coe_algebraMap, Complex.ofReal_im, Complex.mul_im,
                    Complex.conj_im, Complex.conj_re]; ring
              rw [hb_c, hc_c]
              ring_nf
              rcases k with _ | _ | _ | k <;> simp [coeff_X, coeff_C]
            rw [h_fac]
            have h_root1 : X - C z ∣ Polynomial.map (algebraMap ℝ ℂ) p :=
              dvd_iff_isRoot.mpr (by simpa [eval_map] using hz)
            have h_root2 : X - C (starRingEnd ℂ z) ∣ Polynomial.map (algebraMap ℝ ℂ) p := by
              rw [dvd_iff_isRoot, IsRoot, eval_map]
              have h_conj : eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) p =
                  starRingEnd ℂ (eval₂ (algebraMap ℝ ℂ) z p) := by
                simpa [aeval_def] using (aeval_conj p z)
              rw [h_conj, hz, map_zero]
            have h_coprime : IsCoprime (X - C z) (X - C (starRingEnd ℂ z)) := by
              apply isCoprime_X_sub_C_of_isUnit_sub
              rw [isUnit_iff_ne_zero, sub_ne_zero]
              intro h_eq
              have := congr_arg Complex.im h_eq
              simp at this
              exact him (by linarith)
            exact h_coprime.mul_dvd h_root1 h_root2
          exact (Polynomial.map_dvd_map' (algebraMap ℝ ℂ)).mp h_c_dvd
        obtain ⟨q, hq_eq⟩ := hq₀_dvd
        have hq_ne : q ≠ 0 := fun h0 => hp.1 (by rw [hq_eq, h0, mul_zero])
        have hq₀_ne : q₀ ≠ 0 := hq₀_monic.ne_zero
        have h_deg_q : q.natDegree = n - 2 := by
          have := natDegree_mul hq₀_ne hq_ne
          rw [← hq_eq, hn, hq₀_deg] at this
          omega
        have h_lead_q : 0 < q.leadingCoeff := by
          have h1 := leadingCoeff_mul q₀ q
          rw [← hq_eq, hq₀_monic.leadingCoeff, one_mul] at h1
          rwa [← h1]
        have h_hur_q : IsHurwitz q := ((isHurwitz_mul_iff hq₀_ne hq_ne).mp (hq_eq ▸ hp)).2
        have hq_pos := ih (n - 2) (by omega) h_hur_q h_lead_q h_deg_q
        have hq₀_pos : ∀ k ≤ q₀.natDegree, 0 < q₀.coeff k := by
          intro k hk
          rw [hq₀_deg] at hk
          interval_cases k
          · simpa [q₀] using hc_pos
          · simpa [q₀] using hb_pos
          · simp [q₀]
        have h_goal := allCoeffsPos_mul hq₀_ne hq_ne hq₀_pos (fun k hk => hq_pos k (h_deg_q ▸ hk))
        rw [hq_eq]
        exact fun k hk => h_goal k (by rw [← hq_eq, hn]; exact hk)

lemma aeval_I_mul_eq (p : Polynomial ℝ) (y : ℝ) :
    Polynomial.aeval (Complex.I * y) p =
      (((hermiteU p).eval y : ℝ) : ℂ) + Complex.I * (((hermiteV p).eval y : ℝ) : ℂ) := by
  rw [aeval_def, eval₂_eq_sum_range]
  have h_split : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
      (algebraMap ℝ ℂ) (p.coeff k) * (Complex.I * y) ^ k =
      (∑ k ∈ Finset.range (n / 2 + 1),
        (((-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k) : ℝ) : ℂ)) +
      Complex.I * (∑ k ∈ Finset.range ((n + 1) / 2),
        (((-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 1) : ℝ) : ℂ)) := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      rcases Nat.even_or_odd (n + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hm' : n + 1 = 2 * m := by omega
        have hm_pos : 1 ≤ m := by omega
        rw [show (n + 1) / 2 + 1 = m + 1 by omega,
          show (n + 1 + 1) / 2 = m by omega,
          show n / 2 + 1 = m by omega,
          show (n + 1) / 2 = m by omega]
        rw [Finset.sum_range_succ (n := m), hm', mul_pow]
        have h_pow : Complex.I ^ (2 * m) = ((-1 : ℝ) ^ m : ℂ) := by
          rw [pow_mul, Complex.I_sq]; push_cast; rfl
        rw [h_pow]
        simp only [Complex.coe_algebraMap]
        push_cast
        ring
      · have hm' : n + 1 = 2 * m + 1 := by omega
        rw [show (n + 1) / 2 + 1 = m + 1 by omega,
          show (n + 1 + 1) / 2 = m + 1 by omega,
          show n / 2 + 1 = m + 1 by omega,
          show (n + 1) / 2 = m by omega]
        rw [Finset.sum_range_succ (n := m), Finset.sum_range_succ (n := m), hm', mul_pow]
        have h_pow : Complex.I ^ (2 * m + 1) = Complex.I * ((-1 : ℝ) ^ m : ℂ) := by
          rw [pow_succ', pow_mul, Complex.I_sq]; push_cast; ring
        rw [h_pow]
        simp only [Complex.coe_algebraMap]
        push_cast
        ring
  rw [h_split p.natDegree]
  simp only [hermiteU, hermiteV, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
  simp only [Polynomial.coe_evalRingHom, eval_C, eval_X]
  push_cast
  rfl

lemma routhReduce_coeff (p : Polynomial ℝ) (m : ℕ) :
    (routhReduce p).coeff m =
      if m ≤ p.natDegree ∧ (p.natDegree - m) % 2 = 0 ∧ 1 ≤ m then
        p.coeff m - (p.leadingCoeff / p.coeff (p.natDegree - 1)) * p.coeff (m - 1)
      else p.coeff m := by
  unfold routhReduce oddParityPart
  rw [coeff_sub, mul_assoc, coeff_C_mul]
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul]
    have h_sum_coeff : ∀ (g : ℕ → Polynomial ℝ),
        (∑ k ∈ Finset.range ((p.natDegree + 1) / 2), g k).coeff m =
          ∑ k ∈ Finset.range ((p.natDegree + 1) / 2), (g k).coeff m := fun g => by
      rw [← Polynomial.lcoeff_apply, map_sum]; rfl
    rw [h_sum_coeff]
    simp only [coeff_C_mul_X_pow]
    split_ifs with h
    · have hk_ex : ∃ k ∈ Finset.range ((p.natDegree + 1) / 2), p.natDegree - 1 - 2 * k = m := by
        refine ⟨(p.natDegree - (m + 1)) / 2, Finset.mem_range.mpr (by omega), by omega⟩
      obtain ⟨k₀, hk₀_mem, hk₀_eq⟩ := hk_ex
      rw [Finset.sum_eq_single k₀]
      · simp [hk₀_eq]
      · intro k hk hk_ne
        rw [Finset.mem_range] at hk hk₀_mem
        split_ifs with heq
        · exfalso; apply hk_ne; omega
        · rfl
      · intro hk₀_nmem; exact absurd hk₀_mem hk₀_nmem
    · have h_zero : ∀ k ∈ Finset.range ((p.natDegree + 1) / 2),
          (if m = p.natDegree - 1 - 2 * k then p.coeff (p.natDegree - 1 - 2 * k) else 0) = 0 := by
        intro k hk
        rw [Finset.mem_range] at hk
        split_ifs with heq
        · exfalso; apply h; refine ⟨by omega, by omega, by omega⟩
        · rfl
      rw [Finset.sum_eq_zero h_zero, mul_zero, sub_zero]

lemma routhReduce_natDegree {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (ha1 : p.coeff (p.natDegree - 1) ≠ 0) :
    (routhReduce p).natDegree = p.natDegree - 1 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro m hm
    rw [routhReduce_coeff]
    have h_ge : p.natDegree ≤ m := by omega
    rcases eq_or_lt_of_le h_ge with rfl | h_gt
    · have h1 : (p.natDegree - p.natDegree) % 2 = 0 := by simp
      have h2 : 1 ≤ p.natDegree := by omega
      rw [leadingCoeff]
      simp only [le_refl, h1, h2, and_self, ↓reduceIte]
      have h_cancel : p.coeff p.natDegree / p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 1) =
          p.coeff p.natDegree := div_mul_cancel₀ _ ha1
      linarith
    · have h_nle : ¬ (m ≤ p.natDegree) := not_le.mpr h_gt
      simp [h_nle, coeff_eq_zero_of_natDegree_lt h_gt]
  · rw [routhReduce_coeff]
    have h_mod : (p.natDegree - (p.natDegree - 1)) % 2 ≠ 0 := by omega
    simp [h_mod, ha1]

lemma hurwitzDet_routhReduce {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (ha1 : p.coeff (p.natDegree - 1) ≠ 0) (k : ℕ) :
    hurwitzDet p (k + 1) = p.coeff (p.natDegree - 1) * hurwitzDet (routhReduce p) k := by
  unfold hurwitzDet
  set n := p.natDegree
  set c := p.leadingCoeff / p.coeff (n - 1)
  set q := routhReduce p
  have hq_deg : q.natDegree = n - 1 := routhReduce_natDegree hdeg ha1
  let L : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := fun i r =>
    (if i = r then 1 else 0) - (if i.val % 2 = 1 ∧ r.val + 1 = i.val then c else 0)
  have hL_tri : L.IsLowerTriangular := by
    intro i r hir
    have hir' : (i : ℕ) < (r : ℕ) := hir
    have h1 : i ≠ r := Fin.ne_of_lt hir
    have h2 : ¬ (r.val + 1 = i.val) := by omega
    simp [L, h1, h2]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one (fun i _ => ?_)
    simp [L]
  let M' : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := L * hurwitzMatrix p (k + 1)
  have hM'_det : (hurwitzMatrix p (k + 1)).det = M'.det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  rw [hM'_det]
  have hM'_entry : ∀ i j : Fin (k + 1), M' i j =
      if i.val % 2 = 1 then
        hurwitzMatrix p (k + 1) i j - c * hurwitzMatrix p (k + 1) ⟨i.val - 1, by omega⟩ j
      else hurwitzMatrix p (k + 1) i j := by
    intro i j
    dsimp only [M']
    rw [Matrix.mul_apply]
    dsimp only [L]
    simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    split_ifs with hi
    · have hi_pos : 1 ≤ i.val := by omega
      have h_single : (∑ x : Fin (k + 1), if i.val % 2 = 1 ∧ x.val + 1 = i.val then
          c * hurwitzMatrix p (k + 1) x j else 0) =
          c * hurwitzMatrix p (k + 1) ⟨i.val - 1, by omega⟩ j := by
        rw [Finset.sum_eq_single ⟨i.val - 1, by omega⟩]
        · have h_eq : (⟨i.val - 1, by omega⟩ : Fin (k + 1)).val + 1 = i.val := by simp; omega
          simp [hi, h_eq]
        · intro x _ hx
          split_ifs with h_and
          · exfalso; apply hx; ext; simp; omega
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h_single]
    · have h_zero : (∑ x : Fin (k + 1), if i.val % 2 = 1 ∧ x.val + 1 = i.val then
          c * hurwitzMatrix p (k + 1) x j else 0) = 0 := by
        refine Finset.sum_eq_zero (fun x _ => ?_)
        simp [hi]
      rw [h_zero, sub_zero]
  rw [Matrix.det_succ_column_zero]
  have hM'_00 : M' 0 0 = p.coeff (n - 1) := by
    rw [hM'_entry]
    simp only [Fin.val_zero, Nat.zero_mod, zero_ne_one, ↓reduceIte, hurwitzMatrix]
    simp only [CharP.cast_eq_zero, add_zero, mul_zero, zero_add]
    have h_le2 : (p.natDegree : ℤ) - 1 ≤ (p.natDegree : ℤ) := by omega
    simp [h_le2, n]
    omega
  have hM'_succ0 : ∀ i : Fin k, M' i.succ 0 = 0 := by
    intro i
    rw [hM'_entry]
    simp only [Fin.val_succ]
    split_ifs with hi
    · by_cases hi0 : i.val = 0
      · simp only [hurwitzMatrix, Fin.val_succ, hi0, zero_add, Nat.cast_one, Fin.val_zero,
          CharP.cast_eq_zero, mul_zero, add_sub_cancel_right, le_refl, and_true,
          Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
        have h_le1 : (0 : ℤ) ≤ (p.natDegree : ℤ) + 0 - 1 := by omega
        have h_le2 : (p.natDegree : ℤ) + 0 - 1 ≤ (p.natDegree : ℤ) := by omega
        dsimp only [c, n]
        rw [leadingCoeff]
        simp only [h_le1, h_le2, and_self, ↓reduceIte]
        have h_cancel : p.coeff p.natDegree / p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 1) =
            p.coeff p.natDegree := div_mul_cancel₀ _ ha1
        have h_toNat : ((p.natDegree : ℤ) - 1).toNat = p.natDegree - 1 := by omega
        rw [add_zero, h_toNat, h_cancel, sub_self]
      · have hi_ge2 : 2 ≤ i.val := by omega
        simp only [hurwitzMatrix, Fin.val_succ, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add]
        have h_gt1 : ¬ ((p.natDegree : ℤ) + ((i.val : ℤ) + 1) - 1 ≤ p.natDegree) := by omega
        have h_gt2 : ¬ ((p.natDegree : ℤ) + (i.val : ℤ) - 1 ≤ p.natDegree) := by omega
        simp [h_gt1, h_gt2]
    · have hi_pos : 1 ≤ i.val := by omega
      simp only [hurwitzMatrix, Fin.val_succ, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_add]
      have h_gt : ¬ ((p.natDegree : ℤ) + ((i.val : ℤ) + 1) - 1 ≤ p.natDegree) := by omega
      simp [h_gt]
  have hM'_sub : (fun i j : Fin k => M' i.succ j.succ) = hurwitzMatrix q k := by
    ext i j
    rw [hM'_entry]
    simp only [Fin.val_succ]
    have h_m_eq : (n : ℤ) + ((i.val : ℤ) + 1) - (2 * ((j.val : ℤ) + 1) + 1) =
        ((n - 1 : ℕ) : ℤ) + (i.val : ℤ) - (2 * (j.val : ℤ) + 1) := by omega
    split_ifs with hi
    · simp only [hurwitzMatrix, hq_deg, Fin.val_succ, show p.natDegree = n from rfl]
      push_cast
      rw [h_m_eq]
      set m : ℤ := ((n - 1 : ℕ) : ℤ) + (i.val : ℤ) - (2 * (j.val : ℤ) + 1)
      have h_m_prev : (n : ℤ) + (i.val : ℤ) - (2 * ((j.val : ℤ) + 1) + 1) =
          m - 1 := by omega
      rw [h_m_prev]
      by_cases hm_range : 0 ≤ m ∧ m ≤ ((n - 1 : ℕ) : ℤ)
      · have hm_le_n : m ≤ (n : ℤ) := by omega
        by_cases hm_pos : 1 ≤ m.toNat
        · have hm_sub_le : m - 1 ≤ (n : ℤ) := by omega
          have hm1_nonneg : 0 ≤ m - 1 := by omega
          have hm1_toNat : (m - 1).toNat = m.toNat - 1 := by omega
          have h_par_even : (p.natDegree - m.toNat) % 2 = 0 := by omega
          simp only [hm_range.1, hm_range.2, and_self, ↓reduceIte, hm_le_n, hm1_nonneg, hm_sub_le,
            hm1_toNat]
          rw [routhReduce_coeff]
          have hm_le_deg : m.toNat ≤ p.natDegree := by omega
          simp [hm_le_deg, h_par_even, hm_pos, c, n]
        · have hm0 : m = 0 := by omega
          have hm1_neg : ¬ (0 ≤ m - 1) := by omega
          simp only [hm_range.1, hm_range.2, and_self, ↓reduceIte, hm_le_n, hm1_neg, false_and,
            mul_zero, sub_zero]
          rw [routhReduce_coeff]
          have hm_toNat0 : m.toNat = 0 := by omega
          simp [hm_toNat0]
      · have hm_or : m < 0 ∨ ((n - 1 : ℕ) : ℤ) < m := by omega
        rcases hm_or with hm_lt | hm_gt
        · have hm_neg : ¬ (0 ≤ m) := not_le.mpr hm_lt
          have hm1_neg : ¬ (0 ≤ m - 1) := by omega
          simp only [hm_neg, hm1_neg, false_and, ↓reduceIte]; ring
        · have hm_gt' : ¬ (m ≤ ((n - 1 : ℕ) : ℤ)) := not_le.mpr hm_gt
          have h_par_m : (m - (n : ℤ)) % 2 = 0 := by omega
          have hm_ge_n : m = (n : ℤ) ∨ (n : ℤ) + 2 ≤ m := by omega
          rcases hm_ge_n with hm_eq_n | hm_gt_n
          · have h1 : ¬ (m ≤ ((n - 1 : ℕ) : ℤ)) := hm_gt'
            have h2 : 0 ≤ m ∧ m ≤ (n : ℤ) := by omega
            have h3 : 0 ≤ m - 1 ∧ m - 1 ≤ (n : ℤ) := by omega
            simp only [h1, and_false, ↓reduceIte, h2, h3, and_self]
            have hm_toNat : m.toNat = n := by omega
            have hm1_toNat : (m - 1).toNat = n - 1 := by omega
            rw [hm_toNat, hm1_toNat]
            dsimp only [c, n]
            rw [leadingCoeff]
            have h_cancel : p.coeff p.natDegree / p.coeff (p.natDegree - 1) * p.coeff (p.natDegree - 1) =
                p.coeff p.natDegree := div_mul_cancel₀ _ ha1
            linarith
          · have h_n1 : ¬ (m ≤ (n : ℤ)) := by omega
            have h_n2 : ¬ (m - 1 ≤ (n : ℤ)) := by omega
            simp only [hm_gt', h_n1, h_n2, and_false, ↓reduceIte]; ring
    · simp only [hurwitzMatrix, hq_deg, Fin.val_succ, show p.natDegree = n from rfl]
      push_cast
      rw [h_m_eq]
      set m : ℤ := ((n - 1 : ℕ) : ℤ) + (i.val : ℤ) - (2 * (j.val : ℤ) + 1)
      by_cases hm_range : 0 ≤ m ∧ m ≤ ((n - 1 : ℕ) : ℤ)
      · have hm_le_n : m ≤ (n : ℤ) := by omega
        have h_par_odd : (p.natDegree - m.toNat) % 2 ≠ 0 := by omega
        simp only [hm_range.1, hm_range.2, and_self, ↓reduceIte, hm_le_n]
        rw [routhReduce_coeff]
        simp [h_par_odd]
      · have hm_or : m < 0 ∨ ((n - 1 : ℕ) : ℤ) < m := by omega
        rcases hm_or with hm_lt | hm_gt
        · have hm_neg : ¬ (0 ≤ m) := not_le.mpr hm_lt
          simp [hm_neg]
        · have hm_gt' : ¬ (m ≤ ((n - 1 : ℕ) : ℤ)) := not_le.mpr hm_gt
          have h_n1 : ¬ (m ≤ (n : ℤ)) := by omega
          simp [hm_gt', h_n1]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, hM'_00, hM'_succ0, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.succAbove_zero]
  congr 1
  exact congr_arg Matrix.det hM'_sub

/-- `p` satisfies the Hermite-Biehler interlacing condition: `1 ≤ p.natDegree`,
`p.leadingCoeff` and `p.coeff (p.natDegree - 1)` have the same nonzero sign,
`hermiteU p` and `hermiteV p` have no common real roots, `hermiteU p` has
`2 * (p.natDegree / 2)` distinct real roots, `hermiteV p` has
`2 * ((p.natDegree - 1) / 2) + 1` distinct real roots, and between any two distinct
real roots of one lies a real root of the other. -/
def HermiteBiehlerInterlacing (p : Polynomial ℝ) : Prop :=
  1 ≤ p.natDegree ∧
  0 < p.leadingCoeff * p.coeff (p.natDegree - 1) ∧
  (∀ y : ℝ, (hermiteU p).eval y = 0 → (hermiteV p).eval y ≠ 0) ∧
  (∀ r₁ r₂ : ℝ, r₁ < r₂ → (hermiteU p).eval r₁ = 0 → (hermiteU p).eval r₂ = 0 →
    ∃ s ∈ Set.Ioo r₁ r₂, (hermiteV p).eval s = 0) ∧
  (∀ s₁ s₂ : ℝ, s₁ < s₂ → (hermiteV p).eval s₁ = 0 → (hermiteV p).eval s₂ = 0 →
    ∃ r ∈ Set.Ioo s₁ s₂, (hermiteU p).eval r = 0) ∧
  (∃ S : Finset ℝ, S.card = 2 * (p.natDegree / 2) ∧ ∀ r ∈ S, (hermiteU p).eval r = 0) ∧
  (∃ T : Finset ℝ, T.card = 2 * ((p.natDegree - 1) / 2) + 1 ∧ ∀ s ∈ T, (hermiteV p).eval s = 0)

private lemma polar_of_re_pos (x y : ℝ) (hx : 0 < x) :
    (⟨x, y⟩ : ℂ) = (‖(⟨x, y⟩ : ℂ)‖ : ℂ) * Complex.exp (Complex.I * Real.arctan (y / x)) := by
  have h_norm : ‖(⟨x, y⟩ : ℂ)‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_mk]; simp [sq]
  have h_cos : Real.cos (Real.arctan (y / x)) = x / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Real.cos_arctan]
    have h_pos : 0 < 1 + (y / x) ^ 2 := by positivity
    rw [show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp [hx.ne']]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [hx.ne']
  have h_sin : Real.sin (Real.arctan (y / x)) = y / Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [Real.sin_arctan]
    rw [show 1 + (y / x) ^ 2 = (x ^ 2 + y ^ 2) / x ^ 2 by field_simp [hx.ne']]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hx.le]
    field_simp [hx.ne']
  have h_sqrt_ne : Real.sqrt (x ^ 2 + y ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_comm Complex.I _, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp [h_norm, h_cos]; field_simp [h_sqrt_ne]
  · simp [h_norm, h_sin]; field_simp [h_sqrt_ne]

private lemma hermiteBiehler_of_isHurwitz {p : Polynomial ℝ} (hp : IsHurwitz p)
    (hdeg : 1 ≤ p.natDegree) : HermiteBiehlerInterlacing p := by
  have hlead_ne : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.1
  have h_pos_case : ∀ q : Polynomial ℝ, IsHurwitz q → 1 ≤ q.natDegree → 0 < q.leadingCoeff →
      HermiteBiehlerInterlacing q := by
    intro q hq hq_deg hq_lead
    have hq_stod : ∀ k ≤ q.natDegree, 0 < q.coeff k := stodola_pos hq hq_lead
    have ha1_pos : 0 < q.coeff (q.natDegree - 1) := hq_stod (q.natDegree - 1) (Nat.sub_le _ _)
    have h_prod_pos : 0 < q.leadingCoeff * q.coeff (q.natDegree - 1) := mul_pos hq_lead ha1_pos
    let qC : Polynomial ℂ := Polynomial.map (algebraMap ℝ ℂ) q
    have h_splits : qC.Splits := IsAlgClosed.splits qC
    have h_eq_prod : qC = C (q.leadingCoeff : ℂ) * (qC.roots.map fun z => X - C z).prod := by
      have h1 := h_splits.eq_prod_roots
      simpa [qC, leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] using h1
    have h_roots_card : qC.roots.card = q.natDegree := by
      rw [← h_splits.natDegree_eq_card_roots]
      exact natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective q
    have h_roots_re : ∀ z ∈ qC.roots, z.re < 0 := by
      intro z hz
      apply hq.2 z
      rw [aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hz
    let θ : ℝ → ℝ := fun y => (qC.roots.map fun z => Real.arctan ((y - z.im) / (-z.re))).sum
    let R : ℝ → ℝ := fun y => q.leadingCoeff * (qC.roots.map fun z => ‖Complex.I * y - z‖).prod
    have hR_pos : ∀ y : ℝ, 0 < R y := by
      intro y
      apply mul_pos hq_lead
      apply Multiset.prod_pos
      intro r hr
      rw [Multiset.mem_map] at hr
      obtain ⟨z, hz, rfl⟩ := hr
      rw [norm_pos_iff, sub_ne_zero]
      intro heq
      have hre : (Complex.I * y).re = z.re := congr_arg Complex.re heq
      simp at hre
      linarith [h_roots_re z hz]
    have h_polar : ∀ y : ℝ, aeval (Complex.I * y) q =
        (R y : ℂ) * Complex.exp (Complex.I * θ y) := by
      intro y
      rw [aeval_def, ← eval_map, ← show qC = Polynomial.map (algebraMap ℝ ℂ) q from rfl, h_eq_prod]
      simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
        eval_sub, eval_X]
      have h_prod_gen : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re < 0) →
          (s.map fun z => Complex.I * y - z).prod =
            ((s.map fun z => ‖Complex.I * y - z‖).prod : ℂ) *
              Complex.exp (Complex.I * (s.map fun z => Real.arctan ((y - z.im) / (-z.re))).sum) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Complex.ofReal_mul,
            Complex.ofReal_add]
          have ha_eq : Complex.I * y - a = (‖Complex.I * y - a‖ : ℂ) *
              Complex.exp (Complex.I * Real.arctan ((y - a.im) / (-a.re))) := by
            have h_mk : Complex.I * y - a = ⟨-a.re, y - a.im⟩ := by
              apply Complex.ext <;> simp
            rw [h_mk]
            exact polar_of_re_pos (-a.re) (y - a.im)
              (neg_pos.mpr (hs a (Multiset.mem_cons_self a s)))
          conv_lhs => rw [ha_eq, ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))]
          rw [mul_add, Complex.exp_add, mul_mul_mul_comm]
      rw [h_prod_gen qC.roots h_roots_re]
      simp only [R, θ, Complex.ofReal_mul]
      ring
    have hu_eq : ∀ y : ℝ, (hermiteU q).eval y = R y * Real.cos (θ y) := by
      intro y
      have h1 := congr_arg Complex.re (h_polar y)
      rw [aeval_I_mul_eq] at h1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, sub_zero] at h1
      rw [mul_comm Complex.I _, Complex.exp_mul_I] at h1
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im] using h1
    have hv_eq : ∀ y : ℝ, (hermiteV q).eval y = R y * Real.sin (θ y) := by
      intro y
      have h1 := congr_arg Complex.im (h_polar y)
      rw [aeval_I_mul_eq] at h1
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, zero_mul, add_zero, one_mul] at h1
      rw [mul_comm Complex.I _, Complex.exp_mul_I] at h1
      simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_im] using h1
    have hθ_strictMono : StrictMono θ := by
      have h_nonempty : qC.roots ≠ 0 := by
        intro h0; rw [h0, Multiset.card_zero] at h_roots_card; omega
      intro y₁ y₂ hy
      have h_sum_lt : ∀ s : Multiset ℂ, s ≠ 0 → (∀ z ∈ s, z.re < 0) →
          (s.map fun z => Real.arctan ((y₁ - z.im) / (-z.re))).sum <
            (s.map fun z => Real.arctan ((y₂ - z.im) / (-z.re))).sum := by
        intro s hs_ne hs_re
        induction s using Multiset.induction_on with
        | empty => exact absurd rfl hs_ne
        | @cons a s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have ha_lt : Real.arctan ((y₁ - a.im) / (-a.re)) <
              Real.arctan ((y₂ - a.im) / (-a.re)) := by
            apply Real.arctan_strictMono
            exact div_lt_div_of_pos_right (sub_lt_sub_right hy a.im)
              (neg_pos.mpr (hs_re a (Multiset.mem_cons_self a s)))
          by_cases hs0 : s = 0
          · simp [hs0, ha_lt]
          · exact add_lt_add ha_lt (ih hs0 (fun z hz => hs_re z (Multiset.mem_cons_of_mem hz)))
      exact h_sum_lt qC.roots h_nonempty h_roots_re
    have hθ_cont : Continuous θ := by
      apply continuous_multiset_sum
      intro z _
      exact Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _)
    have hθ_atBot : Tendsto θ atBot (𝓝 (-(q.natDegree : ℝ) * (Real.pi / 2))) := by
      have h_each : ∀ z ∈ qC.roots,
          Tendsto (fun y => Real.arctan ((y - z.im) / (-z.re))) atBot (𝓝 (-(Real.pi / 2))) := by
        intro z hz
        refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
        exact (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const (neg_pos.mpr (h_roots_re z hz))
      have h_sum := tendsto_multiset_sum qC.roots h_each
      simpa [θ, h_roots_card] using h_sum
    have hθ_atTop : Tendsto θ atTop (𝓝 ((q.natDegree : ℝ) * (Real.pi / 2))) := by
      have h_each : ∀ z ∈ qC.roots,
          Tendsto (fun y => Real.arctan ((y - z.im) / (-z.re))) atTop (𝓝 (Real.pi / 2)) := by
        intro z hz
        refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
        exact (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (neg_pos.mpr (h_roots_re z hz))
      have h_sum := tendsto_multiset_sum qC.roots h_each
      simpa [θ, h_roots_card] using h_sum
    have h_no_common : ∀ y : ℝ, (hermiteU q).eval y = 0 → (hermiteV q).eval y ≠ 0 := by
      intro y hu hv
      rw [hu_eq, mul_eq_zero] at hu
      rw [hv_eq, mul_eq_zero] at hv
      have hcos : Real.cos (θ y) = 0 := hu.resolve_left (hR_pos y).ne'
      have hsin : Real.sin (θ y) = 0 := hv.resolve_left (hR_pos y).ne'
      have h1 := Real.sin_sq_add_cos_sq (θ y)
      rw [hsin, hcos] at h1
      norm_num at h1
    have h_interlace_uv : ∀ r₁ r₂ : ℝ, r₁ < r₂ →
        (hermiteU q).eval r₁ = 0 → (hermiteU q).eval r₂ = 0 →
        ∃ s ∈ Set.Ioo r₁ r₂, (hermiteV q).eval s = 0 := by
      intro r₁ r₂ hr h1 h2
      rw [hu_eq, mul_eq_zero] at h1 h2
      have hc1 : Real.cos (θ r₁) = 0 := h1.resolve_left (hR_pos r₁).ne'
      have hc2 : Real.cos (θ r₂) = 0 := h2.resolve_left (hR_pos r₂).ne'
      obtain ⟨k₁, hk₁⟩ := Real.cos_eq_zero_iff.mp hc1
      obtain ⟨k₂, hk₂⟩ := Real.cos_eq_zero_iff.mp hc2
      have hθ_lt : θ r₁ < θ r₂ := hθ_strictMono hr
      have hk_lt : k₁ < k₂ := by
        by_contra hle
        push Not at hle
        have : θ r₂ ≤ θ r₁ := by
          rw [hk₁, hk₂]
          nlinarith [Real.pi_pos, show (k₂ : ℝ) ≤ k₁ from Int.cast_le.mpr hle]
        linarith
      set α : ℝ := ((k₁ + 1 : ℤ) : ℝ) * Real.pi
      have hα_mem : α ∈ Set.Ioo (θ r₁) (θ r₂) := by
        rw [hk₁, hk₂, Set.mem_Ioo]
        dsimp only [α]
        push_cast
        have hk1_le : (k₁ + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_lt
        constructor <;> nlinarith [Real.pi_pos]
      obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Ioo hr.le hθ_cont.continuousOn hα_mem
      refine ⟨s, hs_mem, ?_⟩
      rw [hv_eq, hs_eq, show α = ((k₁ + 1 : ℤ) : ℝ) * Real.pi from rfl, Real.sin_int_mul_pi,
        mul_zero]
    have h_interlace_vu : ∀ s₁ s₂ : ℝ, s₁ < s₂ →
        (hermiteV q).eval s₁ = 0 → (hermiteV q).eval s₂ = 0 →
        ∃ r ∈ Set.Ioo s₁ s₂, (hermiteU q).eval r = 0 := by
      intro s₁ s₂ hs h1 h2
      rw [hv_eq, mul_eq_zero] at h1 h2
      have hs1 : Real.sin (θ s₁) = 0 := h1.resolve_left (hR_pos s₁).ne'
      have hs2 : Real.sin (θ s₂) = 0 := h2.resolve_left (hR_pos s₂).ne'
      obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.mp hs1
      obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.mp hs2
      have hθ_lt : θ s₁ < θ s₂ := hθ_strictMono hs
      have hk_lt : k₁ < k₂ := by
        by_contra hle
        push Not at hle
        have : θ s₂ ≤ θ s₁ := by
          rw [← hk₁, ← hk₂]
          nlinarith [Real.pi_pos, show (k₂ : ℝ) ≤ k₁ from Int.cast_le.mpr hle]
        linarith
      set α : ℝ := ((k₁ : ℝ) + 1 / 2) * Real.pi
      have hα_mem : α ∈ Set.Ioo (θ s₁) (θ s₂) := by
        rw [← hk₁, ← hk₂, Set.mem_Ioo]
        dsimp only [α]
        have hk1_le : (k₁ + 1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hk_lt
        constructor <;> nlinarith [Real.pi_pos]
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Ioo hs.le hθ_cont.continuousOn hα_mem
      refine ⟨r, hr_mem, ?_⟩
      rw [hu_eq, hr_eq, show α = (k₁ : ℝ) * Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
      simp [Real.sin_int_mul_pi]
    have h_hit : ∀ α : ℝ, -(q.natDegree : ℝ) * (Real.pi / 2) < α →
        α < (q.natDegree : ℝ) * (Real.pi / 2) → ∃ y : ℝ, θ y = α := by
      intro α hα1 hα2
      obtain ⟨y₁, hy₁⟩ := (tendsto_order.mp hθ_atBot).2 α hα1 |>.exists
      obtain ⟨y₂, hy₂⟩ := (tendsto_order.mp hθ_atTop).1 α hα2 |>.exists
      have hle : y₁ ≤ y₂ := by
        by_contra hlt
        push Not at hlt
        linarith [hθ_strictMono hlt]
      obtain ⟨y, _, hy⟩ := intermediate_value_Ioo hle hθ_cont.continuousOn ⟨hy₁, hy₂⟩
      exact ⟨y, hy⟩
    have h_rootsU : ∃ S : Finset ℝ, S.card = 2 * (q.natDegree / 2) ∧
        ∀ r ∈ S, (hermiteU q).eval r = 0 := by
      let m := q.natDegree / 2
      have h_ex : ∀ k : Fin (2 * m), ∃ r : ℝ,
          θ r = (-(m : ℝ) + (k : ℝ) + 1 / 2) * Real.pi := by
        intro k
        apply h_hit
        · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have hm_le : (2 * m : ℝ) ≤ q.natDegree := by exact_mod_cast Nat.mul_div_le q.natDegree 2
          nlinarith [Real.pi_pos]
        · have hk_lt : ((k : ℝ) + 1) ≤ (2 * m : ℝ) := by exact_mod_cast k.isLt
          have hm_le : (2 * m : ℝ) ≤ q.natDegree := by exact_mod_cast Nat.mul_div_le q.natDegree 2
          nlinarith [Real.pi_pos]
      choose f hf using h_ex
      have hf_inj : Function.Injective f := by
        intro k₁ k₂ heq
        have h1 := hf k₁
        rw [heq, hf k₂] at h1
        have h2 : (-(m : ℝ) + (k₁ : ℝ) + 1 / 2) = (-(m : ℝ) + (k₂ : ℝ) + 1 / 2) :=
          mul_right_cancel₀ Real.pi_ne_zero h1.symm
        ext; exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
      refine ⟨Finset.univ.image f, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
      · intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨k, _, rfl⟩ := hr
        rw [hu_eq, hf k, show (-(m : ℝ) + (k : ℝ) + 1 / 2) * Real.pi =
          ((-m + k : ℤ) : ℝ) * Real.pi + Real.pi / 2 by push_cast; ring]
        rw [Real.cos_add_pi_div_two, Real.sin_int_mul_pi]
        ring
    have h_rootsV : ∃ T : Finset ℝ, T.card = 2 * ((q.natDegree - 1) / 2) + 1 ∧
        ∀ s ∈ T, (hermiteV q).eval s = 0 := by
      let m := (q.natDegree - 1) / 2
      have h_ex : ∀ k : Fin (2 * m + 1), ∃ s : ℝ,
          θ s = (-(m : ℝ) + (k : ℝ)) * Real.pi := by
        intro k
        apply h_hit
        · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          have hm_le : (2 * m : ℝ) ≤ q.natDegree - 1 := by
            exact_mod_cast Nat.mul_div_le (q.natDegree - 1) 2
          nlinarith [Real.pi_pos]
        · have hk_lt : ((k : ℝ) + 1) ≤ (2 * m + 1 : ℝ) := by exact_mod_cast k.isLt
          have hm_le : (2 * m : ℝ) ≤ q.natDegree - 1 := by
            exact_mod_cast Nat.mul_div_le (q.natDegree - 1) 2
          nlinarith [Real.pi_pos]
      choose g hg using h_ex
      have hg_inj : Function.Injective g := by
        intro k₁ k₂ heq
        have h1 := hg k₁
        rw [heq, hg k₂] at h1
        have h2 : (-(m : ℝ) + (k₁ : ℝ)) = (-(m : ℝ) + (k₂ : ℝ)) :=
          mul_right_cancel₀ Real.pi_ne_zero h1.symm
        ext; exact_mod_cast (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
      refine ⟨Finset.univ.image g, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_fin]
      · intro s hs
        rw [Finset.mem_image] at hs
        obtain ⟨k, _, rfl⟩ := hs
        rw [hv_eq, hg k, show (-(m : ℝ) + (k : ℝ)) * Real.pi = ((-m + k : ℤ) : ℝ) * Real.pi
          by push_cast; ring, Real.sin_int_mul_pi, mul_zero]
    exact ⟨hq_deg, h_prod_pos, h_no_common, h_interlace_uv, h_interlace_vu, h_rootsU, h_rootsV⟩
  rcases lt_trichotomy p.leadingCoeff 0 with hneg | hzero | hpos
  · have hp_neg : IsHurwitz (-p) := ⟨neg_ne_zero.mpr hp.1, fun z hz => hp.2 z (by simpa using hz)⟩
    have hdeg_neg : 1 ≤ (-p).natDegree := by simpa using hdeg
    have hlead_neg : 0 < (-p).leadingCoeff := by simpa [leadingCoeff_neg] using neg_pos.mpr hneg
    have h_hb := h_pos_case (-p) hp_neg hdeg_neg hlead_neg
    have hu_neg : hermiteU (-p) = -hermiteU p := by
      ext k; simp [hermiteU, natDegree_neg]
    have hv_neg : hermiteV (-p) = -hermiteV p := by
      ext k; simp [hermiteV, natDegree_neg]
    rcases h_hb with ⟨hd, hp_pos, hnc, huv, hvu, ⟨S, hSc, hSr⟩, ⟨T, hTc, hTr⟩⟩
    refine ⟨by simpa using hd, by simpa [leadingCoeff_neg, natDegree_neg] using hp_pos, ?_, ?_, ?_,
      ⟨S, by simpa using hSc, fun r hr => by simpa [hu_neg] using hSr r hr⟩,
      ⟨T, by simpa using hTc, fun s hs => by simpa [hv_neg] using hTr s hs⟩⟩
    · intro y hy; simpa [hv_neg] using hnc y (by simpa [hu_neg] using hy)
    · intro r₁ r₂ hr h1 h2
      obtain ⟨s, hs, hsv⟩ := huv r₁ r₂ hr (by simpa [hu_neg] using h1) (by simpa [hu_neg] using h2)
      exact ⟨s, hs, by simpa [hv_neg] using hsv⟩
    · intro s₁ s₂ hs h1 h2
      obtain ⟨r, hr, hru⟩ := hvu s₁ s₂ hs (by simpa [hv_neg] using h1) (by simpa [hv_neg] using h2)
      exact ⟨r, hr, by simpa [hu_neg] using hru⟩
  · exact absurd hzero hlead_ne
  · exact h_pos_case p hp hdeg hpos

private lemma hermiteU_natDegree_le (p : Polynomial ℝ) :
    (hermiteU p).natDegree ≤ 2 * (p.natDegree / 2) := by
  unfold hermiteU
  refine natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma hermiteV_natDegree_le (p : Polynomial ℝ) :
    (hermiteV p).natDegree ≤ 2 * ((p.natDegree - 1) / 2) + 1 := by
  unfold hermiteV
  refine natDegree_sum_le_of_forall_le _ _ (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma hermiteU_coeff_two_mul (p : Polynomial ℝ) (k : ℕ) (hk : k ≤ p.natDegree / 2) :
    (hermiteU p).coeff (2 * k) = (-1 : ℝ) ^ k * p.coeff (2 * k) := by
  unfold hermiteU
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; split_ifs with h <;> [omega; rfl]
  · intro hk_nmem; exact absurd (Finset.mem_range.mpr (by omega)) hk_nmem

private lemma hermiteV_coeff_two_mul_add_one (p : Polynomial ℝ) (k : ℕ)
    (hk : k < (p.natDegree + 1) / 2) :
    (hermiteV p).coeff (2 * k + 1) = (-1 : ℝ) ^ k * p.coeff (2 * k + 1) := by
  unfold hermiteV
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; split_ifs with h <;> [omega; rfl]
  · intro hk_nmem; exact absurd (Finset.mem_range.mpr hk) hk_nmem

private lemma hermiteU_ne_zero {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree)
    (hprod : 0 < p.leadingCoeff * p.coeff (p.natDegree - 1)) : hermiteU p ≠ 0 := by
  have hlead_ne : p.leadingCoeff ≠ 0 := fun h => by simp [h] at hprod
  have ha1_ne : p.coeff (p.natDegree - 1) ≠ 0 := fun h => by simp [h] at hprod
  rcases Nat.even_or_odd p.natDegree with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_eq : p.natDegree = 2 * m := by omega
    have hk : m ≤ p.natDegree / 2 := by omega
    intro h0
    have hc := hermiteU_coeff_two_mul p m hk
    rw [h0, coeff_zero] at hc
    have h_ne : (-1 : ℝ) ^ m * p.coeff (2 * m) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rwa [← hm_eq, ← leadingCoeff])
    exact h_ne hc.symm
  · have hm_eq : p.natDegree - 1 = 2 * m := by omega
    have hk : m ≤ p.natDegree / 2 := by omega
    intro h0
    have hc := hermiteU_coeff_two_mul p m hk
    rw [h0, coeff_zero] at hc
    have h_ne : (-1 : ℝ) ^ m * p.coeff (2 * m) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rwa [← hm_eq])
    exact h_ne hc.symm

private lemma hermiteV_ne_zero {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree)
    (hprod : 0 < p.leadingCoeff * p.coeff (p.natDegree - 1)) : hermiteV p ≠ 0 := by
  have hlead_ne : p.leadingCoeff ≠ 0 := fun h => by simp [h] at hprod
  have ha1_ne : p.coeff (p.natDegree - 1) ≠ 0 := fun h => by simp [h] at hprod
  rcases Nat.even_or_odd p.natDegree with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm_pos : 1 ≤ m := by omega
    have hm_eq : p.natDegree - 1 = 2 * (m - 1) + 1 := by omega
    have hk : m - 1 < (p.natDegree + 1) / 2 := by omega
    intro h0
    have hc := hermiteV_coeff_two_mul_add_one p (m - 1) hk
    rw [h0, coeff_zero] at hc
    have h_ne : (-1 : ℝ) ^ (m - 1) * p.coeff (2 * (m - 1) + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rwa [← hm_eq])
    exact h_ne hc.symm
  · have hm_eq : p.natDegree = 2 * m + 1 := by omega
    have hk : m < (p.natDegree + 1) / 2 := by omega
    intro h0
    have hc := hermiteV_coeff_two_mul_add_one p m hk
    rw [h0, coeff_zero] at hc
    have h_ne : (-1 : ℝ) ^ m * p.coeff (2 * m + 1) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rwa [← hm_eq, ← leadingCoeff])
    exact h_ne hc.symm

private lemma eval_eq_prod_of_card_roots {f : Polynomial ℝ} (hf : f ≠ 0) {S : Finset ℝ}
    {m : ℕ} (hcard : S.card = m) (hdeg : f.natDegree ≤ m)
    (hroots : ∀ r ∈ S, f.eval r = 0) :
    (∀ y : ℝ, f.eval y = f.leadingCoeff * ∏ r ∈ S, (y - r)) ∧
      (∀ y : ℝ, f.eval y = 0 ↔ y ∈ S) := by
  have h_le : S.val ≤ f.roots := by
    rw [Multiset.le_iff_subset S.nodup]
    intro r hr
    exact (mem_roots hf).mpr (hroots r hr)
  have h_card_le : f.roots.card ≤ m := le_trans (card_roots' f) hdeg
  have h_roots_eq : f.roots = S.val :=
    (Multiset.eq_of_le_of_card_le h_le (by simpa [hcard] using h_card_le)).symm
  have h_splits : f.Splits := by
    rw [splits_iff_card_roots, h_roots_eq]
    simp only [Finset.card_val, hcard]
    exact le_antisymm (by rw [← hcard, ← Finset.card_val S, ← h_roots_eq]; exact card_roots' f) hdeg
  have h_eq : f = C f.leadingCoeff * ∏ r ∈ S, (X - C r) := by
    have h1 := h_splits.eq_prod_roots
    rw [h_roots_eq] at h1
    simpa only [Finset.prod_eq_multiset_prod] using h1
  refine ⟨fun y => ?_, fun y => ?_⟩
  · conv_lhs => rw [h_eq]
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  · rw [← IsRoot.def, ← mem_roots hf, h_roots_eq, Finset.mem_val]

private lemma sign_change_of_prod {S : Finset ℝ} {c : ℝ} (hc : c ≠ 0) {r₀ a b : ℝ}
    (hr₀ : r₀ ∈ S) (ha : a < r₀) (hb : r₀ < b)
    (h_no : ∀ r ∈ S, r ≠ r₀ → ¬ (a ≤ r ∧ r ≤ b)) :
    (c * ∏ r ∈ S, (a - r)) * (c * ∏ r ∈ S, (b - r)) < 0 := by
  have h_eq : (c * ∏ r ∈ S, (a - r)) * (c * ∏ r ∈ S, (b - r)) =
      c ^ 2 * ((a - r₀) * (b - r₀)) * ∏ r ∈ S.erase r₀, ((a - r) * (b - r)) := by
    rw [← Finset.mul_prod_erase S _ hr₀, ← Finset.mul_prod_erase S _ hr₀,
      Finset.prod_mul_distrib]
    ring
  rw [h_eq]
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have h_mid : (a - r₀) * (b - r₀) < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr ha) (sub_pos.mpr hb)
  have h_rest : 0 < ∏ r ∈ S.erase r₀, ((a - r) * (b - r)) := by
    apply Finset.prod_pos
    intro r hr
    rw [Finset.mem_erase] at hr
    have h_or : r < a ∨ b < r := by
      have h1 := h_no r hr.2 hr.1
      rcases lt_or_ge r a with h | h
      · exact Or.inl h
      · exact Or.inr (lt_of_not_ge fun hle => h1 ⟨h, hle⟩)
    rcases h_or with h | h
    · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_trans h (lt_trans ha hb)))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (by linarith)) (sub_neg.mpr (by linarith))
  exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hc2 h_mid) h_rest

private lemma prod_pos_of_prod_same_sign {S : Finset ℝ} {c : ℝ} (hc : c ≠ 0) {a b : ℝ}
    (hab : a < b) (h_no : ∀ r ∈ S, ¬ (a ≤ r ∧ r ≤ b)) :
    0 < (c * ∏ r ∈ S, (a - r)) * (c * ∏ r ∈ S, (b - r)) := by
  have h_eq : (c * ∏ r ∈ S, (a - r)) * (c * ∏ r ∈ S, (b - r)) =
      c ^ 2 * ∏ r ∈ S, ((a - r) * (b - r)) := by
    rw [Finset.prod_mul_distrib]; ring
  rw [h_eq]
  apply mul_pos (sq_pos_of_ne_zero hc)
  apply Finset.prod_pos
  intro r hr
  have h1 := h_no r hr
  rcases lt_or_ge r a with h | h
  · exact mul_pos (sub_pos.mpr h) (sub_pos.mpr (lt_trans h hab))
  · have hlt : b < r := lt_of_not_ge fun hle => h1 ⟨h, hle⟩
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans hab hlt)) (sub_neg.mpr hlt)

private lemma quadrant_step_same
    (θ : ℝ → ℝ) (u v : Polynomial ℝ) (sgn : ℝ) (R : ℝ → ℝ)
    (hθ_cont : Continuous θ)
    (hu_eq : ∀ y : ℝ, u.eval y = sgn * R y * Real.cos (θ y))
    (hv_eq : ∀ y : ℝ, v.eval y = sgn * R y * Real.sin (θ y))
    (hsgn_ne : sgn ≠ 0) (hR_pos : ∀ y : ℝ, 0 < R y)
    (a b c : ℝ) (m₁ m₂ : ℤ) (hab : a < b) (hbc : b < c)
    (h1 : ∀ y ∈ Set.Ioo a b, θ y ∈ Set.Ioo ((m₁ : ℝ) * (Real.pi / 2)) (((m₁ : ℝ) + 1) * (Real.pi / 2)))
    (h2 : ∀ y ∈ Set.Ioo b c, θ y ∈ Set.Ioo ((m₂ : ℝ) * (Real.pi / 2)) (((m₂ : ℝ) + 1) * (Real.pi / 2)))
    (h_opp : ∀ y₁ ∈ Set.Ioo a b, ∀ y₂ ∈ Set.Ioo b c,
      (u.eval y₁ * v.eval y₁) * (u.eval y₂ * v.eval y₂) < 0) :
    m₂ = m₁ + 1 ∨ m₂ = m₁ - 1 := by
  have hle1 : (m₁ : ℝ) * (Real.pi / 2) ≤ θ b ∧ θ b ≤ ((m₁ : ℝ) + 1) * (Real.pi / 2) := by
    have h_lim : Filter.Tendsto θ (𝓝[Set.Ioo a b] b) (𝓝 (θ b)) :=
      hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_neBot : (𝓝[Set.Ioo a b] b).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hab.ne]; exact Set.right_mem_Icc.mpr hab.le
    exact ⟨ge_of_tendsto h_lim (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (h1 y hy).1.le),
           le_of_tendsto h_lim (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (h1 y hy).2.le)⟩
  have hle2 : (m₂ : ℝ) * (Real.pi / 2) ≤ θ b ∧ θ b ≤ ((m₂ : ℝ) + 1) * (Real.pi / 2) := by
    have h_lim : Filter.Tendsto θ (𝓝[Set.Ioo b c] b) (𝓝 (θ b)) :=
      hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h_neBot : (𝓝[Set.Ioo b c] b).NeBot := by
      apply mem_closure_iff_nhdsWithin_neBot.mp
      rw [closure_Ioo hbc.ne]; exact Set.left_mem_Icc.mpr hbc.le
    exact ⟨ge_of_tendsto h_lim (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (h2 y hy).1.le),
           le_of_tendsto h_lim (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (h2 y hy).2.le)⟩
  have hm_diff : m₂ = m₁ ∨ m₂ = m₁ + 1 ∨ m₂ = m₁ - 1 := by
    have h_a : (m₁ : ℝ) * (Real.pi / 2) ≤ ((m₂ : ℝ) + 1) * (Real.pi / 2) := le_trans hle1.1 hle2.2
    have h_b : (m₂ : ℝ) * (Real.pi / 2) ≤ ((m₁ : ℝ) + 1) * (Real.pi / 2) := le_trans hle2.1 hle1.2
    have h_a' : m₁ ≤ m₂ + 1 := by exact_mod_cast le_of_mul_le_mul_right h_a (half_pos Real.pi_pos)
    have h_b' : m₂ ≤ m₁ + 1 := by exact_mod_cast le_of_mul_le_mul_right h_b (half_pos Real.pi_pos)
    omega
  rcases hm_diff with rfl | h_up | h_dn
  · exfalso
    have hy1 : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
    have hy2 : (b + c) / 2 ∈ Set.Ioo b c := ⟨by linarith, by linarith⟩
    have h_opp' := h_opp ((a + b) / 2) hy1 ((b + c) / 2) hy2
    have h_sin_mul_pos : 0 < Real.sin (2 * θ ((a + b) / 2)) * Real.sin (2 * θ ((b + c) / 2)) := by
      have hx1 := h1 _ hy1
      have hx2 := h2 _ hy2
      set x1 : ℝ := 2 * θ ((a + b) / 2)
      set x2 : ℝ := 2 * θ ((b + c) / 2)
      have hx1_mem : x1 ∈ Set.Ioo ((m₂ : ℝ) * Real.pi) (((m₂ : ℝ) + 1) * Real.pi) :=
        ⟨by dsimp only [x1]; linarith [hx1.1], by dsimp only [x1]; linarith [hx1.2]⟩
      have hx2_mem : x2 ∈ Set.Ioo ((m₂ : ℝ) * Real.pi) (((m₂ : ℝ) + 1) * Real.pi) :=
        ⟨by dsimp only [x2]; linarith [hx2.1], by dsimp only [x2]; linarith [hx2.2]⟩
      have h_pos_shift : ∀ x : ℝ, x ∈ Set.Ioo ((m₂ : ℝ) * Real.pi) (((m₂ : ℝ) + 1) * Real.pi) →
          0 < (-1 : ℝ) ^ m₂ * Real.sin x := by
        intro x hx
        have h_eq : Real.sin (x - (m₂ : ℝ) * Real.pi) = (-1 : ℝ) ^ m₂ * Real.sin x := by
          rw [Real.sin_sub_int_mul_pi]
        rw [← h_eq]
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
      have hp1 := h_pos_shift x1 hx1_mem
      have hp2 := h_pos_shift x2 hx2_mem
      have h_sq : ((-1 : ℝ) ^ m₂) ^ 2 = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
        norm_num
      have h_mul := mul_pos hp1 hp2
      have h_eq' : ((-1 : ℝ) ^ m₂ * Real.sin x1) * ((-1 : ℝ) ^ m₂ * Real.sin x2) =
          Real.sin x1 * Real.sin x2 := by
        calc ((-1 : ℝ) ^ m₂ * Real.sin x1) * ((-1 : ℝ) ^ m₂ * Real.sin x2)
            = ((-1 : ℝ) ^ m₂) ^ 2 * (Real.sin x1 * Real.sin x2) := by ring
          _ = Real.sin x1 * Real.sin x2 := by rw [h_sq, one_mul]
      linarith
    have h_uv_pos : 0 < (u.eval ((a + b) / 2) * v.eval ((a + b) / 2)) *
        (u.eval ((b + c) / 2) * v.eval ((b + c) / 2)) := by
      have h_eq1 : u.eval ((a + b) / 2) * v.eval ((a + b) / 2) =
          (sgn * R ((a + b) / 2)) ^ 2 / 2 * Real.sin (2 * θ ((a + b) / 2)) := by
        rw [hu_eq, hv_eq, Real.sin_two_mul]; ring
      have h_eq2 : u.eval ((b + c) / 2) * v.eval ((b + c) / 2) =
          (sgn * R ((b + c) / 2)) ^ 2 / 2 * Real.sin (2 * θ ((b + c) / 2)) := by
        rw [hu_eq, hv_eq, Real.sin_two_mul]; ring
      rw [h_eq1, h_eq2]
      have hc1 : 0 < (sgn * R ((a + b) / 2)) ^ 2 / 2 := by
        have := mul_ne_zero hsgn_ne (hR_pos ((a + b) / 2)).ne'; positivity
      have hc2 : 0 < (sgn * R ((b + c) / 2)) ^ 2 / 2 := by
        have := mul_ne_zero hsgn_ne (hR_pos ((b + c) / 2)).ne'; positivity
      nlinarith [mul_pos hc1 hc2, h_sin_mul_pos]
    linarith
  · exact Or.inl h_up
  · exact Or.inr h_dn

private lemma polar_rep_of_roots_re_ne (p : Polynomial ℝ) (hlead_ne : p.leadingCoeff ≠ 0)
    (h_roots_re_ne : ∀ z ∈ (Polynomial.map (algebraMap ℝ ℂ) p).roots, z.re ≠ 0) :
    ∃ (θ R : ℝ → ℝ) (sgn : ℝ) (k_neg k_pos : ℕ),
      k_neg = ((Polynomial.map (algebraMap ℝ ℂ) p).roots.filter (fun z : ℂ => z.re < 0)).card ∧
      k_pos = ((Polynomial.map (algebraMap ℝ ℂ) p).roots.filter (fun z : ℂ => 0 < z.re)).card ∧
      (∀ y : ℝ, 0 < R y) ∧
      k_neg + k_pos = p.natDegree ∧
      sgn ≠ 0 ∧
      (∀ y : ℝ, (hermiteU p).eval y = sgn * R y * Real.cos (θ y)) ∧
      (∀ y : ℝ, (hermiteV p).eval y = sgn * R y * Real.sin (θ y)) ∧
      Continuous θ ∧
      Tendsto θ atBot (𝓝 (-((k_neg : ℝ) - k_pos) * (Real.pi / 2))) ∧
      Tendsto θ atTop (𝓝 (((k_neg : ℝ) - k_pos) * (Real.pi / 2))) := by
  let pC : Polynomial ℂ := Polynomial.map (algebraMap ℝ ℂ) p
  have h_splits : pC.Splits := IsAlgClosed.splits pC
  have h_eq_prod : pC = C (p.leadingCoeff : ℂ) * (pC.roots.map fun z => X - C z).prod := by
    have h1 := h_splits.eq_prod_roots
    simpa [pC, leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] using h1
  have h_roots_card : pC.roots.card = p.natDegree := by
    rw [← h_splits.natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
  let α : ℂ → ℝ → ℝ := fun z y =>
    if z.re < 0 then Real.arctan ((y - z.im) / (-z.re)) else Real.arctan ((z.im - y) / z.re)
  let θ : ℝ → ℝ := fun y => (pC.roots.map fun z => α z y).sum
  let R : ℝ → ℝ := fun y => |p.leadingCoeff| * (pC.roots.map fun z => ‖Complex.I * y - z‖).prod
  have hR_pos : ∀ y : ℝ, 0 < R y := by
    intro y
    apply mul_pos (abs_pos.mpr hlead_ne)
    apply Multiset.prod_pos
    intro r hr
    rw [Multiset.mem_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    rw [norm_pos_iff, sub_ne_zero]
    intro heq
    have hre : (Complex.I * y).re = z.re := congr_arg Complex.re heq
    simp at hre
    exact h_roots_re_ne z hz hre.symm
  let k_neg : ℕ := (pC.roots.filter (fun z : ℂ => z.re < 0)).card
  let k_pos : ℕ := (pC.roots.filter (fun z : ℂ => 0 < z.re)).card
  have hk_sum : k_neg + k_pos = p.natDegree := by
    have h_part : pC.roots = pC.roots.filter (fun z : ℂ => z.re < 0) +
        pC.roots.filter (fun z : ℂ => 0 < z.re) := by
      ext z
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter]
      by_cases hz : z ∈ pC.roots
      · rcases lt_trichotomy z.re 0 with h | h | h
        · simp [h, not_lt.mpr h.le]
        · exact absurd h (h_roots_re_ne z hz)
        · simp [h, not_lt.mpr h.le]
      · simp [Multiset.count_eq_zero.mpr hz]
    rw [← h_roots_card]
    conv_rhs => rw [h_part, Multiset.card_add]
  let sgn : ℝ := (if 0 < p.leadingCoeff then 1 else -1) * (-1 : ℝ) ^ k_pos
  have hsgn_ne : sgn ≠ 0 := by
    dsimp only [sgn]; split_ifs <;> positivity
  have h_polar : ∀ y : ℝ, aeval (Complex.I * y) p =
      (sgn * R y : ℂ) * Complex.exp (Complex.I * θ y) := by
    intro y
    rw [aeval_def, ← eval_map, ← show pC = Polynomial.map (algebraMap ℝ ℂ) p from rfl, h_eq_prod]
    simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
      eval_sub, eval_X]
    have h_prod_gen : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re ≠ 0) →
        (s.map fun z => Complex.I * y - z).prod =
          ((-1 : ℝ) ^ (s.filter (fun z : ℂ => 0 < z.re)).card *
            (s.map fun z => ‖Complex.I * y - z‖).prod : ℂ) *
            Complex.exp (Complex.I * (s.map fun z => α z y).sum) := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha_ne : a.re ≠ 0 := hs a (Multiset.mem_cons_self a s)
        have ih' := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, Complex.ofReal_mul,
          Complex.ofReal_add]
        rcases lt_or_gt_of_ne ha_ne with ha_neg | ha_pos
        · have ha_eq : Complex.I * y - a = (‖Complex.I * y - a‖ : ℂ) *
              Complex.exp (Complex.I * α a y) := by
            have h_mk : Complex.I * y - a = ⟨-a.re, y - a.im⟩ := by apply Complex.ext <;> simp
            rw [h_mk]
            simpa [α, ha_neg] using polar_of_re_pos (-a.re) (y - a.im) (neg_pos.mpr ha_neg)
          have h_filt : (a ::ₘ s).filter (fun z : ℂ => 0 < z.re) =
              s.filter (fun z : ℂ => 0 < z.re) := by
            simp [not_lt.mpr ha_neg.le]
          rw [h_filt]
          conv_lhs => rw [ha_eq, ih']
          rw [mul_add, Complex.exp_add]
          push_cast; ring
        · have ha_eq : Complex.I * y - a = (-1 : ℂ) * (‖Complex.I * y - a‖ : ℂ) *
              Complex.exp (Complex.I * α a y) := by
            have h_mk : -(Complex.I * y - a) = ⟨a.re, a.im - y⟩ := by apply Complex.ext <;> simp
            have h1 := polar_of_re_pos a.re (a.im - y) ha_pos
            rw [← h_mk, norm_neg] at h1
            have h2 := congr_arg Neg.neg h1
            simp only [neg_neg] at h2
            conv_lhs => rw [h2]
            simp [α, not_lt.mpr ha_pos.le]
          have h_filt : (a ::ₘ s).filter (fun z : ℂ => 0 < z.re) =
              a ::ₘ (s.filter (fun z : ℂ => 0 < z.re)) := by
            simp [ha_pos]
          rw [h_filt, Multiset.card_cons, pow_succ]
          conv_lhs => rw [ha_eq, ih']
          rw [mul_add, Complex.exp_add]
          push_cast; ring
    rw [h_prod_gen pC.roots h_roots_re_ne]
    have h_lead_abs : (p.leadingCoeff : ℂ) =
        ((if 0 < p.leadingCoeff then (1 : ℝ) else -1) * |p.leadingCoeff| : ℂ) := by
      split_ifs with h
      · simp [abs_of_pos h]
      · have hneg : p.leadingCoeff < 0 := lt_of_le_of_ne (not_lt.mp h) hlead_ne
        simp [abs_of_neg hneg]
    rw [h_lead_abs]
    simp only [sgn, R, θ, k_pos, Complex.ofReal_mul]
    push_cast; ring
  have hu_eq : ∀ y : ℝ, (hermiteU p).eval y = sgn * R y * Real.cos (θ y) := by
    intro y
    have h1 := congr_arg Complex.re (h_polar y)
    rw [aeval_I_mul_eq] at h1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero] at h1
    rw [mul_comm Complex.I _, Complex.exp_mul_I] at h1
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] using h1
  have hv_eq : ∀ y : ℝ, (hermiteV p).eval y = sgn * R y * Real.sin (θ y) := by
    intro y
    have h1 := congr_arg Complex.im (h_polar y)
    rw [aeval_I_mul_eq] at h1
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, add_zero, one_mul] at h1
    rw [mul_comm Complex.I _, Complex.exp_mul_I] at h1
    simpa [Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_im] using h1
  have hθ_cont : Continuous θ := by
    apply continuous_multiset_sum
    intro z _
    dsimp only [α]
    split_ifs
    · exact Real.continuous_arctan.comp ((continuous_id.sub continuous_const).div_const _)
    · exact Real.continuous_arctan.comp ((continuous_const.sub continuous_id).div_const _)
  have hθ_atBot : Tendsto θ atBot (𝓝 (-((k_neg : ℝ) - k_pos) * (Real.pi / 2))) := by
    have h_each : ∀ z ∈ pC.roots, Tendsto (fun y => α z y) atBot
        (𝓝 (if z.re < 0 then -(Real.pi / 2) else Real.pi / 2)) := by
      intro z hz
      dsimp only [α]
      split_ifs with hz_neg
      · refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
        exact (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const (neg_pos.mpr hz_neg)
      · have hz_pos : 0 < z.re := lt_of_le_of_ne (not_lt.mp hz_neg) (h_roots_re_ne z hz).symm
        refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
        simpa [sub_eq_add_neg] using
          ((tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop).atTop_div_const hz_pos)
    have h_sum := tendsto_multiset_sum pC.roots h_each
    have h_lim_eq : (pC.roots.map fun z => if z.re < 0 then -(Real.pi / 2) else Real.pi / 2).sum =
        -((k_neg : ℝ) - k_pos) * (Real.pi / 2) := by
      have : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re ≠ 0) →
          (s.map fun z => if z.re < 0 then -(Real.pi / 2) else Real.pi / 2).sum =
            -((s.filter (·.re < 0)).card : ℝ) * (Real.pi / 2) +
              ((s.filter (0 < ·.re)).card : ℝ) * (Real.pi / 2) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          have ih' := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
          simp only [Multiset.map_cons, Multiset.sum_cons, ih']
          rcases lt_or_gt_of_ne (hs a (Multiset.mem_cons_self a s)) with ha | ha
          · simp [ha, not_lt.mpr ha.le]
            ring
          · simp [not_lt.mpr ha.le, ha]
            ring
      rw [this pC.roots h_roots_re_ne]
      dsimp only [k_neg, k_pos]; ring
    simpa [θ, h_lim_eq] using h_sum
  have hθ_atTop : Tendsto θ atTop (𝓝 (((k_neg : ℝ) - k_pos) * (Real.pi / 2))) := by
    have h_each : ∀ z ∈ pC.roots, Tendsto (fun y => α z y) atTop
        (𝓝 (if z.re < 0 then Real.pi / 2 else -(Real.pi / 2))) := by
      intro z hz
      dsimp only [α]
      split_ifs with hz_neg
      · refine (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp ?_
        exact (tendsto_id.atTop_add tendsto_const_nhds).atTop_div_const (neg_pos.mpr hz_neg)
      · have hz_pos : 0 < z.re := lt_of_le_of_ne (not_lt.mp hz_neg) (h_roots_re_ne z hz).symm
        refine (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp ?_
        simpa [sub_eq_add_neg] using
          ((tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot).atBot_div_const hz_pos)
    have h_sum := tendsto_multiset_sum pC.roots h_each
    have h_lim_eq : (pC.roots.map fun z => if z.re < 0 then Real.pi / 2 else -(Real.pi / 2)).sum =
        ((k_neg : ℝ) - k_pos) * (Real.pi / 2) := by
      have : ∀ s : Multiset ℂ, (∀ z ∈ s, z.re ≠ 0) →
          (s.map fun z => if z.re < 0 then Real.pi / 2 else -(Real.pi / 2)).sum =
            ((s.filter (·.re < 0)).card : ℝ) * (Real.pi / 2) -
              ((s.filter (0 < ·.re)).card : ℝ) * (Real.pi / 2) := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | @cons a s ih =>
          have ih' := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
          simp only [Multiset.map_cons, Multiset.sum_cons, ih']
          rcases lt_or_gt_of_ne (hs a (Multiset.mem_cons_self a s)) with ha | ha
          · simp [ha, not_lt.mpr ha.le]
            ring
          · simp [not_lt.mpr ha.le, ha]
            ring
      rw [this pC.roots h_roots_re_ne]
      dsimp only [k_neg, k_pos]; ring
    simpa [θ, h_lim_eq] using h_sum
  exact ⟨θ, R, sgn, k_neg, k_pos, rfl, rfl, hR_pos, hk_sum, hsgn_ne, hu_eq, hv_eq,
    hθ_cont, hθ_atBot, hθ_atTop⟩

private lemma winding_count_ge2
    (θ : ℝ → ℝ) (u v : Polynomial ℝ) (sgn : ℝ) (R : ℝ → ℝ)
    (n k_neg k_pos : ℕ) (S T : Finset ℝ) (L : List ℝ)
    (hdeg2 : 1 < n)
    (hθ_cont : Continuous θ)
    (hu_eq : ∀ y : ℝ, u.eval y = sgn * R y * Real.cos (θ y))
    (hv_eq : ∀ y : ℝ, v.eval y = sgn * R y * Real.sin (θ y))
    (hsgn_ne : sgn ≠ 0) (hR_pos : ∀ y : ℝ, 0 < R y)
    (hu_iff : ∀ y : ℝ, u.eval y = 0 ↔ y ∈ S)
    (hv_iff : ∀ y : ℝ, v.eval y = 0 ↔ y ∈ T)
    (hST_disj : Disjoint S T)
    (h_uv : ∀ r₁ r₂ : ℝ, r₁ < r₂ → u.eval r₁ = 0 → u.eval r₂ = 0 → ∃ s ∈ Set.Ioo r₁ r₂, v.eval s = 0)
    (h_vu : ∀ s₁ s₂ : ℝ, s₁ < s₂ → v.eval s₁ = 0 → v.eval s₂ = 0 → ∃ r ∈ Set.Ioo s₁ s₂, u.eval r = 0)
    (hS_even : Even n → S.card = n)
    (hS_odd : Odd n → S.card = n - 1)
    (hL_len : L.length = 2 * n - 1)
    (hL_sorted : L.Pairwise (· < ·))
    (hL_mem : ∀ y : ℝ, y ∈ L ↔ y ∈ S ∪ T)
    (hL_no_between : ∀ j (hj : j + 1 < L.length), ∀ y ∈ Set.Ioo L[j] L[j + 1], y ∉ S ∪ T)
    (hL_nodup : L.Nodup)
    (h_step : ∀ j (hj : j + 1 < L.length), ∃ m : ℤ,
      (∀ y ∈ Set.Ioo L[j] L[j + 1], θ y ∈ Set.Ioo ((m : ℝ) * (Real.pi / 2)) (((m : ℝ) + 1) * (Real.pi / 2))) ∧
      ((θ L[j] = (m : ℝ) * (Real.pi / 2) ∧ θ L[j + 1] = ((m : ℝ) + 1) * (Real.pi / 2)) ∨
       (θ L[j] = ((m : ℝ) + 1) * (Real.pi / 2) ∧ θ L[j + 1] = (m : ℝ) * (Real.pi / 2))))
    (h_uv_sign_change : ∀ j (hj : j < L.length) (a b : ℝ),
      a < L[j] → L[j] < b → (∀ y ∈ Set.Icc a b, y ≠ L[j] → y ∉ S ∪ T) →
      (u.eval a * v.eval a) * (u.eval b * v.eval b) < 0)
    (h_no_lt0 : ∀ y < L[0]'(by rw [hL_len]; omega), y ∉ S ∪ T)
    (h_no_gt_last : ∀ y > L[L.length - 1]'(by rw [hL_len]; omega), y ∉ S ∪ T)
    (m_lo m_hi : ℤ)
    (hm_lo_in : ∀ y < L[0]'(by rw [hL_len]; omega),
      θ y ∈ Set.Ioo ((m_lo : ℝ) * (Real.pi / 2)) (((m_lo : ℝ) + 1) * (Real.pi / 2)))
    (hm_hi_in : ∀ y > L[L.length - 1]'(by rw [hL_len]; omega),
      θ y ∈ Set.Ioo ((m_hi : ℝ) * (Real.pi / 2)) (((m_hi : ℝ) + 1) * (Real.pi / 2)))
    (h_end_neg : -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (m_lo : ℝ) * (Real.pi / 2) ∨
      -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((m_lo : ℝ) + 1) * (Real.pi / 2))
    (h_end_pos : ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (m_hi : ℝ) * (Real.pi / 2) ∨
      ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((m_hi : ℝ) + 1) * (Real.pi / 2))
    (hk_sum : k_neg + k_pos = n) :
    |((k_neg : ℤ) - k_pos)| = (n : ℤ) := by
  have h_step_same := quadrant_step_same θ u v sgn R hθ_cont hu_eq hv_eq hsgn_ne hR_pos
  have hL_ge2 : 2 ≤ L.length := by omega
  let M : ℕ → ℤ := fun j =>
    if j = 0 then m_lo
    else if hj : j < L.length then (h_step (j - 1) (by omega)).choose
    else m_hi
  have hM_in : ∀ j ≤ L.length,
      (j = 0 → ∀ y < L[0], θ y ∈ Set.Ioo ((M j : ℝ) * (Real.pi / 2)) (((M j : ℝ) + 1) * (Real.pi / 2))) ∧
      (∀ (hj1 : 1 ≤ j) (hj2 : j < L.length), ∀ y ∈ Set.Ioo (L[j - 1]) (L[j]),
        θ y ∈ Set.Ioo ((M j : ℝ) * (Real.pi / 2)) (((M j : ℝ) + 1) * (Real.pi / 2))) ∧
      (j = L.length → ∀ y > L[L.length - 1],
        θ y ∈ Set.Ioo ((M j : ℝ) * (Real.pi / 2)) (((M j : ℝ) + 1) * (Real.pi / 2))) := by
    intro j _
    refine ⟨fun h0 => ?_, fun hj1 hj2 => ?_, fun hlen => ?_⟩
    · subst h0
      simp only [M, ↓reduceIte]
      exact hm_lo_in
    · have hj0 : j ≠ 0 := by omega
      simp only [M, hj0, ↓reduceIte, hj2, ↓reduceDIte]
      have h_spec := (h_step (j - 1) (by omega)).choose_spec.1
      have h_eq_L : L[j - 1 + 1]'(by omega) = L[j] := by congr 1; omega
      intro y hy
      rw [← h_eq_L] at hy
      exact h_spec y hy
    · have hj0 : j ≠ 0 := by omega
      have hj_nlt : ¬ (j < L.length) := by omega
      simp only [M, hj0, ↓reduceIte, hj_nlt, ↓reduceDIte]
      exact hm_hi_in
  have hM_step : ∀ j < L.length, M (j + 1) = M j + 1 ∨ M (j + 1) = M j - 1 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have h_lt0 : L[0] < L[1] :=
        (List.pairwise_iff_getElem.mp hL_sorted) 0 1 (by omega) hL_ge2 (by omega)
      exact h_step_same (L[0] - 1) (L[0]) (L[1]) (M 0) (M 1) (sub_one_lt (L[0])) h_lt0
        (fun y hy => (hM_in 0 (by omega)).1 rfl y hy.2)
        ((hM_in 1 (by omega)).2.1 (by omega) hL_ge2)
        (fun y₁ hy₁ y₂ hy₂ => h_uv_sign_change 0 (by omega) y₁ y₂ hy₁.2 hy₂.1
          (fun y hy hne => by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact h_no_lt0 y hlt
            · exact hL_no_between 0 hL_ge2 y ⟨hgt, lt_of_le_of_lt hy.2 hy₂.2⟩))
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hj_last | hj_mid
      · have h_lt : L[j - 1] < L[j] :=
          (List.pairwise_iff_getElem.mp hL_sorted) (j - 1) j (by omega) hj (by omega)
        have hj_eq1 : j = L.length - 1 := by omega
        refine h_step_same (L[j - 1]) (L[j]) (L[j] + 1) (M j) (M (j + 1)) h_lt (lt_add_one (L[j]))
          ((hM_in j (by omega)).2.1 hj_pos hj)
          (fun y hy => (hM_in (j + 1) (by omega)).2.2 (by omega) y
            (lt_of_eq_of_lt (by congr 1; omega) hy.1))
          (fun y₁ hy₁ y₂ hy₂ => h_uv_sign_change j hj y₁ y₂ hy₁.2 hy₂.1
            (fun y hy hne => by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hL_no_between (j - 1) (by omega) y
                  ⟨lt_of_lt_of_le hy₁.1 hy.1, lt_of_lt_of_eq hlt (by congr 1; omega)⟩
              · exact h_no_gt_last y (lt_of_eq_of_lt (by congr 1; omega) hgt)))
      · have h1 : L[j - 1] < L[j] :=
          (List.pairwise_iff_getElem.mp hL_sorted) (j - 1) j (by omega) hj (by omega)
        have h2 : L[j] < L[j + 1] :=
          (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) hj hj_mid (by omega)
        exact h_step_same (L[j - 1]) (L[j]) (L[j + 1]) (M j) (M (j + 1)) h1 h2
          ((hM_in j (by omega)).2.1 hj_pos hj)
          ((hM_in (j + 1) (by omega)).2.1 (by omega) hj_mid)
          (fun y₁ hy₁ y₂ hy₂ => h_uv_sign_change j hj y₁ y₂ hy₁.2 hy₂.1
            (fun y hy hne => by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact hL_no_between (j - 1) (by omega) y
                  ⟨lt_of_lt_of_le hy₁.1 hy.1, lt_of_lt_of_eq hlt (by congr 1; omega)⟩
              · exact hL_no_between j hj_mid y ⟨hgt, lt_of_le_of_lt hy.2 hy₂.2⟩))
  have hθ_shared : ∀ j (hj : j < L.length),
      (M (j + 1) = M j + 1 → θ (L[j]) = ((M j : ℝ) + 1) * (Real.pi / 2)) ∧
      (M (j + 1) = M j - 1 → θ (L[j]) = (M j : ℝ) * (Real.pi / 2)) := by
    intro j hj
    have hle1 : (M j : ℝ) * (Real.pi / 2) ≤ θ (L[j]) ∧ θ (L[j]) ≤ ((M j : ℝ) + 1) * (Real.pi / 2) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · have h_lim : Filter.Tendsto θ (𝓝[<] (L[0])) (𝓝 (θ (L[0]))) :=
          hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_ev : ∀ᶠ y in 𝓝[<] (L[0]),
            (M 0 : ℝ) * (Real.pi / 2) ≤ θ y ∧ θ y ≤ ((M 0 : ℝ) + 1) * (Real.pi / 2) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact ⟨((hM_in 0 (by omega)).1 rfl y hy).1.le, ((hM_in 0 (by omega)).1 rfl y hy).2.le⟩
        exact ⟨ge_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.1)),
               le_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.2))⟩
      · have h_lt : L[j - 1] < L[j] :=
          (List.pairwise_iff_getElem.mp hL_sorted) (j - 1) j (by omega) hj (by omega)
        have h_lim : Filter.Tendsto θ (𝓝[Set.Ioo (L[j - 1]) (L[j])] (L[j])) (𝓝 (θ (L[j]))) :=
          hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_neBot : (𝓝[Set.Ioo (L[j - 1]) (L[j])] (L[j])).NeBot := by
          apply mem_closure_iff_nhdsWithin_neBot.mp
          rw [closure_Ioo h_lt.ne]; exact Set.right_mem_Icc.mpr h_lt.le
        have h_ev : ∀ᶠ y in 𝓝[Set.Ioo (L[j - 1]) (L[j])] (L[j]),
            (M j : ℝ) * (Real.pi / 2) ≤ θ y ∧ θ y ≤ ((M j : ℝ) + 1) * (Real.pi / 2) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact ⟨((hM_in j (by omega)).2.1 hj_pos hj y hy).1.le,
                 ((hM_in j (by omega)).2.1 hj_pos hj y hy).2.le⟩
        exact ⟨ge_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.1)),
               le_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.2))⟩
    have hle2 : (M (j + 1) : ℝ) * (Real.pi / 2) ≤ θ (L[j]) ∧
        θ (L[j]) ≤ ((M (j + 1) : ℝ) + 1) * (Real.pi / 2) := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with hj_last | hj_mid
      · have h_lim : Filter.Tendsto θ (𝓝[>] (L[j])) (𝓝 (θ (L[j]))) :=
          hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_ev : ∀ᶠ y in 𝓝[>] (L[j]),
            (M (j + 1) : ℝ) * (Real.pi / 2) ≤ θ y ∧ θ y ≤ ((M (j + 1) : ℝ) + 1) * (Real.pi / 2) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hy' : y > L[L.length - 1] := lt_of_eq_of_lt (by congr 1; omega) hy
          exact ⟨((hM_in (j + 1) (by omega)).2.2 (by omega) y hy').1.le,
                 ((hM_in (j + 1) (by omega)).2.2 (by omega) y hy').2.le⟩
        exact ⟨ge_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.1)),
               le_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.2))⟩
      · have h_lt : L[j] < L[j + 1] :=
          (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) hj hj_mid (by omega)
        have h_lim : Filter.Tendsto θ (𝓝[Set.Ioo (L[j]) (L[j + 1])] (L[j])) (𝓝 (θ (L[j]))) :=
          hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_neBot : (𝓝[Set.Ioo (L[j]) (L[j + 1])] (L[j])).NeBot := by
          apply mem_closure_iff_nhdsWithin_neBot.mp
          rw [closure_Ioo h_lt.ne]; exact Set.left_mem_Icc.mpr h_lt.le
        have h_ev : ∀ᶠ y in 𝓝[Set.Ioo (L[j]) (L[j + 1])] (L[j]),
            (M (j + 1) : ℝ) * (Real.pi / 2) ≤ θ y ∧ θ y ≤ ((M (j + 1) : ℝ) + 1) * (Real.pi / 2) := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact ⟨((hM_in (j + 1) (by omega)).2.1 (by omega) hj_mid y hy).1.le,
                 ((hM_in (j + 1) (by omega)).2.1 (by omega) hj_mid y hy).2.le⟩
        exact ⟨ge_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.1)),
               le_of_tendsto h_lim (Filter.Eventually.mono h_ev (fun _ h => h.2))⟩
    refine ⟨fun hup => ?_, fun hdn => ?_⟩
    · rw [hup] at hle2; push_cast at hle2
      exact le_antisymm hle1.2 hle2.1
    · rw [hdn] at hle2; push_cast at hle2; rw [sub_add_cancel] at hle2
      exact le_antisymm hle2.2 hle1.1
  have hM_all : ∀ j ≤ L.length,
      (M 1 = M 0 + 1 → M j = M 0 + j) ∧ (M 1 = M 0 - 1 → M j = M 0 - j) := by
    intro j hj
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j with _ | j
      · simp
      · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · exact ⟨fun h => by simp [h], fun h => by simp [h]⟩
        · have ih_j := ih j (by omega) (by omega)
          have ih_prev := ih (j - 1) (by omega) (by omega)
          constructor
          · intro h1
            have h_j := ih_j.1 h1
            have h_jm1 := ih_prev.1 h1
            have h_step_j := hM_step j (by omega)
            rcases h_step_j with h_up | h_dn
            · rw [h_up, h_j]; push_cast; ring
            · exfalso
              have h_step_prev : M (j - 1 + 1) = M (j - 1) + 1 := by
                rw [show j - 1 + 1 = j by omega, h_j, h_jm1, Nat.cast_sub hj_pos]; push_cast; omega
              have hθ_prev := (hθ_shared (j - 1) (by omega)).1 h_step_prev
              have hθ_curr := (hθ_shared j (by omega)).2 h_dn
              have h_eq' : θ (L[j - 1]) = θ (L[j]) := by
                rw [hθ_prev, hθ_curr, h_j, h_jm1, Nat.cast_sub hj_pos]; push_cast; ring
              have h_eq_L : L[j - 1 + 1]'(by omega) = L[j] := by congr 1; omega
              obtain ⟨m, -, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h_step (j - 1) (by omega)
              · rw [h_eq_L] at hb
                have h_pi := mul_right_cancel₀ (half_pos Real.pi_pos).ne' (ha.symm.trans (h_eq'.trans hb))
                linarith only [h_pi]
              · rw [h_eq_L] at hb
                have h_pi := mul_right_cancel₀ (half_pos Real.pi_pos).ne' (ha.symm.trans (h_eq'.trans hb))
                linarith only [h_pi]
          · intro h1
            have h_j := ih_j.2 h1
            have h_jm1 := ih_prev.2 h1
            have h_step_j := hM_step j (by omega)
            rcases h_step_j with h_up | h_dn
            · exfalso
              have h_step_prev : M (j - 1 + 1) = M (j - 1) - 1 := by
                rw [show j - 1 + 1 = j by omega, h_j, h_jm1, Nat.cast_sub hj_pos]; push_cast; omega
              have hθ_prev := (hθ_shared (j - 1) (by omega)).2 h_step_prev
              have hθ_curr := (hθ_shared j (by omega)).1 h_up
              have h_eq' : θ (L[j - 1]) = θ (L[j]) := by
                rw [hθ_prev, hθ_curr, h_j, h_jm1, Nat.cast_sub hj_pos]; push_cast; ring
              have h_eq_L : L[j - 1 + 1]'(by omega) = L[j] := by congr 1; omega
              obtain ⟨m, -, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := h_step (j - 1) (by omega)
              · rw [h_eq_L] at hb
                have h_pi := mul_right_cancel₀ (half_pos Real.pi_pos).ne' (ha.symm.trans (h_eq'.trans hb))
                linarith only [h_pi]
              · rw [h_eq_L] at hb
                have h_pi := mul_right_cancel₀ (half_pos Real.pi_pos).ne' (ha.symm.trans (h_eq'.trans hb))
                linarith only [h_pi]
            · rw [h_dn, h_j]; push_cast; ring
  have hM0_eq : M 0 = m_lo := by simp [M]
  have hML_eq : M L.length = m_hi := by simp [M, show L.length ≠ 0 by omega]
  have h_alt : ∀ j (hj : j + 1 < L.length), (L[j] ∈ S ↔ L[j + 1] ∈ T) ∧ (L[j] ∈ T ↔ L[j + 1] ∈ S) := by
    intro j hj
    have h_lt : L[j] < L[j + 1] :=
      (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) (by omega) hj (by omega)
    have h1 : L[j] ∈ S ∪ T := (hL_mem _).mp (List.getElem_mem _)
    have h2 : L[j + 1] ∈ S ∪ T := (hL_mem _).mp (List.getElem_mem _)
    have h_not_SS : ¬ (L[j] ∈ S ∧ L[j + 1] ∈ S) := by
      rintro ⟨ha, hb⟩
      obtain ⟨s, hs, hsv⟩ := h_uv (L[j]) (L[j + 1]) h_lt ((hu_iff _).mpr ha) ((hu_iff _).mpr hb)
      exact hL_no_between j hj s hs (Finset.mem_union_right S ((hv_iff s).mp hsv))
    have h_not_TT : ¬ (L[j] ∈ T ∧ L[j + 1] ∈ T) := by
      rintro ⟨ha, hb⟩
      obtain ⟨r, hr, hru⟩ := h_vu (L[j]) (L[j + 1]) h_lt ((hv_iff _).mpr ha) ((hv_iff _).mpr hb)
      exact hL_no_between j hj r hr (Finset.mem_union_left T ((hu_iff r).mp hru))
    rcases Finset.mem_union.mp h1 with h1S | h1T <;> rcases Finset.mem_union.mp h2 with h2S | h2T
    · exact absurd ⟨h1S, h2S⟩ h_not_SS
    · exact ⟨⟨fun _ => h2T, fun _ => h1S⟩, ⟨fun h => absurd h (Finset.disjoint_left.mp hST_disj h1S),
        fun h => absurd h (Finset.disjoint_right.mp hST_disj h2T)⟩⟩
    · exact ⟨⟨fun h => absurd h (Finset.disjoint_right.mp hST_disj h1T),
        fun h => absurd h (Finset.disjoint_left.mp hST_disj h2S)⟩, ⟨fun _ => h2S, fun _ => h1T⟩⟩
    · exact absurd ⟨h1T, h2T⟩ h_not_TT
  have h_par_elem : ∀ j (hj : j < L.length),
      (j % 2 = 0 → (L[j] ∈ S ↔ L[0] ∈ S) ∧ (L[j] ∈ T ↔ L[0] ∈ T)) ∧
      (j % 2 = 1 → (L[j] ∈ S ↔ L[0] ∈ T) ∧ (L[j] ∈ T ↔ L[0] ∈ S)) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have ih' := ih (by omega)
      have halt := h_alt j hj
      rcases Nat.mod_two_eq_zero_or_one j with hj0 | hj1
      · have hj1' : (j + 1) % 2 = 1 := by omega
        constructor
        · intro h; omega
        · intro _
          exact ⟨⟨fun h => (ih'.1 hj0).2.mp (halt.2.mpr h), fun h => halt.2.mp ((ih'.1 hj0).2.mpr h)⟩,
                 ⟨fun h => (ih'.1 hj0).1.mp (halt.1.mpr h), fun h => halt.1.mp ((ih'.1 hj0).1.mpr h)⟩⟩
      · have hj0' : (j + 1) % 2 = 0 := by omega
        constructor
        · intro _
          exact ⟨⟨fun h => (ih'.2 hj1).2.mp (halt.2.mpr h), fun h => halt.2.mp ((ih'.2 hj1).2.mpr h)⟩,
                 ⟨fun h => (ih'.2 hj1).1.mp (halt.1.mpr h), fun h => halt.1.mp ((ih'.2 hj1).1.mpr h)⟩⟩
        · intro h; omega
  have h_count_S : (L[0] ∈ S → S.card = n) ∧ (L[0] ∈ T → S.card = n - 1) := by
    have h_bij : ∀ (P : ℝ → Prop) [DecidablePred P],
        (∀ x ∈ S, P x) → (∀ x ∈ L, P x → x ∈ S) →
        (Finset.filter (fun j : Fin L.length => P L[j]) Finset.univ).card = S.card := by
      intro P _ hS_P hL_P
      refine Finset.card_bij (fun j _ => L[j]) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        exact hL_P L[j] (List.getElem_mem _) hj.2
      · intro j₁ _ j₂ _ heq
        exact (List.nodup_iff_injective_getElem.mp hL_nodup) heq
      · intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem x).mpr (Finset.mem_union_left T hx))
        exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_P _ hx⟩, rfl⟩
    have h_eq_S : S.card = (Finset.filter (fun j : Fin L.length => L[j] ∈ S) Finset.univ).card :=
      (h_bij (· ∈ S) (fun _ h => h) (fun _ _ h => h)).symm
    constructor
    · intro h0
      rw [h_eq_S]
      have h_filt : Finset.filter (fun j : Fin L.length => L[j] ∈ S) Finset.univ =
          Finset.filter (fun j : Fin L.length => j.val % 2 = 0) Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Nat.mod_two_eq_zero_or_one j.val with h | h
        · simp [h, (h_par_elem j.val j.isLt).1 h, h0]
        · simp [h, (h_par_elem j.val j.isLt).2 h, Finset.disjoint_left.mp hST_disj h0]
      rw [h_filt]
      have h_ev_card : ∀ N m : ℕ, N = 2 * m + 1 →
          (Finset.filter (fun j : Fin N => j.val % 2 = 0) Finset.univ).card = m + 1 := by
        intro N m hN
        rw [← Fintype.card_fin (m + 1), ← Finset.card_univ]
        refine Finset.card_bij (fun j _ => (⟨j.val / 2, by omega⟩ : Fin (m + 1))) ?_ ?_ ?_
        · intro j _; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_filter] at hj₁ hj₂
          have h1 := Fin.mk.inj heq
          ext; omega
        · intro k _
          refine ⟨⟨2 * k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Fin.ext (by simp)⟩
      rw [h_ev_card L.length (n - 1) (by omega)]; omega
    · intro h0
      rw [h_eq_S]
      have h_filt : Finset.filter (fun j : Fin L.length => L[j] ∈ S) Finset.univ =
          Finset.filter (fun j : Fin L.length => j.val % 2 = 1) Finset.univ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Nat.mod_two_eq_zero_or_one j.val with h | h
        · simp [h, (h_par_elem j.val j.isLt).1 h, Finset.disjoint_right.mp hST_disj h0]
        · simp [h, (h_par_elem j.val j.isLt).2 h, h0]
      rw [h_filt]
      have h_odd_card : ∀ N m : ℕ, N = 2 * m + 1 →
          (Finset.filter (fun j : Fin N => j.val % 2 = 1) Finset.univ).card = m := by
        intro N m hN
        rw [← Fintype.card_fin m, ← Finset.card_univ]
        refine Finset.card_bij (fun j hj => (⟨j.val / 2, by
          rw [Finset.mem_filter] at hj; have := j.isLt; omega⟩ : Fin m)) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_univ _
        · intro j₁ hj₁ j₂ hj₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
          have h1 := Fin.mk.inj heq
          ext; omega
        · intro k _
          refine ⟨⟨2 * k.val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Fin.ext (by simp; omega)⟩
      rw [h_odd_card L.length (n - 1) (by omega)]
  have h0_mem : Even n → L[0] ∈ S := by
    intro heven
    have hS_eq : S.card = n := hS_even heven
    rcases Finset.mem_union.mp ((hL_mem (L[0])).mp (List.getElem_mem _)) with h | h
    · exact h
    · exfalso; have := h_count_S.2 h; omega
  have h0_mem_odd : Odd n → L[0] ∈ T := by
    intro hodd
    have hS_eq : S.card = n - 1 := hS_odd hodd
    rcases Finset.mem_union.mp ((hL_mem (L[0])).mp (List.getElem_mem _)) with h | h
    · exfalso; have := h_count_S.1 h; omega
    · exact h
  have h_last_even : (L.length - 1) % 2 = 0 := by omega
  have h_ne_neg : θ (L[0]) ≠ -((k_neg : ℝ) - k_pos) * (Real.pi / 2) := by
    intro heq
    rcases Nat.even_or_odd n with heven | hodd
    · have hS0 := h0_mem heven
      have hcos0 : Real.cos (θ (L[0])) = 0 := ((hu_iff _).mpr hS0 |> fun h => by
        rw [hu_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
      have hk_even : Even ((k_neg : ℤ) - k_pos) := by
        obtain ⟨m, hm⟩ := heven
        have : (k_neg : ℤ) + k_pos = 2 * m := by exact_mod_cast hk_sum.trans (by omega)
        exact ⟨m - k_pos, by omega⟩
      obtain ⟨r, hr⟩ := hk_even
      rw [heq] at hcos0
      have h_eq' : -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((-r : ℤ) : ℝ) * Real.pi := by
        have : -((k_neg : ℤ) - k_pos) = 2 * (-r) := by omega
        have h' : -((k_neg : ℝ) - k_pos) = 2 * ((-r : ℤ) : ℝ) := by exact_mod_cast this
        rw [h']; ring
      rw [h_eq', Real.cos_int_mul_pi] at hcos0
      exact absurd hcos0 (zpow_ne_zero _ (by norm_num))
    · have hT0 := h0_mem_odd hodd
      have hsin0 : Real.sin (θ (L[0])) = 0 := ((hv_iff _).mpr hT0 |> fun h => by
        rw [hv_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
      have hk_odd : Odd ((k_neg : ℤ) - k_pos) := by
        obtain ⟨m, hm⟩ := hodd
        have : (k_neg : ℤ) + k_pos = 2 * m + 1 := by exact_mod_cast hk_sum.trans (by omega)
        exact ⟨m - k_pos, by omega⟩
      obtain ⟨r, hr⟩ := hk_odd
      rw [heq] at hsin0
      have h_eq' : -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((-r - 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
        have : -((k_neg : ℤ) - k_pos) = 2 * (-r - 1) + 1 := by omega
        have h' : -((k_neg : ℝ) - k_pos) = 2 * ((-r - 1 : ℤ) : ℝ) + 1 := by exact_mod_cast this
        rw [h']; ring
      rw [h_eq', Real.sin_add_pi_div_two, Real.cos_int_mul_pi] at hsin0
      exact absurd hsin0 (zpow_ne_zero _ (by norm_num))
  have h_ne_pos : θ (L[L.length - 1]) ≠ ((k_neg : ℝ) - k_pos) * (Real.pi / 2) := by
    intro heq
    rcases Nat.even_or_odd n with heven | hodd
    · have hS0 := h0_mem heven
      have hS_last : L[L.length - 1] ∈ S := ((h_par_elem (L.length - 1) (by omega)).1 h_last_even).1.mpr hS0
      have hcos0 : Real.cos (θ (L[L.length - 1])) = 0 := ((hu_iff _).mpr hS_last |> fun h => by
        rw [hu_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
      have hk_even : Even ((k_neg : ℤ) - k_pos) := by
        obtain ⟨m, hm⟩ := heven
        have : (k_neg : ℤ) + k_pos = 2 * m := by exact_mod_cast hk_sum.trans (by omega)
        exact ⟨m - k_pos, by omega⟩
      obtain ⟨r, hr⟩ := hk_even
      rw [heq] at hcos0
      have h_eq' : ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (r : ℝ) * Real.pi := by
        have : (k_neg : ℤ) - k_pos = 2 * r := by omega
        have h' : ((k_neg : ℝ) - k_pos) = 2 * (r : ℝ) := by exact_mod_cast this
        rw [h']; ring
      rw [h_eq', Real.cos_int_mul_pi] at hcos0
      exact absurd hcos0 (zpow_ne_zero _ (by norm_num))
    · have hT0 := h0_mem_odd hodd
      have hT_last : L[L.length - 1] ∈ T := ((h_par_elem (L.length - 1) (by omega)).1 h_last_even).2.mpr hT0
      have hsin0 : Real.sin (θ (L[L.length - 1])) = 0 := ((hv_iff _).mpr hT_last |> fun h => by
        rw [hv_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
      have hk_odd : Odd ((k_neg : ℤ) - k_pos) := by
        obtain ⟨m, hm⟩ := hodd
        have : (k_neg : ℤ) + k_pos = 2 * m + 1 := by exact_mod_cast hk_sum.trans (by omega)
        exact ⟨m - k_pos, by omega⟩
      obtain ⟨r, hr⟩ := hk_odd
      rw [heq] at hsin0
      have h_eq' : ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (r : ℝ) * Real.pi + Real.pi / 2 := by
        have : (k_neg : ℤ) - k_pos = 2 * r + 1 := by omega
        have h' : ((k_neg : ℝ) - k_pos) = 2 * (r : ℝ) + 1 := by exact_mod_cast this
        rw [h']; ring
      rw [h_eq', Real.sin_add_pi_div_two, Real.cos_int_mul_pi] at hsin0
      exact absurd hsin0 (zpow_ne_zero _ (by norm_num))
  rcases hM_step 0 (by omega) with h_up | h_dn
  · have hM_end := (hM_all L.length (le_refl _)).1 h_up
    have hθ0 := (hθ_shared 0 (by omega)).1 h_up
    have hM_last_up : M L.length = M (L.length - 1) + 1 := by
      have h1 := (hM_all (L.length - 1) (by omega)).1 h_up
      rw [hM_end, h1]; omega
    have hθ_last := (hθ_shared (L.length - 1) (by omega)).1 (by rwa [show L.length - 1 + 1 = L.length by omega])
    have h_neg' : -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (M 0 : ℝ) * (Real.pi / 2) := by
      rw [hM0_eq]
      rcases h_end_neg with h | h
      · exact h
      · exact absurd (hθ0.trans (by rw [hM0_eq]; exact h.symm)) h_ne_neg
    have h_pos' : ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((M L.length : ℝ) + 1) * (Real.pi / 2) := by
      rw [hML_eq]
      rcases h_end_pos with h | h
      · exfalso
        have hm : (M (L.length - 1) : ℝ) + 1 = m_hi := by exact_mod_cast hM_last_up.symm.trans hML_eq
        apply h_ne_pos
        calc θ (L[L.length - 1]) = ((M (L.length - 1) : ℝ) + 1) * (Real.pi / 2) := hθ_last
          _ = (m_hi : ℝ) * (Real.pi / 2) := by rw [hm]
          _ = ((k_neg : ℝ) - k_pos) * (Real.pi / 2) := h.symm
      · exact h
    have h1 : -((k_neg : ℝ) - k_pos) = M 0 :=
      mul_right_cancel₀ (half_pos Real.pi_pos).ne' h_neg'
    have h2 : (k_neg : ℝ) - k_pos = M L.length + 1 :=
      mul_right_cancel₀ (half_pos Real.pi_pos).ne' h_pos'
    have h3 : 2 * ((k_neg : ℝ) - k_pos) = 2 * n := by
      have h_m : (M L.length : ℝ) = M 0 + L.length := by exact_mod_cast hM_end
      have h_l : (L.length : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [hL_len, Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have h4 : (k_neg : ℤ) - k_pos = n := by
      have h4r : ((k_neg : ℝ) - k_pos) = (n : ℝ) := by linarith
      exact_mod_cast h4r
    rw [h4]; simp
  · have hM_end := (hM_all L.length (le_refl _)).2 h_dn
    have hθ0 := (hθ_shared 0 (by omega)).2 h_dn
    have hM_last_dn : M L.length = M (L.length - 1) - 1 := by
      have h1 := (hM_all (L.length - 1) (by omega)).2 h_dn
      rw [hM_end, h1]; omega
    have hθ_last := (hθ_shared (L.length - 1) (by omega)).2 (by rwa [show L.length - 1 + 1 = L.length by omega])
    have h_neg' : -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((M 0 : ℝ) + 1) * (Real.pi / 2) := by
      rw [hM0_eq]
      rcases h_end_neg with h | h
      · exact absurd (hθ0.trans (by rw [hM0_eq]; exact h.symm)) h_ne_neg
      · exact h
    have h_pos' : ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (M L.length : ℝ) * (Real.pi / 2) := by
      rw [hML_eq]
      rcases h_end_pos with h | h
      · exact h
      · exfalso
        have hm : (M (L.length - 1) : ℝ) = (m_hi : ℝ) + 1 := by
          have : M (L.length - 1) = m_hi + 1 := by omega
          exact_mod_cast this
        apply h_ne_pos
        calc θ (L[L.length - 1]) = (M (L.length - 1) : ℝ) * (Real.pi / 2) := hθ_last
          _ = ((m_hi : ℝ) + 1) * (Real.pi / 2) := by rw [hm]
          _ = ((k_neg : ℝ) - k_pos) * (Real.pi / 2) := h.symm
    have h1 : -((k_neg : ℝ) - k_pos) = M 0 + 1 :=
      mul_right_cancel₀ (half_pos Real.pi_pos).ne' h_neg'
    have h2 : (k_neg : ℝ) - k_pos = M L.length :=
      mul_right_cancel₀ (half_pos Real.pi_pos).ne' h_pos'
    have h3 : 2 * ((k_neg : ℝ) - k_pos) = -2 * n := by
      have h_m : (M L.length : ℝ) = M 0 - L.length := by exact_mod_cast hM_end
      have h_l : (L.length : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [hL_len, Nat.cast_sub (by omega)]; push_cast; ring
      linarith
    have h4 : (k_neg : ℤ) - k_pos = -n := by
      have h4r : ((k_neg : ℝ) - k_pos) = -(n : ℝ) := by linarith
      exact_mod_cast h4r
    rw [h4, abs_neg]; simp

private lemma isHurwitz_of_hermiteBiehler {p : Polynomial ℝ} (h_hb : HermiteBiehlerInterlacing p) :
    IsHurwitz p := by
  rcases h_hb with ⟨hdeg, hprod, h_no_common, h_uv, h_vu, ⟨S, hScard, hS⟩, ⟨T, hTcard, hT⟩⟩
  have hlead_ne : p.leadingCoeff ≠ 0 := fun h => by simp [h] at hprod
  have hp_ne : p ≠ 0 := leadingCoeff_ne_zero.mp hlead_ne
  have hu_ne : hermiteU p ≠ 0 := hermiteU_ne_zero hdeg hprod
  have hv_ne : hermiteV p ≠ 0 := hermiteV_ne_zero hdeg hprod
  obtain ⟨hu_prod, hu_iff⟩ := eval_eq_prod_of_card_roots hu_ne hScard (hermiteU_natDegree_le p) hS
  obtain ⟨hv_prod, hv_iff⟩ := eval_eq_prod_of_card_roots hv_ne hTcard (hermiteV_natDegree_le p) hT
  have hST_disj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro y hyS hyT
    exact h_no_common y ((hu_iff y).mpr hyS) ((hv_iff y).mpr hyT)
  let pC : Polynomial ℂ := Polynomial.map (algebraMap ℝ ℂ) p
  have h_splits : pC.Splits := IsAlgClosed.splits pC
  have h_eq_prod : pC = C (p.leadingCoeff : ℂ) * (pC.roots.map fun z => X - C z).prod := by
    have h1 := h_splits.eq_prod_roots
    simpa [pC, leadingCoeff_map_of_injective (algebraMap ℝ ℂ).injective] using h1
  have h_roots_card : pC.roots.card = p.natDegree := by
    rw [← h_splits.natDegree_eq_card_roots]
    exact natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective p
  have h_roots_re_ne : ∀ z ∈ pC.roots, z.re ≠ 0 := by
    intro z hz hre0
    have hz_eq : z = Complex.I * z.im := by apply Complex.ext <;> simp [hre0]
    have h_aeval : aeval (Complex.I * z.im) p = 0 := by
      rw [← hz_eq, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hz
    rw [aeval_I_mul_eq] at h_aeval
    have hre := congr_arg Complex.re h_aeval
    have him := congr_arg Complex.im h_aeval
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, one_mul, zero_add, Complex.zero_im] at him
    exact h_no_common z.im hre him
  obtain ⟨θ, R, sgn, k_neg, k_pos, hk_neg_eq, hk_pos_eq, hR_pos, hk_sum, hsgn_ne,
    hu_eq, hv_eq, hθ_cont, hθ_atBot, hθ_atTop⟩ :=
    polar_rep_of_roots_re_ne p hlead_ne h_roots_re_ne
  have h_quad : ∀ a b : ℝ, a < b → (∀ y ∈ Set.Ioo a b, y ∉ S ∪ T) →
      ∃ m : ℤ, (∀ y ∈ Set.Ioo a b, θ y ∈ Set.Ioo ((m : ℝ) * (Real.pi / 2)) (((m : ℝ) + 1) * (Real.pi / 2))) ∧
        (∀ y ∈ Set.Ioo a b,
          (Even m → 0 < (hermiteU p).eval y * (hermiteV p).eval y) ∧
          (Odd m → (hermiteU p).eval y * (hermiteV p).eval y < 0)) := by
    intro a b hab h_no
    set y₀ := (a + b) / 2
    have hy₀ : y₀ ∈ Set.Ioo a b := ⟨by dsimp only [y₀]; linarith, by dsimp only [y₀]; linarith⟩
    have h_sin2_ne : ∀ y ∈ Set.Ioo a b, Real.sin (2 * θ y) ≠ 0 := by
      intro y hy h0
      rw [Real.sin_two_mul, mul_eq_zero, mul_eq_zero] at h0
      rcases h0 with (h0 | hsin) | hcos
      · norm_num at h0
      · exact h_no y hy (Finset.mem_union_right S ((hv_iff y).mp (by rw [hv_eq, hsin, mul_zero])))
      · exact h_no y hy (Finset.mem_union_left T ((hu_iff y).mp (by rw [hu_eq, hcos, mul_zero])))
    set m : ℤ := ⌊2 * θ y₀ / Real.pi⌋
    have hm_lo : (m : ℝ) * (Real.pi / 2) < θ y₀ := by
      have h_ne : 2 * θ y₀ / Real.pi ≠ m := by
        intro heq
        have : 2 * θ y₀ = (m : ℝ) * Real.pi := by
          field_simp [Real.pi_ne_zero] at heq ⊢; linarith
        exact h_sin2_ne y₀ hy₀ (by rw [this, Real.sin_int_mul_pi])
      have h_le : (m : ℝ) ≤ 2 * θ y₀ / Real.pi := Int.floor_le _
      have h_lt : (m : ℝ) < 2 * θ y₀ / Real.pi := lt_of_le_of_ne h_le h_ne.symm
      rw [lt_div_iff₀ Real.pi_pos] at h_lt
      linarith
    have hm_hi : θ y₀ < ((m : ℝ) + 1) * (Real.pi / 2) := by
      have h_lt : 2 * θ y₀ / Real.pi < (m : ℝ) + 1 := Int.lt_floor_add_one _
      rw [div_lt_iff₀ Real.pi_pos] at h_lt
      linarith
    have h_in : ∀ y ∈ Set.Ioo a b, θ y ∈ Set.Ioo ((m : ℝ) * (Real.pi / 2)) (((m : ℝ) + 1) * (Real.pi / 2)) := by
      intro y hy
      by_contra h_out
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at h_out
      rcases h_out with hle | hle
      · have h_mem : (m : ℝ) * (Real.pi / 2) ∈ Set.Icc (θ y) (θ y₀) := ⟨hle, hm_lo.le⟩
        rcases le_total y y₀ with hyy₀ | hy₀y
        · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc hyy₀ hθ_cont.continuousOn h_mem
          exact h_sin2_ne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hy₀.2⟩
            (by rw [hz_eq, show 2 * ((m : ℝ) * (Real.pi / 2)) = (m : ℝ) * Real.pi by ring,
              Real.sin_int_mul_pi])
        · have h_mem' : (m : ℝ) * (Real.pi / 2) ∈ Set.Icc (θ y) (θ y₀) := h_mem
          obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hy₀y hθ_cont.continuousOn h_mem'
          exact h_sin2_ne z ⟨lt_of_lt_of_le hy₀.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
            (by rw [hz_eq, show 2 * ((m : ℝ) * (Real.pi / 2)) = (m : ℝ) * Real.pi by ring,
              Real.sin_int_mul_pi])
      · have h_mem : ((m : ℝ) + 1) * (Real.pi / 2) ∈ Set.Icc (θ y₀) (θ y) := ⟨hm_hi.le, hle⟩
        rcases le_total y₀ y with hy₀y | hyy₀
        · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc hy₀y hθ_cont.continuousOn h_mem
          exact h_sin2_ne z ⟨lt_of_lt_of_le hy₀.1 hz.1, lt_of_le_of_lt hz.2 hy.2⟩
            (by rw [hz_eq, show 2 * (((m : ℝ) + 1) * (Real.pi / 2)) = ((m + 1 : ℤ) : ℝ) * Real.pi
              by push_cast; ring, Real.sin_int_mul_pi])
        · obtain ⟨z, hz, hz_eq⟩ := intermediate_value_Icc' hyy₀ hθ_cont.continuousOn h_mem
          exact h_sin2_ne z ⟨lt_of_lt_of_le hy.1 hz.1, lt_of_le_of_lt hz.2 hy₀.2⟩
            (by rw [hz_eq, show 2 * (((m : ℝ) + 1) * (Real.pi / 2)) = ((m + 1 : ℤ) : ℝ) * Real.pi
              by push_cast; ring, Real.sin_int_mul_pi])
    refine ⟨m, h_in, fun y hy => ?_⟩
    have h_uv_eq : (hermiteU p).eval y * (hermiteV p).eval y =
        (sgn * R y) ^ 2 / 2 * Real.sin (2 * θ y) := by
      rw [hu_eq, hv_eq, Real.sin_two_mul]; ring
    have h_pref_pos : 0 < (sgn * R y) ^ 2 / 2 := by
      have : sgn * R y ≠ 0 := mul_ne_zero hsgn_ne (hR_pos y).ne'
      positivity
    have hy_in := h_in y hy
    have h2_mem : 2 * θ y ∈ Set.Ioo ((m : ℝ) * Real.pi) (((m : ℝ) + 1) * Real.pi) := by
      constructor <;> linarith [hy_in.1, hy_in.2]
    rw [h_uv_eq]
    constructor
    · intro hm_even
      obtain ⟨k, hk⟩ := hm_even
      have h_sin_pos : 0 < Real.sin (2 * θ y) := by
        have h_shift : Real.sin (2 * θ y - (2 * (k : ℝ)) * Real.pi) = Real.sin (2 * θ y) := by
          rw [show 2 * θ y - 2 * (k : ℝ) * Real.pi = 2 * θ y + (-k : ℤ) * (2 * Real.pi) by
            push_cast; ring]
          exact Real.sin_add_int_mul_two_pi _ _
        rw [← h_shift]
        have hk' : (m : ℝ) = 2 * (k : ℝ) := by push_cast [hk]; ring
        rw [hk'] at h2_mem
        apply Real.sin_pos_of_pos_of_lt_pi
        · linarith [h2_mem.1]
        · linarith [h2_mem.2]
      exact mul_pos h_pref_pos h_sin_pos
    · intro hm_odd
      obtain ⟨k, hk⟩ := hm_odd
      have h_sin_neg : Real.sin (2 * θ y) < 0 := by
        have h_shift : Real.sin (2 * θ y - (2 * (k : ℝ) + 2) * Real.pi) = Real.sin (2 * θ y) := by
          rw [show 2 * θ y - (2 * (k : ℝ) + 2) * Real.pi = 2 * θ y + (-(k + 1) : ℤ) * (2 * Real.pi) by
            push_cast; ring]
          exact Real.sin_add_int_mul_two_pi _ _
        rw [← h_shift]
        have hk' : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        rw [hk'] at h2_mem
        apply Real.sin_neg_of_neg_of_neg_pi_lt
        · linarith [h2_mem.2]
        · linarith [h2_mem.1]
      exact mul_neg_of_pos_of_neg h_pref_pos h_sin_neg
  let L : List ℝ := (S ∪ T).sort (· ≤ ·)
  have hL_len : L.length = 2 * p.natDegree - 1 := by
    rw [Finset.length_sort, Finset.card_union_of_disjoint hST_disj, hScard, hTcard]
    rcases Nat.even_or_odd p.natDegree with ⟨m, hm⟩ | ⟨m, hm⟩ <;> omega
  have hL_sorted : L.Pairwise (· < ·) :=
    ((S ∪ T).pairwise_sort (· ≤ ·)).and ((S ∪ T).sort_nodup (· ≤ ·)) |>.imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hL_mem : ∀ y, y ∈ L ↔ y ∈ S ∪ T := fun y => (S ∪ T).mem_sort _
  have hL_no_between : ∀ j : ℕ, (hj : j + 1 < L.length) →
      ∀ y ∈ Set.Ioo (L[j]) (L[j + 1]), y ∉ S ∪ T := by
    intro j hj y hy hyST
    rw [← hL_mem] at hyST
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hyST
    have h_pair := List.pairwise_iff_getElem.mp hL_sorted
    rcases lt_trichotomy k j with hkj | rfl | hkj
    · linarith [h_pair k j hk (by omega) hkj, hy.1]
    · linarith [hy.1]
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hj1k
      · linarith [hy.2]
      · linarith [h_pair (j + 1) k (by omega) hk hj1k, hy.2]
  have h_step : ∀ j : ℕ, (hj : j + 1 < L.length) →
      ∃ m : ℤ,
        (∀ y ∈ Set.Ioo (L[j]) (L[j + 1]), θ y ∈ Set.Ioo ((m : ℝ) * (Real.pi / 2)) (((m : ℝ) + 1) * (Real.pi / 2))) ∧
        ((θ (L[j]) = (m : ℝ) * (Real.pi / 2) ∧ θ (L[j + 1]) = ((m : ℝ) + 1) * (Real.pi / 2)) ∨
         (θ (L[j]) = ((m : ℝ) + 1) * (Real.pi / 2) ∧ θ (L[j + 1]) = (m : ℝ) * (Real.pi / 2))) := by
    intro j hj
    have h_lt : L[j] < L[j + 1] := (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) (by omega) hj (by omega)
    obtain ⟨m, hm_in, _⟩ := h_quad (L[j]) (L[j + 1]) h_lt (hL_no_between j hj)
    have h_end : ∀ x, (x = L[j] ∨ x = L[j + 1]) →
        (θ x = (m : ℝ) * (Real.pi / 2) ∨ θ x = ((m : ℝ) + 1) * (Real.pi / 2)) := by
      intro x hx
      have hx_mem : x ∈ S ∪ T := (hL_mem x).mp (by rcases hx with rfl | rfl <;> exact List.getElem_mem _)
      have h_sin2_x : Real.sin (2 * θ x) = 0 := by
        rw [Real.sin_two_mul]
        rcases Finset.mem_union.mp hx_mem with hxS | hxT
        · have hc : Real.cos (θ x) = 0 := by
            have := (hu_iff x).mpr hxS
            rw [hu_eq, mul_eq_zero] at this
            exact this.resolve_left (mul_ne_zero hsgn_ne (hR_pos x).ne')
          simp [hc]
        · have hs : Real.sin (θ x) = 0 := by
            have := (hv_iff x).mpr hxT
            rw [hv_eq, mul_eq_zero] at this
            exact this.resolve_left (mul_ne_zero hsgn_ne (hR_pos x).ne')
          simp [hs]
      have h_le : (m : ℝ) * (Real.pi / 2) ≤ θ x ∧ θ x ≤ ((m : ℝ) + 1) * (Real.pi / 2) := by
        have h_lim : Filter.Tendsto θ (𝓝[Set.Ioo (L[j]) (L[j + 1])] x) (𝓝 (θ x)) :=
          hθ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have h_neBot : (𝓝[Set.Ioo (L[j]) (L[j + 1])] x).NeBot := by
          apply mem_closure_iff_nhdsWithin_neBot.mp
          rw [closure_Ioo h_lt.ne]
          rcases hx with rfl | rfl
          · exact Set.left_mem_Icc.mpr h_lt.le
          · exact Set.right_mem_Icc.mpr h_lt.le
        exact ⟨ge_of_tendsto h_lim (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hm_in y hy).1.le),
               le_of_tendsto h_lim (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hm_in y hy).2.le)⟩
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h_sin2_x
      have hk_range : k = m ∨ k = m + 1 := by
        have h1 : (m : ℝ) * Real.pi ≤ (k : ℝ) * Real.pi := by linarith [h_le.1]
        have h2 : (k : ℝ) * Real.pi ≤ ((m : ℝ) + 1) * Real.pi := by linarith [h_le.2]
        have h1' : m ≤ k := by exact_mod_cast le_of_mul_le_mul_right h1 Real.pi_pos
        have h2' : k ≤ m + 1 := by exact_mod_cast le_of_mul_le_mul_right h2 Real.pi_pos
        omega
      rcases hk_range with rfl | rfl
      · exact Or.inl (by linarith)
      · exact Or.inr (by push_cast at hk; linarith)
    have h_ne : θ (L[j]) ≠ θ (L[j + 1]) := by
      intro heq
      have h_no_diff : ¬ ((L[j] ∈ S ∧ L[j + 1] ∈ T) ∨ (L[j] ∈ T ∧ L[j + 1] ∈ S)) := by
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · have hc : Real.cos (θ (L[j])) = 0 := ((hu_iff _).mpr h1 |> fun h => by
            rw [hu_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
          have hs : Real.sin (θ (L[j + 1])) = 0 := ((hv_iff _).mpr h2 |> fun h => by
            rw [hv_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
          rw [← heq] at hs
          have h1' := Real.sin_sq_add_cos_sq (θ (L[j]))
          rw [hs, hc] at h1'; norm_num at h1'
        · have hs : Real.sin (θ (L[j])) = 0 := ((hv_iff _).mpr h1 |> fun h => by
            rw [hv_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
          have hc : Real.cos (θ (L[j + 1])) = 0 := ((hu_iff _).mpr h2 |> fun h => by
            rw [hu_eq, mul_eq_zero] at h; exact h.resolve_left (mul_ne_zero hsgn_ne (hR_pos _).ne'))
          rw [← heq] at hc
          have h1' := Real.sin_sq_add_cos_sq (θ (L[j]))
          rw [hs, hc] at h1'; norm_num at h1'
      have hj_mem : L[j] ∈ S ∪ T := (hL_mem _).mp (List.getElem_mem _)
      have hj1_mem : L[j + 1] ∈ S ∪ T := (hL_mem _).mp (List.getElem_mem _)
      rcases Finset.mem_union.mp hj_mem with h1 | h1 <;>
        rcases Finset.mem_union.mp hj1_mem with h2 | h2
      · obtain ⟨s, hs, hsv⟩ := h_uv (L[j]) (L[j + 1]) h_lt ((hu_iff _).mpr h1) ((hu_iff _).mpr h2)
        exact hL_no_between j hj s hs (Finset.mem_union_right S ((hv_iff s).mp hsv))
      · exact h_no_diff (Or.inl ⟨h1, h2⟩)
      · exact h_no_diff (Or.inr ⟨h1, h2⟩)
      · obtain ⟨r, hr, hru⟩ := h_vu (L[j]) (L[j + 1]) h_lt ((hv_iff _).mpr h1) ((hv_iff _).mpr h2)
        exact hL_no_between j hj r hr (Finset.mem_union_left T ((hu_iff r).mp hru))
    refine ⟨m, hm_in, ?_⟩
    rcases h_end (L[j]) (Or.inl rfl) with h1 | h1 <;>
      rcases h_end (L[j + 1]) (Or.inr rfl) with h2 | h2
    · exact absurd (h1.trans h2.symm) h_ne
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) h_ne
  have h_uv_sign_change : ∀ j : ℕ, (hj : j < L.length) →
      ∀ a b : ℝ, a < L[j] → L[j] < b →
        (∀ y ∈ Set.Icc a b, y ≠ L[j] → y ∉ S ∪ T) →
        ((hermiteU p).eval a * (hermiteV p).eval a) *
          ((hermiteU p).eval b * (hermiteV p).eval b) < 0 := by
    intro j hj a b ha hb h_no
    have h_eq : ((hermiteU p).eval a * (hermiteV p).eval a) *
          ((hermiteU p).eval b * (hermiteV p).eval b) =
        ((hermiteU p).eval a * (hermiteU p).eval b) *
          ((hermiteV p).eval a * (hermiteV p).eval b) := by ring
    rw [h_eq]
    have hj_mem : L[j] ∈ S ∪ T := (hL_mem _).mp (List.getElem_mem _)
    rcases Finset.mem_union.mp hj_mem with hjS | hjT
    · have hu_neg : (hermiteU p).eval a * (hermiteU p).eval b < 0 := by
        rw [hu_prod a, hu_prod b]
        exact sign_change_of_prod (leadingCoeff_ne_zero.mpr hu_ne) hjS ha hb
          (fun r hr hne ⟨h1, h2⟩ => h_no r ⟨h1, h2⟩ hne (Finset.mem_union_left T hr))
      have hv_pos : 0 < (hermiteV p).eval a * (hermiteV p).eval b := by
        rw [hv_prod a, hv_prod b]
        exact prod_pos_of_prod_same_sign (leadingCoeff_ne_zero.mpr hv_ne) (lt_trans ha hb)
          (fun s hs ⟨h1, h2⟩ => by
            by_cases heq : s = L[j]
            · subst heq; exact Finset.disjoint_left.mp hST_disj hjS hs
            · exact h_no s ⟨h1, h2⟩ heq (Finset.mem_union_right S hs))
      exact mul_neg_of_neg_of_pos hu_neg hv_pos
    · have hu_pos : 0 < (hermiteU p).eval a * (hermiteU p).eval b := by
        rw [hu_prod a, hu_prod b]
        exact prod_pos_of_prod_same_sign (leadingCoeff_ne_zero.mpr hu_ne) (lt_trans ha hb)
          (fun r hr ⟨h1, h2⟩ => by
            by_cases heq : r = L[j]
            · subst heq; exact Finset.disjoint_left.mp hST_disj hr hjT
            · exact h_no r ⟨h1, h2⟩ heq (Finset.mem_union_left T hr))
      have hv_neg : (hermiteV p).eval a * (hermiteV p).eval b < 0 := by
        rw [hv_prod a, hv_prod b]
        exact sign_change_of_prod (leadingCoeff_ne_zero.mpr hv_ne) hjT ha hb
          (fun s hs hne ⟨h1, h2⟩ => h_no s ⟨h1, h2⟩ hne (Finset.mem_union_right S hs))
      exact mul_neg_of_pos_of_neg hu_pos hv_neg
  have h_no_lt0 : ∀ y < L[0], y ∉ S ∪ T := by
    intro y hy hyST
    rw [← hL_mem] at hyST
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hyST
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · linarith
    · linarith [(List.pairwise_iff_getElem.mp hL_sorted) 0 k (by omega) hk hk_pos]
  have h_no_gt_last : ∀ y > L[L.length - 1], y ∉ S ∪ T := by
    intro y hy hyST
    rw [← hL_mem] at hyST
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hyST
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk) with rfl | hk_lt
    · linarith
    · linarith [(List.pairwise_iff_getElem.mp hL_sorted) k (L.length - 1) hk (by omega) hk_lt]
  -- Quadrant index `M j` for `j : Fin (2 * p.natDegree)`
  have h_quad_neg : ∃ m_lo : ℤ,
      (∀ y < L[0], θ y ∈ Set.Ioo ((m_lo : ℝ) * (Real.pi / 2)) (((m_lo : ℝ) + 1) * (Real.pi / 2))) ∧
      (∀ y < L[0], (Even m_lo → 0 < (hermiteU p).eval y * (hermiteV p).eval y) ∧
        (Odd m_lo → (hermiteU p).eval y * (hermiteV p).eval y < 0)) := by
    set y_first := L[0]
    obtain ⟨m_lo, hm_in, _⟩ := h_quad (y_first - 1) y_first (by linarith) (fun y hy => h_no_lt0 y hy.2)
    have h_all : ∀ y < y_first, θ y ∈ Set.Ioo ((m_lo : ℝ) * (Real.pi / 2)) (((m_lo : ℝ) + 1) * (Real.pi / 2)) := by
      intro y hy
      by_cases hy1 : y_first - 1 < y
      · exact hm_in y ⟨hy1, hy⟩
      · obtain ⟨m', hm'_in, _⟩ := h_quad (y - 1) y_first (by linarith) (fun z hz => h_no_lt0 z hz.2)
        have hm_eq : m_lo = m' := by
          have h1 := hm_in (y_first - 1 / 2) ⟨by linarith, by linarith⟩
          have h2 := hm'_in (y_first - 1 / 2) ⟨by linarith, by linarith⟩
          have h1' : m_lo < m' + 1 := by
            exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h1.1 h2.2) (half_pos Real.pi_pos).le
          have h2' : m' < m_lo + 1 := by
            exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h2.1 h1.2) (half_pos Real.pi_pos).le
          omega
        rw [hm_eq]
        exact hm'_in y ⟨by linarith, hy⟩
    refine ⟨m_lo, h_all, fun y hy => ?_⟩
    obtain ⟨m', hm'_in, hm'_sign⟩ := h_quad (y - 1) y_first (by linarith) (fun z hz => h_no_lt0 z hz.2)
    have hm_eq : m_lo = m' := by
      have h1 := h_all (y_first - 1 / 2) (by linarith)
      have h2 := hm'_in (y_first - 1 / 2) ⟨by linarith, by linarith⟩
      have h1' : m_lo < m' + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h1.1 h2.2) (half_pos Real.pi_pos).le
      have h2' : m' < m_lo + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h2.1 h1.2) (half_pos Real.pi_pos).le
      omega
    rw [hm_eq]
    exact hm'_sign y ⟨by linarith, hy⟩
  have h_quad_pos : ∃ m_hi : ℤ,
      (∀ y > L[L.length - 1], θ y ∈ Set.Ioo ((m_hi : ℝ) * (Real.pi / 2)) (((m_hi : ℝ) + 1) * (Real.pi / 2))) ∧
      (∀ y > L[L.length - 1], (Even m_hi → 0 < (hermiteU p).eval y * (hermiteV p).eval y) ∧
        (Odd m_hi → (hermiteU p).eval y * (hermiteV p).eval y < 0)) := by
    set y_last := L[L.length - 1]
    obtain ⟨m_hi, hm_in, _⟩ := h_quad y_last (y_last + 1) (by linarith) (fun y hy => h_no_gt_last y hy.1)
    have h_all : ∀ y > y_last, θ y ∈ Set.Ioo ((m_hi : ℝ) * (Real.pi / 2)) (((m_hi : ℝ) + 1) * (Real.pi / 2)) := by
      intro y hy
      by_cases hy1 : y < y_last + 1
      · exact hm_in y ⟨hy, hy1⟩
      · obtain ⟨m', hm'_in, _⟩ := h_quad y_last (y + 1) (by linarith) (fun z hz => h_no_gt_last z hz.1)
        have hm_eq : m_hi = m' := by
          have h1 := hm_in (y_last + 1 / 2) ⟨by linarith, by linarith⟩
          have h2 := hm'_in (y_last + 1 / 2) ⟨by linarith, by linarith⟩
          have h1' : m_hi < m' + 1 := by
            exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h1.1 h2.2) (half_pos Real.pi_pos).le
          have h2' : m' < m_hi + 1 := by
            exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h2.1 h1.2) (half_pos Real.pi_pos).le
          omega
        rw [hm_eq]
        exact hm'_in y ⟨hy, by linarith⟩
    refine ⟨m_hi, h_all, fun y hy => ?_⟩
    obtain ⟨m', hm'_in, hm'_sign⟩ := h_quad y_last (y + 1) (by linarith) (fun z hz => h_no_gt_last z hz.1)
    have hm_eq : m_hi = m' := by
      have h1 := h_all (y_last + 1 / 2) (by linarith)
      have h2 := hm'_in (y_last + 1 / 2) ⟨by linarith, by linarith⟩
      have h1' : m_hi < m' + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h1.1 h2.2) (half_pos Real.pi_pos).le
      have h2' : m' < m_hi + 1 := by
        exact_mod_cast lt_of_mul_lt_mul_right (lt_trans h2.1 h1.2) (half_pos Real.pi_pos).le
      omega
    rw [hm_eq]
    exact hm'_sign y ⟨hy, by linarith⟩
  obtain ⟨m_lo, hm_lo_in, hm_lo_sign⟩ := h_quad_neg
  obtain ⟨m_hi, hm_hi_in, hm_hi_sign⟩ := h_quad_pos
  have h_kneg_eq : |((k_neg : ℤ) - k_pos)| = (p.natDegree : ℤ) := by
    -- Every step `θ (L[j+1]) - θ (L[j])` has the same sign as `θ (L[0]) - θ(-∞)` and `θ(+∞) - θ (L[last])`
    have h_step_same := quadrant_step_same θ (hermiteU p) (hermiteV p) sgn R hθ_cont hu_eq hv_eq
      hsgn_ne hR_pos
    have h_end_neg : -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (m_lo : ℝ) * (Real.pi / 2) ∨
        -((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((m_lo : ℝ) + 1) * (Real.pi / 2) := by
      have h_le : (m_lo : ℝ) * (Real.pi / 2) ≤ -((k_neg : ℝ) - k_pos) * (Real.pi / 2) ∧
          -((k_neg : ℝ) - k_pos) * (Real.pi / 2) ≤ ((m_lo : ℝ) + 1) * (Real.pi / 2) := by
        have h_ev : ∀ᶠ y in atBot,
            (m_lo : ℝ) * (Real.pi / 2) ≤ θ y ∧ θ y ≤ ((m_lo : ℝ) + 1) * (Real.pi / 2) := by
          filter_upwards [eventually_lt_atBot (L[0])] with y hy
          exact ⟨(hm_lo_in y hy).1.le, (hm_lo_in y hy).2.le⟩
        exact ⟨ge_of_tendsto hθ_atBot (Filter.Eventually.mono h_ev (fun _ h => h.1)),
               le_of_tendsto hθ_atBot (Filter.Eventually.mono h_ev (fun _ h => h.2))⟩
      have h1 : (m_lo : ℤ) ≤ -((k_neg : ℤ) - k_pos) := by
        exact_mod_cast le_of_mul_le_mul_right h_le.1 (half_pos Real.pi_pos)
      have h2 : -((k_neg : ℤ) - k_pos) ≤ (m_lo : ℤ) + 1 := by
        exact_mod_cast le_of_mul_le_mul_right h_le.2 (half_pos Real.pi_pos)
      have h_or : -((k_neg : ℤ) - k_pos) = m_lo ∨ -((k_neg : ℤ) - k_pos) = m_lo + 1 := by
        rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Int.le_antisymm h2 h)
      rcases h_or with h | h
      · exact Or.inl (by
          have h' := congr_arg (fun t : ℤ => (t : ℝ) * (Real.pi / 2)) h
          push_cast at h'
          exact h')
      · exact Or.inr (by
          have h' := congr_arg (fun t : ℤ => (t : ℝ) * (Real.pi / 2)) h
          push_cast at h'
          exact h')
    have h_end_pos : ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = (m_hi : ℝ) * (Real.pi / 2) ∨
        ((k_neg : ℝ) - k_pos) * (Real.pi / 2) = ((m_hi : ℝ) + 1) * (Real.pi / 2) := by
      have h_le : (m_hi : ℝ) * (Real.pi / 2) ≤ ((k_neg : ℝ) - k_pos) * (Real.pi / 2) ∧
          ((k_neg : ℝ) - k_pos) * (Real.pi / 2) ≤ ((m_hi : ℝ) + 1) * (Real.pi / 2) := by
        have h_ev : ∀ᶠ y in atTop,
            (m_hi : ℝ) * (Real.pi / 2) ≤ θ y ∧ θ y ≤ ((m_hi : ℝ) + 1) * (Real.pi / 2) := by
          filter_upwards [eventually_gt_atTop (L[L.length - 1])] with y hy
          exact ⟨(hm_hi_in y hy).1.le, (hm_hi_in y hy).2.le⟩
        exact ⟨ge_of_tendsto hθ_atTop (Filter.Eventually.mono h_ev (fun _ h => h.1)),
               le_of_tendsto hθ_atTop (Filter.Eventually.mono h_ev (fun _ h => h.2))⟩
      have h1 : (m_hi : ℤ) ≤ (k_neg : ℤ) - k_pos := by
        exact_mod_cast le_of_mul_le_mul_right h_le.1 (half_pos Real.pi_pos)
      have h2 : (k_neg : ℤ) - k_pos ≤ (m_hi : ℤ) + 1 := by
        exact_mod_cast le_of_mul_le_mul_right h_le.2 (half_pos Real.pi_pos)
      have h_or : (k_neg : ℤ) - k_pos = m_hi ∨ (k_neg : ℤ) - k_pos = m_hi + 1 := by
        rcases eq_or_lt_of_le h1 with h | h
        · exact Or.inl h.symm
        · exact Or.inr (Int.le_antisymm h2 h)
      rcases h_or with h | h
      · exact Or.inl (by
          have h' := congr_arg (fun t : ℤ => (t : ℝ) * (Real.pi / 2)) h
          push_cast at h'
          exact h')
      · exact Or.inr (by
          have h' := congr_arg (fun t : ℤ => (t : ℝ) * (Real.pi / 2)) h
          push_cast at h'
          exact h')
    -- Define `M j` for `0 ≤ j < 2 * p.natDegree`: `M 0 = m_lo`, `M (j+1)` for `j < L.length - 1` is interval `(L[j], L[j+1])`, `M (L.length) = m_hi`
    rcases eq_or_lt_of_le hdeg with hdeg1 | hdeg2
    · have hk_odd : ((k_neg : ℤ) - k_pos) = 1 ∨ ((k_neg : ℤ) - k_pos) = -1 := by
        have : k_neg + k_pos = 1 := by rw [hk_sum, hdeg1]
        omega
      rcases hk_odd with hk1 | hk1
      · rw [hk1, ← hdeg1]; norm_num
      · rw [hk1, ← hdeg1]; norm_num
    · exact winding_count_ge2 θ (hermiteU p) (hermiteV p) sgn R p.natDegree k_neg k_pos S T L
        hdeg2 hθ_cont hu_eq hv_eq hsgn_ne hR_pos hu_iff hv_iff hST_disj h_uv h_vu
        (fun ⟨m, hm⟩ => by rw [hScard]; omega) (fun ⟨m, hm⟩ => by rw [hScard]; omega)
        hL_len hL_sorted hL_mem hL_no_between ((S ∪ T).sort_nodup (· ≤ ·))
        h_step h_uv_sign_change h_no_lt0 h_no_gt_last m_lo m_hi hm_lo_in hm_hi_in
        h_end_neg h_end_pos hk_sum
  have h_pos_or_neg : k_pos = 0 ∨ k_neg = 0 := by
    rcases le_total k_pos k_neg with hle | hle
    · have : (k_neg : ℤ) - k_pos = p.natDegree := by
        rwa [abs_of_nonneg (by omega)] at h_kneg_eq
      left; omega
    · have : (k_pos : ℤ) - k_neg = p.natDegree := by
        rw [abs_of_nonpos (by omega), neg_sub] at h_kneg_eq
        exact h_kneg_eq
      right; omega
  rcases h_pos_or_neg with hk_pos0 | hk_neg0
  · refine ⟨hp_ne, fun z hz => ?_⟩
    have hz_mem : z ∈ pC.roots := (mem_roots (map_ne_zero hp_ne)).mpr
      (by simpa [pC, eval_map, aeval_def] using hz)
    by_contra hle
    push Not at hle
    have hpos : 0 < z.re := lt_of_le_of_ne hle (h_roots_re_ne z hz_mem).symm
    have h_filt_pos : 0 < (pC.roots.filter (fun w : ℂ => 0 < w.re)).card := by
      refine Nat.pos_of_ne_zero fun h0 => ?_
      rw [Multiset.card_eq_zero] at h0
      exact (Multiset.eq_zero_iff_forall_notMem.mp h0) z (Multiset.mem_filter.mpr ⟨hz_mem, hpos⟩)
    exact absurd hk_pos0 (hk_pos_eq ▸ h_filt_pos.ne')
  · exfalso
    let p_refl : Polynomial ℝ := p.comp (-X)
    have hp_refl_ne : p_refl ≠ 0 := by
      intro h0
      have h1 := congr_arg (fun q : Polynomial ℝ => q.comp (-X)) h0
      simp only [p_refl, Polynomial.comp_assoc, neg_comp, X_comp, neg_neg, comp_X, zero_comp] at h1
      exact hp_ne h1
    have hp_refl_hur : IsHurwitz p_refl := by
      refine ⟨hp_refl_ne, fun z hz => ?_⟩
      have hz' : aeval (-z) p = 0 := by simpa [p_refl, aeval_comp] using hz
      have hmem : -z ∈ pC.roots := (mem_roots (map_ne_zero hp_ne)).mpr
        (by simpa [pC, eval_map, aeval_def] using hz')
      have hre_ne : (-z).re ≠ 0 := h_roots_re_ne (-z) hmem
      by_contra hle
      push Not at hle
      have hneg : (-z).re < 0 := lt_of_le_of_ne (by simpa using neg_nonpos.mpr hle) hre_ne
      have h_filt_pos : 0 < (pC.roots.filter (fun w : ℂ => w.re < 0)).card := by
        refine Nat.pos_of_ne_zero fun h0 => ?_
        rw [Multiset.card_eq_zero] at h0
        exact (Multiset.eq_zero_iff_forall_notMem.mp h0) (-z) (Multiset.mem_filter.mpr ⟨hmem, hneg⟩)
      exact absurd hk_neg0 (hk_neg_eq ▸ h_filt_pos.ne')
    have h_refl_deg : p_refl.natDegree = p.natDegree := by simp [p_refl]
    have h_refl_prod : 0 < p_refl.leadingCoeff * p_refl.coeff (p_refl.natDegree - 1) := by
      rcases lt_trichotomy p_refl.leadingCoeff 0 with hneg | hzero | hpos
      · have h_hur_neg : IsHurwitz (-p_refl) :=
          ⟨neg_ne_zero.mpr hp_refl_ne, fun z hz => hp_refl_hur.2 z (by simpa using hz)⟩
        have h_stod := stodola_pos h_hur_neg (by simpa [leadingCoeff_neg] using neg_pos.mpr hneg)
          (p_refl.natDegree - 1) (by simp [natDegree_neg])
        have h1 : (-p_refl).coeff (p_refl.natDegree - 1) = -p_refl.coeff (p_refl.natDegree - 1) := by simp
        rw [h1] at h_stod
        nlinarith
      · exact absurd hzero (leadingCoeff_ne_zero.mpr hp_refl_ne)
      · have h_stod := stodola_pos hp_refl_hur hpos (p_refl.natDegree - 1) (Nat.sub_le _ _)
        exact mul_pos hpos h_stod
    have h_coeff_eq : ∀ k : ℕ, p_refl.coeff k = (-1 : ℝ) ^ k * p.coeff k := by
      intro k
      have h_neg_X : ∀ b : ℕ, (-X : Polynomial ℝ) ^ b = C ((-1 : ℝ) ^ b) * X ^ b := by
        intro b
        induction b with
        | zero => simp
        | succ b ih =>
          rw [pow_succ, ih, pow_succ]
          simp only [C_mul, C_neg, C_1]
          ring
      dsimp only [p_refl]
      rw [comp_eq_sum_left, coeff_sum]
      simp_rw [h_neg_X, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow]
      rw [sum_def]
      by_cases hk : k ∈ p.support
      · rw [Finset.sum_eq_single k (fun _ _ hb => by simp [hb.symm]) (fun h => absurd hk h)]
        simp; ring
      · rw [Finset.sum_eq_zero (fun b hb => by simp [show k ≠ b from fun h => hk (h ▸ hb)]),
          notMem_support_iff.mp hk, mul_zero]
    have h_prod_neg : p_refl.leadingCoeff * p_refl.coeff (p_refl.natDegree - 1) =
        -(p.leadingCoeff * p.coeff (p.natDegree - 1)) := by
      rw [leadingCoeff, h_refl_deg, h_coeff_eq p.natDegree, h_coeff_eq (p.natDegree - 1)]
      rw [← leadingCoeff]
      have h_pow : (-1 : ℝ) ^ p.natDegree * (-1 : ℝ) ^ (p.natDegree - 1) = -1 := by
        rw [← pow_add, show p.natDegree + (p.natDegree - 1) = 2 * (p.natDegree - 1) + 1 by omega,
          pow_succ, pow_mul]
        norm_num
      calc ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff) * ((-1 : ℝ) ^ (p.natDegree - 1) * p.coeff (p.natDegree - 1))
          = ((-1 : ℝ) ^ p.natDegree * (-1 : ℝ) ^ (p.natDegree - 1)) * (p.leadingCoeff * p.coeff (p.natDegree - 1)) := by ring
        _ = -(p.leadingCoeff * p.coeff (p.natDegree - 1)) := by rw [h_pow, neg_one_mul]
    rw [h_prod_neg] at h_refl_prod
    exact absurd h_refl_prod (not_lt.mpr (neg_nonpos.mpr hprod.le))

/-- **Hermite-Biehler theorem**: For `p : Polynomial ℝ` with `1 ≤ p.natDegree`,
`p` is Hurwitz stable if and only if `p(i y) = u(y) + i v(y)` satisfies the
Hermite-Biehler interlacing criterion. -/
theorem hermite_biehler {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree) :
    IsHurwitz p ↔ HermiteBiehlerInterlacing p :=
  ⟨fun hp => hermiteBiehler_of_isHurwitz hp hdeg, isHurwitz_of_hermiteBiehler⟩

/-! ### Routh Reduction and the Routh-Hurwitz Criterion -/

private lemma hermiteU_routhReduce_even {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (heven : Even p.natDegree) (ha1 : p.coeff (p.natDegree - 1) ≠ 0) :
    (∀ y : ℝ, (hermiteV (routhReduce p)).eval y = (hermiteV p).eval y) ∧
    (∀ y : ℝ, (hermiteU (routhReduce p)).eval y =
      (hermiteU p).eval y +
        (p.leadingCoeff / p.coeff (p.natDegree - 1)) * y * (hermiteV p).eval y) := by
  set c := p.leadingCoeff / p.coeff (p.natDegree - 1)
  set q := routhReduce p
  have hq_deg : q.natDegree = p.natDegree - 1 := routhReduce_natDegree hdeg ha1
  obtain ⟨m, hm⟩ := heven
  have hn : p.natDegree = 2 * m := by omega
  have hm_pos : 1 ≤ m := by omega
  have hV_eq : ∀ y : ℝ, (hermiteV q).eval y = (hermiteV p).eval y := by
    intro y
    simp only [hermiteV, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
    simp only [Polynomial.coe_evalRingHom, eval_C, eval_X]
    rw [hq_deg, hn, show (2 * m - 1 + 1) / 2 = m by omega, show (2 * m + 1) / 2 = m by omega]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hcoeff : q.coeff (2 * k + 1) = p.coeff (2 * k + 1) := by
      rw [show q = routhReduce p from rfl, routhReduce_coeff]
      have hmod : (p.natDegree - (2 * k + 1)) % 2 ≠ 0 := by omega
      simp [hmod]
    rw [hcoeff]
  refine ⟨hV_eq, fun y => ?_⟩
  simp only [hermiteU, hermiteV, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
  simp only [Polynomial.coe_evalRingHom, eval_C, eval_X]
  rw [hq_deg, hn, show (2 * m - 1) / 2 + 1 = m by omega, show 2 * m / 2 + 1 = m + 1 by omega,
    show (2 * m + 1) / 2 = m by omega]
  have h_sum_q : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * q.coeff (2 * k) * y ^ (2 * k) =
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k) -
        c * ∑ k ∈ Finset.range m,
          if k = 0 then 0 else (-1 : ℝ) ^ k * p.coeff (2 * k - 1) * y ^ (2 * k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hcoeff : q.coeff (2 * k) =
        if k = 0 then p.coeff (2 * k) else p.coeff (2 * k) - c * p.coeff (2 * k - 1) := by
      rw [show q = routhReduce p from rfl, routhReduce_coeff]
      rcases k with _ | k
      · simp
      · have h1 : 2 * (k + 1) ≤ p.natDegree := by omega
        have h2 : (p.natDegree - 2 * (k + 1)) % 2 = 0 := by omega
        have h3 : 1 ≤ 2 * (k + 1) := by omega
        simp [h1, h2, h3, c]
    rcases k with _ | k
    · simp only [mul_zero, ↓reduceIte] at hcoeff
      simp only [mul_zero, pow_zero, one_mul, mul_one, ↓reduceIte, sub_zero]
      exact hcoeff
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hcoeff ⊢
      rw [hcoeff]; ring
  rw [h_sum_q, Finset.sum_range_succ]
  have h_lead_term : (-1 : ℝ) ^ m * p.coeff (2 * m) * y ^ (2 * m) +
      c * (y * ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 1)) =
      -(c * ∑ k ∈ Finset.range m,
        if k = 0 then 0 else (-1 : ℝ) ^ k * p.coeff (2 * k - 1) * y ^ (2 * k)) := by
    have h_p : p.coeff (2 * m) = c * p.coeff (2 * m - 1) := by
      rw [← hn, ← leadingCoeff]; exact (div_mul_cancel₀ _ ha1).symm
    have h_split : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 1) =
        ∑ k ∈ Finset.range (m - 1), (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 1) +
          (-1 : ℝ) ^ (m - 1) * p.coeff (2 * m - 1) * y ^ (2 * m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
        show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
    have h_neg_sum : -(c * ∑ k ∈ Finset.range m,
          if k = 0 then 0 else (-1 : ℝ) ^ k * p.coeff (2 * k - 1) * y ^ (2 * k)) =
        c * ∑ k ∈ Finset.range (m - 1), (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 2) := by
      rw [← mul_neg, ← Finset.sum_neg_distrib]
      congr 1
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ']
      have hne : ∀ k : ℕ, k + 1 ≠ 0 := Nat.succ_ne_zero
      simp only [hne, ↓reduceIte, neg_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega,
        pow_succ]
      ring
    rw [h_split, h_neg_sum, mul_add, Finset.mul_sum]
    have h_sum_y : ∑ k ∈ Finset.range (m - 1),
        y * ((-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 1)) =
        ∑ k ∈ Finset.range (m - 1), (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 2) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show y ^ (2 * k + 2) = y * y ^ (2 * k + 1) by rw [pow_succ']]
      ring
    rw [h_sum_y, h_p]
    have h_y_pow : y * ((-1 : ℝ) ^ (m - 1) * p.coeff (2 * m - 1) * y ^ (2 * m - 1)) =
        (-1 : ℝ) ^ (m - 1) * p.coeff (2 * m - 1) * y ^ (2 * m) := by
      have : y ^ (2 * m) = y * y ^ (2 * m - 1) := by
        rw [← pow_succ', show 2 * m - 1 + 1 = 2 * m by omega]
      rw [this]; ring
    have h_pow_cancel : (-1 : ℝ) ^ m + (-1 : ℝ) ^ (m - 1) = 0 := by
      conv_lhs => arg 1; rw [show m = (m - 1) + 1 by omega, pow_succ]
      ring
    rw [h_y_pow]
    calc (-1 : ℝ) ^ m * (c * p.coeff (2 * m - 1)) * y ^ (2 * m) +
          c * (∑ k ∈ Finset.range (m - 1), (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 2) +
           (-1 : ℝ) ^ (m - 1) * p.coeff (2 * m - 1) * y ^ (2 * m))
        = ((-1 : ℝ) ^ m + (-1 : ℝ) ^ (m - 1)) * (c * p.coeff (2 * m - 1) * y ^ (2 * m)) +
            c * ∑ k ∈ Finset.range (m - 1), (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 2) := by ring
      _ = c * ∑ k ∈ Finset.range (m - 1), (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 2) := by
          rw [h_pow_cancel, zero_mul, zero_add]
  linarith [h_lead_term]

private lemma hermiteV_routhReduce_odd {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (hodd : Odd p.natDegree) (ha1 : p.coeff (p.natDegree - 1) ≠ 0) :
    (∀ y : ℝ, (hermiteU (routhReduce p)).eval y = (hermiteU p).eval y) ∧
    (∀ y : ℝ, (hermiteV (routhReduce p)).eval y =
      (hermiteV p).eval y -
        (p.leadingCoeff / p.coeff (p.natDegree - 1)) * y * (hermiteU p).eval y) := by
  set c := p.leadingCoeff / p.coeff (p.natDegree - 1)
  set q := routhReduce p
  have hq_deg : q.natDegree = p.natDegree - 1 := routhReduce_natDegree hdeg ha1
  obtain ⟨m, hm⟩ := hodd
  have hn : p.natDegree = 2 * m + 1 := by omega
  have hm_pos : 1 ≤ m := by omega
  have hU_eq : ∀ y : ℝ, (hermiteU q).eval y = (hermiteU p).eval y := by
    intro y
    simp only [hermiteU, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
    simp only [Polynomial.coe_evalRingHom, eval_C, eval_X]
    rw [hq_deg, hn, show (2 * m + 1 - 1) / 2 + 1 = m + 1 by omega, show (2 * m + 1) / 2 + 1 = m + 1 by omega]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hcoeff : q.coeff (2 * k) = p.coeff (2 * k) := by
      rw [show q = routhReduce p from rfl, routhReduce_coeff]
      have hmod : (p.natDegree - 2 * k) % 2 ≠ 0 := by omega
      simp [hmod]
    rw [hcoeff]
  refine ⟨hU_eq, fun y => ?_⟩
  simp only [hermiteU, hermiteV, ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_pow]
  simp only [Polynomial.coe_evalRingHom, eval_C, eval_X]
  rw [hq_deg, hn, show (2 * m + 1 - 1 + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
    show (2 * m + 1) / 2 + 1 = m + 1 by omega]
  have h_sum_q : ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * q.coeff (2 * k + 1) * y ^ (2 * k + 1) =
      ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k + 1) * y ^ (2 * k + 1) -
        c * ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hcoeff : q.coeff (2 * k + 1) = p.coeff (2 * k + 1) - c * p.coeff (2 * k) := by
      rw [show q = routhReduce p from rfl, routhReduce_coeff]
      have h1 : 2 * k + 1 ≤ p.natDegree := by omega
      have h2 : (p.natDegree - (2 * k + 1)) % 2 = 0 := by omega
      have h3 : 1 ≤ 2 * k + 1 := by omega
      simp [h1, h2, h3, c]
    rw [hcoeff]; ring
  rw [h_sum_q, Finset.sum_range_succ, Finset.sum_range_succ]
  have h_p : p.coeff (2 * m + 1) = c * p.coeff (2 * m) := by
    rw [← hn, ← leadingCoeff, show 2 * m = p.natDegree - 1 by omega]
    exact (div_mul_cancel₀ _ ha1).symm
  have h_y_sum : c * (y * (∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k) +
      (-1 : ℝ) ^ m * p.coeff (2 * m) * y ^ (2 * m))) =
      c * ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k + 1) +
        (-1 : ℝ) ^ m * p.coeff (2 * m + 1) * y ^ (2 * m + 1) := by
    rw [mul_add, Finset.mul_sum, mul_add, Finset.mul_sum, h_p]
    have h_t1 : ∑ k ∈ Finset.range m, c * (y * ((-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k))) =
        c * ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * p.coeff (2 * k) * y ^ (2 * k + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']; ring
    rw [h_t1, pow_succ']; ring
  linarith [h_y_sum]

private lemma hermiteU_natDegree_eq {p : Polynomial ℝ} (heven : Even p.natDegree)
    (hp_ne : p ≠ 0) :
    (hermiteU p).natDegree = p.natDegree ∧
      (hermiteU p).leadingCoeff = (-1 : ℝ) ^ (p.natDegree / 2) * p.leadingCoeff := by
  obtain ⟨m, hm⟩ := heven
  have hn : p.natDegree = 2 * m := by omega
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · simp [hermiteU, hn, leadingCoeff]
  · have hc : (-1 : ℝ) ^ m * p.coeff (2 * m) ≠ 0 := by
      rw [← hn, ← leadingCoeff]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoeff_ne_zero.mpr hp_ne)
    have hU_eq : hermiteU p = (∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k * p.coeff (2 * k)) * X ^ (2 * k)) +
        C ((-1 : ℝ) ^ m * p.coeff (2 * m)) * X ^ (2 * m) := by
      simp only [hermiteU, hn, show 2 * m / 2 + 1 = m + 1 by omega, Finset.sum_range_succ]
    have h_low_deg : (∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k * p.coeff (2 * k)) * X ^ (2 * k)).natDegree < 2 * m := by
      have hle := natDegree_sum_le_of_forall_le (Finset.range m)
        (fun k => C ((-1 : ℝ) ^ k * p.coeff (2 * k)) * X ^ (2 * k)) (n := 2 * m - 1) (fun k hk => by
          rw [Finset.mem_range] at hk
          exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega))
      omega
    have h_hi_deg : (C ((-1 : ℝ) ^ m * p.coeff (2 * m)) * X ^ (2 * m)).natDegree = 2 * m :=
      natDegree_C_mul_X_pow (2 * m) _ hc
    have h_deg : (hermiteU p).natDegree = 2 * m := by
      rw [hU_eq, natDegree_add_eq_right_of_natDegree_lt (by rw [h_hi_deg]; exact h_low_deg), h_hi_deg]
    have h_lead : (hermiteU p).leadingCoeff = (-1 : ℝ) ^ m * p.coeff (2 * m) := by
      rw [leadingCoeff, h_deg, hU_eq, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), zero_add,
        coeff_C_mul_X_pow]
      simp
    rw [hn, show 2 * m / 2 = m by omega]
    exact ⟨h_deg, by rw [h_lead, leadingCoeff, hn]⟩

private lemma hermiteV_natDegree_eq {p : Polynomial ℝ} (hodd : Odd p.natDegree)
    (hp_ne : p ≠ 0) :
    (hermiteV p).natDegree = p.natDegree ∧
      (hermiteV p).leadingCoeff = (-1 : ℝ) ^ (p.natDegree / 2) * p.leadingCoeff := by
  obtain ⟨m, hm⟩ := hodd
  have hn : p.natDegree = 2 * m + 1 := by omega
  have hc : (-1 : ℝ) ^ m * p.coeff (2 * m + 1) ≠ 0 := by
    rw [← hn, ← leadingCoeff]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (leadingCoeff_ne_zero.mpr hp_ne)
  have hV_eq : hermiteV p = (∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k * p.coeff (2 * k + 1)) * X ^ (2 * k + 1)) +
      C ((-1 : ℝ) ^ m * p.coeff (2 * m + 1)) * X ^ (2 * m + 1) := by
    simp only [hermiteV, hn, show (2 * m + 1 + 1) / 2 = m + 1 by omega, Finset.sum_range_succ]
  have h_low_deg : (∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k * p.coeff (2 * k + 1)) * X ^ (2 * k + 1)).natDegree < 2 * m + 1 := by
    have hle := natDegree_sum_le_of_forall_le (Finset.range m)
      (fun k => C ((-1 : ℝ) ^ k * p.coeff (2 * k + 1)) * X ^ (2 * k + 1)) (n := 2 * m) (fun k hk => by
        rw [Finset.mem_range] at hk
        exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega))
    omega
  have h_hi_deg : (C ((-1 : ℝ) ^ m * p.coeff (2 * m + 1)) * X ^ (2 * m + 1)).natDegree = 2 * m + 1 :=
    natDegree_C_mul_X_pow (2 * m + 1) _ hc
  have h_deg : (hermiteV p).natDegree = 2 * m + 1 := by
    rw [hV_eq, natDegree_add_eq_right_of_natDegree_lt (by rw [h_hi_deg]; exact h_low_deg), h_hi_deg]
  have h_lead : (hermiteV p).leadingCoeff = (-1 : ℝ) ^ m * p.coeff (2 * m + 1) := by
    rw [leadingCoeff, h_deg, hV_eq, coeff_add, coeff_eq_zero_of_natDegree_lt (by omega), zero_add,
      coeff_C_mul_X_pow]
    simp
  rw [hn, show (2 * m + 1) / 2 = m by omega]
  exact ⟨h_deg, by rw [h_lead, leadingCoeff, hn]⟩

private lemma eventually_sign_atTop {f : Polynomial ℝ} (hdeg : 1 ≤ f.natDegree) :
    ∀ᶠ y in Filter.atTop, 0 < f.leadingCoeff * f.eval y := by
  rcases lt_trichotomy f.leadingCoeff 0 with hneg | hzero | hpos
  · have h_neg_lead : 0 < (-f).leadingCoeff := by simpa [leadingCoeff_neg] using neg_pos.mpr hneg
    have h_deg_pos : 0 < (-f).degree := natDegree_pos_iff_degree_pos.mp (by rw [natDegree_neg]; omega)
    have h_ev := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg h_deg_pos h_neg_lead.le).eventually_gt_atTop 0
    filter_upwards [h_ev] with y hy
    simp only [eval_neg] at hy
    exact mul_pos_of_neg_of_neg hneg (by linarith)
  · exact absurd hzero (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (show 0 < f.natDegree by omega)))
  · have h_deg_pos : 0 < f.degree := natDegree_pos_iff_degree_pos.mp hdeg
    have h_ev := (Polynomial.tendsto_atTop_of_leadingCoeff_nonneg h_deg_pos hpos.le).eventually_gt_atTop 0
    filter_upwards [h_ev] with y hy
    exact mul_pos hpos hy

private lemma eventually_sign_atBot {f : Polynomial ℝ} (hdeg : 1 ≤ f.natDegree) :
    ∀ᶠ y in Filter.atBot, 0 < (-1 : ℝ) ^ f.natDegree * f.leadingCoeff * f.eval y := by
  let g := f.comp (-X)
  have hg_deg : 1 ≤ g.natDegree := by simpa [g] using hdeg
  have hg_lead : g.leadingCoeff = (-1 : ℝ) ^ f.natDegree * f.leadingCoeff := by
    simp [g]
  have h_ev := (eventually_sign_atTop hg_deg).comap (fun y : ℝ => -y)
  have h_tend : Filter.Tendsto (fun y : ℝ => -y) Filter.atBot Filter.atTop := Filter.tendsto_neg_atBot_atTop
  filter_upwards [h_tend.eventually (eventually_sign_atTop hg_deg)] with y hy
  simpa [g, hg_lead, eval_comp] using hy

private lemma pairwise_sort_lt (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  ((S.pairwise_sort (· ≤ ·)).and (S.sort_nodup (· ≤ ·))).imp fun h => lt_of_le_of_ne h.1 h.2

private lemma lt_of_pairwise_getElem {L : List ℝ} (hL : L.Pairwise (· < ·))
    {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hlt : L[i] < L[j]) : i < j := by
  by_contra hle
  rcases eq_or_lt_of_le (not_lt.mp hle) with rfl | h
  · exact lt_irrefl _ hlt
  · exact absurd hlt (lt_asymm ((List.pairwise_iff_getElem.mp hL) j i hj hi h))

private lemma routh_iv_roots_of_interlace {u v : Polynomial ℝ} {S : Finset ℝ}
    (hScard : S.card = u.natDegree) (hScard_ge : 2 ≤ S.card) (hS : ∀ r ∈ S, u.eval r = 0)
    (hu_ne : u ≠ 0) (hv_deg : v.natDegree ≤ S.card - 1)
    (h_alt : ∀ r₁ r₂ : ℝ, r₁ ∈ S → r₂ ∈ S → r₁ < r₂ →
      (∀ x ∈ Set.Ioo r₁ r₂, x ∉ S) → v.eval r₁ * v.eval r₂ < 0) :
    ∃ T : Finset ℝ, T.card = S.card - 1 ∧
      (∀ s ∈ T, v.eval s = 0) ∧
      (∀ s₁ s₂ : ℝ, s₁ < s₂ → v.eval s₁ = 0 → v.eval s₂ = 0 →
        ∃ r ∈ Set.Ioo s₁ s₂, u.eval r = 0) ∧
      (∀ r₁ r₂ : ℝ, r₁ < r₂ → u.eval r₁ = 0 → u.eval r₂ = 0 →
        ∃ s ∈ Set.Ioo r₁ r₂, v.eval s = 0) ∧
      (∀ y : ℝ, u.eval y = 0 → v.eval y ≠ 0) := by
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := S.length_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := pairwise_sort_lt S
  have hL_mem : ∀ r : ℝ, r ∈ L ↔ r ∈ S := fun r => S.mem_sort (· ≤ ·)
  have hu_iff : ∀ y : ℝ, u.eval y = 0 ↔ y ∈ S :=
    (eval_eq_prod_of_card_roots hu_ne hScard (le_refl _) hS).2
  have h_no_between : ∀ j (hj : j + 1 < L.length), ∀ y ∈ Set.Ioo L[j] L[j + 1], y ∉ S := by
    intro j hj y hy hyS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem y).mpr hyS)
    have h1 : j < i := lt_of_pairwise_getElem hL_sorted (by omega) hi hy.1
    have h2 : i < j + 1 := lt_of_pairwise_getElem hL_sorted hi hj hy.2
    omega
  have h_opp_step : ∀ j (hj : j + 1 < L.length), v.eval L[j] * v.eval L[j + 1] < 0 := by
    intro j hj
    have h_lt : L[j] < L[j + 1] :=
      (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) (by omega) hj (by omega)
    exact h_alt L[j] L[j + 1] ((hL_mem _).mp (List.getElem_mem _))
      ((hL_mem _).mp (List.getElem_mem _)) h_lt (h_no_between j hj)
  have h_root_between : ∀ j (hj : j + 1 < L.length),
      ∃ s ∈ Set.Ioo L[j] L[j + 1], v.eval s = 0 := by
    intro j hj
    have h_lt : L[j] < L[j + 1] :=
      (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) (by omega) hj (by omega)
    have h_opp := h_opp_step j hj
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_opp.ne) with h1 | h1
    · have h2 : 0 < v.eval L[j + 1] := by nlinarith
      exact intermediate_value_Ioo h_lt.le v.continuous.continuousOn ⟨h1, h2⟩
    · have h2 : v.eval L[j + 1] < 0 := by nlinarith
      exact intermediate_value_Ioo' h_lt.le v.continuous.continuousOn ⟨h2, h1⟩
  let s_fun : Fin (L.length - 1) → ℝ := fun j => (h_root_between j.val (by omega)).choose
  have hs_mem : ∀ j : Fin (L.length - 1), s_fun j ∈ Set.Ioo L[j.val] L[j.val + 1] :=
    fun j => (h_root_between j.val (by omega)).choose_spec.1
  have hs_root : ∀ j : Fin (L.length - 1), v.eval (s_fun j) = 0 :=
    fun j => (h_root_between j.val (by omega)).choose_spec.2
  have hs_strictMono : StrictMono s_fun := by
    intro j₁ j₂ hj
    have hle : L[j₁.val + 1] ≤ L[j₂.val] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with h | h
      · exact le_of_eq (by congr 1)
      · exact ((List.pairwise_iff_getElem.mp hL_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h).le
    exact lt_of_lt_of_le (hs_mem j₁).2 (le_trans hle (hs_mem j₂).1.le)
  let T : Finset ℝ := Finset.univ.image s_fun
  have hTcard : T.card = S.card - 1 := by
    rw [Finset.card_image_of_injective _ hs_strictMono.injective, Finset.card_univ, Fintype.card_fin, hL_len]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have h0 := h_opp_step 0 (by omega)
    simp [hv0] at h0
  have hT_sub : ∀ s ∈ T, v.eval s = 0 := by
    intro s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hs
    exact hs_root j
  have hv_iff : ∀ y : ℝ, v.eval y = 0 ↔ y ∈ T :=
    (eval_eq_prod_of_card_roots hv_ne hTcard (by omega) hT_sub).2
  refine ⟨T, hTcard, hT_sub, ?_, ?_, ?_⟩
  · intro s₁ s₂ hs_lt hs₁ hs₂
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp ((hv_iff s₁).mp hs₁)
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp ((hv_iff s₂).mp hs₂)
    have hj_lt : j₁ < j₂ := by
      by_contra hle
      exact absurd (hs_strictMono.monotone (not_lt.mp hle)) (not_le.mpr hs_lt)
    have hle : L[j₁.val + 1] ≤ L[j₂.val] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj_lt) with h | h
      · exact le_of_eq (by congr 1)
      · exact ((List.pairwise_iff_getElem.mp hL_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h).le
    refine ⟨L[j₁.val + 1], ⟨(hs_mem j₁).2, lt_of_le_of_lt hle (hs_mem j₂).1⟩, ?_⟩
    exact (hu_iff _).mpr ((hL_mem _).mp (List.getElem_mem _))
  · intro r₁ r₂ hr_lt hr₁ hr₂
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem r₁).mpr ((hu_iff r₁).mp hr₁))
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem r₂).mpr ((hu_iff r₂).mp hr₂))
    have hi_lt : i₁ < i₂ := lt_of_pairwise_getElem hL_sorted hi₁ hi₂ hr_lt
    have hle : L[i₁ + 1] ≤ L[i₂] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_lt) with h | h
      · exact le_of_eq (by congr 1)
      · exact ((List.pairwise_iff_getElem.mp hL_sorted) (i₁ + 1) i₂ (by omega) hi₂ h).le
    let j₁ : Fin (L.length - 1) := ⟨i₁, by omega⟩
    exact ⟨s_fun j₁, ⟨(hs_mem j₁).1, lt_of_lt_of_le (hs_mem j₁).2 hle⟩, hs_root j₁⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem y).mpr ((hu_iff y).mp hy))
    rcases lt_or_ge (i + 1) L.length with hlt | hge
    · exact left_ne_zero_of_mul (h_opp_step i hlt).ne
    · have hi_eq : i = L.length - 1 := by omega
      have h0 := h_opp_step (i - 1) (by omega)
      have h_eq : L[i - 1 + 1]'(by omega) = L[i] := by congr 1; omega
      rw [h_eq] at h0
      exact right_ne_zero_of_mul h0.ne

private lemma routh_iv_roots_extend {u v : Polynomial ℝ} {S : Finset ℝ}
    (hScard : S.card = u.natDegree) (hScard_ge : 1 ≤ S.card) (hS : ∀ r ∈ S, u.eval r = 0)
    (hu_ne : u ≠ 0) (hv_deg : v.natDegree ≤ S.card + 1)
    (h_alt : ∀ r₁ r₂ : ℝ, r₁ ∈ S → r₂ ∈ S → r₁ < r₂ →
      (∀ x ∈ Set.Ioo r₁ r₂, x ∉ S) → v.eval r₁ * v.eval r₂ < 0)
    (h_lo : ∃ y_lo : ℝ, (∀ r ∈ S, y_lo < r) ∧ v.eval y_lo * v.eval ((S.sort (· ≤ ·))[0]'(by
      rw [S.length_sort]; exact hScard_ge)) < 0)
    (h_hi : ∃ y_hi : ℝ, (∀ r ∈ S, r < y_hi) ∧
      v.eval ((S.sort (· ≤ ·))[S.card - 1]'(by rw [S.length_sort]; omega)) * v.eval y_hi < 0) :
    ∃ T : Finset ℝ, T.card = S.card + 1 ∧
      (∀ s ∈ T, v.eval s = 0) ∧
      (∀ s₁ s₂ : ℝ, s₁ < s₂ → v.eval s₁ = 0 → v.eval s₂ = 0 →
        ∃ r ∈ Set.Ioo s₁ s₂, u.eval r = 0) ∧
      (∀ r₁ r₂ : ℝ, r₁ < r₂ → u.eval r₁ = 0 → u.eval r₂ = 0 →
        ∃ s ∈ Set.Ioo r₁ r₂, v.eval s = 0) ∧
      (∀ y : ℝ, u.eval y = 0 → v.eval y ≠ 0) := by
  let L := S.sort (· ≤ ·)
  have hL_len : L.length = S.card := S.length_sort (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := pairwise_sort_lt S
  have hL_mem : ∀ r : ℝ, r ∈ L ↔ r ∈ S := fun r => S.mem_sort (· ≤ ·)
  have hu_iff : ∀ y : ℝ, u.eval y = 0 ↔ y ∈ S :=
    (eval_eq_prod_of_card_roots hu_ne hScard (le_refl _) hS).2
  have h_no_between : ∀ j (hj : j + 1 < L.length), ∀ y ∈ Set.Ioo L[j] L[j + 1], y ∉ S := by
    intro j hj y hy hyS
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem y).mpr hyS)
    have h1 : j < i := lt_of_pairwise_getElem hL_sorted (by omega) hi hy.1
    have h2 : i < j + 1 := lt_of_pairwise_getElem hL_sorted hi hj hy.2
    omega
  have h_opp_step : ∀ j (hj : j + 1 < L.length), v.eval L[j] * v.eval L[j + 1] < 0 := by
    intro j hj
    have h_lt : L[j] < L[j + 1] :=
      (List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) (by omega) hj (by omega)
    exact h_alt L[j] L[j + 1] ((hL_mem _).mp (List.getElem_mem _))
      ((hL_mem _).mp (List.getElem_mem _)) h_lt (h_no_between j hj)
  have h_ivt : ∀ a b : ℝ, a < b → v.eval a * v.eval b < 0 → ∃ s ∈ Set.Ioo a b, v.eval s = 0 := by
    intro a b hab h_opp
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul h_opp.ne) with h1 | h1
    · exact intermediate_value_Ioo hab.le v.continuous.continuousOn ⟨h1, by nlinarith⟩
    · exact intermediate_value_Ioo' hab.le v.continuous.continuousOn ⟨by nlinarith, h1⟩
  obtain ⟨y_lo, hy_lo_lt, h_opp_lo⟩ := h_lo
  obtain ⟨y_hi, hy_hi_gt, h_opp_hi⟩ := h_hi
  have h_lo_lt : y_lo < L[0]'(by omega) := hy_lo_lt _ ((hL_mem _).mp (List.getElem_mem _))
  have h_hi_gt : L[L.length - 1]'(by omega) < y_hi := hy_hi_gt _ ((hL_mem _).mp (List.getElem_mem _))
  have h_opp_hi' : v.eval (L[L.length - 1]'(by omega)) * v.eval y_hi < 0 := by
    simpa [hL_len] using h_opp_hi
  have h_ex_lo := h_ivt y_lo (L[0]'(by omega)) h_lo_lt h_opp_lo
  have h_ex_hi := h_ivt (L[L.length - 1]'(by omega)) y_hi h_hi_gt h_opp_hi'
  have h_ex_mid : ∀ j (hj : j + 1 < L.length), ∃ s ∈ Set.Ioo L[j] L[j + 1], v.eval s = 0 :=
    fun j hj => h_ivt L[j] L[j + 1]
      ((List.pairwise_iff_getElem.mp hL_sorted) j (j + 1) (by omega) hj (by omega))
      (h_opp_step j hj)
  let s_lo := h_ex_lo.choose
  let s_hi := h_ex_hi.choose
  let s_mid : Fin (L.length - 1) → ℝ := fun j => (h_ex_mid j.val (by omega)).choose
  let s_all : Fin (L.length + 1) → ℝ := fun k =>
    if hk0 : k.val = 0 then s_lo
    else if hk_last : k.val = L.length then s_hi
    else s_mid ⟨k.val - 1, by omega⟩
  have hs_lo_mem : s_lo ∈ Set.Ioo y_lo (L[0]'(by omega)) := h_ex_lo.choose_spec.1
  have hs_hi_mem : s_hi ∈ Set.Ioo (L[L.length - 1]'(by omega)) y_hi := h_ex_hi.choose_spec.1
  have hs_mid_mem : ∀ j : Fin (L.length - 1), s_mid j ∈ Set.Ioo L[j.val] L[j.val + 1] :=
    fun j => (h_ex_mid j.val (by omega)).choose_spec.1
  have hs_all_root : ∀ k : Fin (L.length + 1), v.eval (s_all k) = 0 := by
    intro k
    dsimp only [s_all]
    split_ifs
    · exact h_ex_lo.choose_spec.2
    · exact h_ex_hi.choose_spec.2
    · exact (h_ex_mid (k.val - 1) (by omega)).choose_spec.2
  have hs_all_strictMono : StrictMono s_all := by
    intro k₁ k₂ hk
    have h_pair : ∀ k : Fin (L.length + 1),
        (k.val = 0 → s_all k < L[0]'(by omega)) ∧
        (∀ (h1 : 1 ≤ k.val) (h2 : k.val < L.length), L[k.val - 1] < s_all k ∧ s_all k < L[k.val]) ∧
        (k.val = L.length → L[L.length - 1] < s_all k) := by
      intro k
      refine ⟨fun h0 => ?_, fun h1 h2 => ?_, fun hlast => ?_⟩
      · simp only [s_all, h0, ↓reduceDIte]; exact hs_lo_mem.2
      · have hne0 : k.val ≠ 0 := by omega
        have hne_last : k.val ≠ L.length := by omega
        simp only [s_all, hne0, ↓reduceDIte, hne_last]
        simpa [show (k.val - 1) + 1 = k.val by omega] using hs_mid_mem ⟨k.val - 1, by omega⟩
      · have hL0 : L.length ≠ 0 := by omega
        simp only [s_all, hlast, hL0, ↓reduceDIte]
        exact hs_hi_mem.1
    rcases Nat.eq_zero_or_pos k₁.val with hk₁0 | hk₁_pos
    · have h1 := (h_pair k₁).1 hk₁0
      rcases lt_or_eq_of_le (show k₂.val ≤ L.length by omega) with hk₂_mid | hk₂_last
      · have h2 := (h_pair k₂).2.1 (by omega) hk₂_mid
        have hL0 : L[0] ≤ L[k₂.val - 1] := by
          rcases Nat.eq_zero_or_pos (k₂.val - 1) with h0 | hp
          · exact le_of_eq (by congr 1; omega)
          · exact ((List.pairwise_iff_getElem.mp hL_sorted) 0 (k₂.val - 1) (by omega) (by omega) hp).le
        exact lt_of_lt_of_le h1 (le_trans hL0 h2.1.le)
      · have h2 := (h_pair k₂).2.2 hk₂_last
        have hL0 : L[0] ≤ L[L.length - 1] := by
          rcases Nat.eq_zero_or_pos (L.length - 1) with h0 | hp
          · exact le_of_eq (by congr 1; omega)
          · exact ((List.pairwise_iff_getElem.mp hL_sorted) 0 (L.length - 1) (by omega) (by omega) hp).le
        exact lt_of_lt_of_le h1 (le_trans hL0 h2.le)
    · have h1 := (h_pair k₁).2.1 hk₁_pos (by omega)
      rcases lt_or_eq_of_le (show k₂.val ≤ L.length by omega) with hk₂_mid | hk₂_last
      · have h2 := (h_pair k₂).2.1 (by omega) hk₂_mid
        have hL_le : L[k₁.val] ≤ L[k₂.val - 1] := by
          rcases eq_or_lt_of_le (show k₁.val ≤ k₂.val - 1 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact ((List.pairwise_iff_getElem.mp hL_sorted) k₁.val (k₂.val - 1) (by omega) (by omega) h).le
        exact lt_of_lt_of_le h1.2 (le_trans hL_le h2.1.le)
      · have h2 := (h_pair k₂).2.2 hk₂_last
        have hL_le : L[k₁.val] ≤ L[L.length - 1] := by
          rcases eq_or_lt_of_le (show k₁.val ≤ L.length - 1 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact ((List.pairwise_iff_getElem.mp hL_sorted) k₁.val (L.length - 1) (by omega) (by omega) h).le
        exact lt_of_lt_of_le h1.2 (le_trans hL_le h2.le)
  let T : Finset ℝ := Finset.univ.image s_all
  have hTcard : T.card = S.card + 1 := by
    rw [Finset.card_image_of_injective _ hs_all_strictMono.injective, Finset.card_univ, Fintype.card_fin, hL_len]
  have hv_ne : v ≠ 0 := by
    intro hv0
    simp [hv0] at h_opp_lo
  have hT_sub : ∀ s ∈ T, v.eval s = 0 := by
    intro s hs
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hs
    exact hs_all_root k
  have hv_iff : ∀ y : ℝ, v.eval y = 0 ↔ y ∈ T :=
    (eval_eq_prod_of_card_roots hv_ne hTcard (by omega) hT_sub).2
  refine ⟨T, hTcard, hT_sub, ?_, ?_, ?_⟩
  · intro s₁ s₂ hs_lt hs₁ hs₂
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp ((hv_iff s₁).mp hs₁)
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp ((hv_iff s₂).mp hs₂)
    have hk_lt : k₁ < k₂ := by
      by_contra hle
      exact absurd (hs_all_strictMono.monotone (not_lt.mp hle)) (not_le.mpr hs_lt)
    have hk₁_lt : k₁.val < L.length := by omega
    have h1_lt : s_all k₁ < L[k₁.val] := by
      rcases Nat.eq_zero_or_pos k₁.val with h0 | hp
      · simp only [s_all, h0, ↓reduceDIte]
        exact lt_of_lt_of_eq hs_lo_mem.2 (by congr 1)
      · have hne_last : k₁.val ≠ L.length := by omega
        simp only [s_all, show k₁.val ≠ 0 by omega, ↓reduceDIte, hne_last]
        exact lt_of_lt_of_eq (hs_mid_mem ⟨k₁.val - 1, by omega⟩).2 (by congr 1; dsimp; omega)
    have h2_gt : L[k₁.val] < s_all k₂ := by
      rcases lt_or_eq_of_le (show k₂.val ≤ L.length by omega) with hk₂_mid | hk₂_last
      · have hne0 : k₂.val ≠ 0 := by omega
        have hne_last : k₂.val ≠ L.length := by omega
        simp only [s_all, hne0, ↓reduceDIte, hne_last]
        have hL_le : L[k₁.val] ≤ L[k₂.val - 1] := by
          rcases eq_or_lt_of_le (show k₁.val ≤ k₂.val - 1 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact ((List.pairwise_iff_getElem.mp hL_sorted) k₁.val (k₂.val - 1) (by omega) (by omega) h).le
        exact lt_of_le_of_lt hL_le (hs_mid_mem ⟨k₂.val - 1, by omega⟩).1
      · have hL0 : L.length ≠ 0 := by omega
        simp only [s_all, hk₂_last, hL0, ↓reduceDIte]
        have hL_le : L[k₁.val] ≤ L[L.length - 1] := by
          rcases eq_or_lt_of_le (show k₁.val ≤ L.length - 1 by omega) with h | h
          · exact le_of_eq (by congr 1)
          · exact ((List.pairwise_iff_getElem.mp hL_sorted) k₁.val (L.length - 1) (by omega) (by omega) h).le
        exact lt_of_le_of_lt hL_le hs_hi_mem.1
    exact ⟨L[k₁.val], ⟨h1_lt, h2_gt⟩, (hu_iff _).mpr ((hL_mem _).mp (List.getElem_mem _))⟩
  · intro r₁ r₂ hr_lt hr₁ hr₂
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem r₁).mpr ((hu_iff r₁).mp hr₁))
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem r₂).mpr ((hu_iff r₂).mp hr₂))
    have hi_lt : i₁ < i₂ := lt_of_pairwise_getElem hL_sorted hi₁ hi₂ hr_lt
    have hle : L[i₁ + 1] ≤ L[i₂] := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hi_lt) with h | h
      · exact le_of_eq (by congr 1)
      · exact ((List.pairwise_iff_getElem.mp hL_sorted) (i₁ + 1) i₂ (by omega) hi₂ h).le
    let j₁ : Fin (L.length - 1) := ⟨i₁, by omega⟩
    exact ⟨s_mid j₁, ⟨(hs_mid_mem j₁).1, lt_of_lt_of_le (hs_mid_mem j₁).2 hle⟩,
      (h_ex_mid j₁.val (by omega)).choose_spec.2⟩
  · intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hL_mem y).mpr ((hu_iff y).mp hy))
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact right_ne_zero_of_mul h_opp_lo.ne
    · have h0 := h_opp_step (i - 1) (by omega)
      have h_eq : L[i - 1 + 1]'(by omega) = L[i] := by congr 1; omega
      rw [h_eq] at h0
      exact right_ne_zero_of_mul h0.ne

private lemma poly_eq_of_eval_eq {f g : Polynomial ℝ} (h : ∀ y : ℝ, f.eval y = g.eval y) :
    f = g := by
  rw [← sub_eq_zero]
  by_contra hne
  have h_roots := card_roots' (f - g)
  have h_sub_fin : (Finset.image Nat.cast (Finset.range ((f - g).natDegree + 1)) : Finset ℝ) ⊆
      (f - g).roots.toFinset := by
    intro y _
    exact Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (by simp [IsRoot, h y]))
  have h_card1 := Finset.card_le_card h_sub_fin
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h_card1
  have h_card2 : (f - g).roots.toFinset.card ≤ (f - g).roots.card := Multiset.toFinset_card_le _
  omega

private lemma coeff_of_hermiteU_natDegree {q : Polynomial ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq_deg : q.natDegree = 2 * m + 1) (hUq_deg : (hermiteU q).natDegree = 2 * m) :
    (hermiteU q).leadingCoeff = (-1 : ℝ) ^ m * q.coeff (2 * m) := by
  have hU_eq : hermiteU q = (∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k * q.coeff (2 * k)) * X ^ (2 * k)) +
      C ((-1 : ℝ) ^ m * q.coeff (2 * m)) * X ^ (2 * m) := by
    simp only [hermiteU, hq_deg, show (2 * m + 1) / 2 + 1 = m + 1 by omega, Finset.sum_range_succ]
  rw [leadingCoeff, hUq_deg, hU_eq, coeff_add]
  have h_low : (∑ k ∈ Finset.range m, C ((-1 : ℝ) ^ k * q.coeff (2 * k)) * X ^ (2 * k)).natDegree < 2 * m := by
    have hle := natDegree_sum_le_of_forall_le (Finset.range m)
      (fun k => C ((-1 : ℝ) ^ k * q.coeff (2 * k)) * X ^ (2 * k)) (n := 2 * m - 1) (fun k hk => by
        rw [Finset.mem_range] at hk
        exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega))
    omega
  rw [coeff_eq_zero_of_natDegree_lt h_low, zero_add, coeff_C_mul_X_pow]
  simp

private lemma coeff_of_hermiteV_natDegree {q : Polynomial ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hq_deg : q.natDegree = 2 * m) (hVq_deg : (hermiteV q).natDegree = 2 * m - 1) :
    (hermiteV q).leadingCoeff = (-1 : ℝ) ^ (m - 1) * q.coeff (2 * m - 1) := by
  have hV_eq : hermiteV q = (∑ k ∈ Finset.range (m - 1), C ((-1 : ℝ) ^ k * q.coeff (2 * k + 1)) * X ^ (2 * k + 1)) +
      C ((-1 : ℝ) ^ (m - 1) * q.coeff (2 * m - 1)) * X ^ (2 * m - 1) := by
    simp only [hermiteV, hq_deg, show (2 * m + 1) / 2 = (m - 1) + 1 by omega, Finset.sum_range_succ,
      show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
  rw [leadingCoeff, hVq_deg, hV_eq, coeff_add]
  have h_low : (∑ k ∈ Finset.range (m - 1), C ((-1 : ℝ) ^ k * q.coeff (2 * k + 1)) * X ^ (2 * k + 1)).natDegree < 2 * m - 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm2
    · simp
    · have hle := natDegree_sum_le_of_forall_le (Finset.range (m - 1))
        (fun k => C ((-1 : ℝ) ^ k * q.coeff (2 * k + 1)) * X ^ (2 * k + 1)) (n := 2 * m - 2) (fun k hk => by
          rw [Finset.mem_range] at hk
          exact le_trans (natDegree_C_mul_X_pow_le _ _) (by omega))
      omega
  rw [coeff_eq_zero_of_natDegree_lt h_low, zero_add, coeff_C_mul_X_pow]
  simp

private lemma opp_sign_of_interlace {u v : Polynomial ℝ} {S T : Finset ℝ}
    (hu_ne : u ≠ 0) (hScard : S.card = u.natDegree) (hS : ∀ r ∈ S, u.eval r = 0)
    (h_no_common : ∀ y : ℝ, u.eval y = 0 → v.eval y ≠ 0)
    (h_uv : ∀ r₁ r₂ : ℝ, r₁ < r₂ → u.eval r₁ = 0 → u.eval r₂ = 0 →
      ∃ s ∈ Set.Ioo r₁ r₂, v.eval s = 0)
    (h_vu : ∀ s₁ s₂ : ℝ, s₁ < s₂ → v.eval s₁ = 0 → v.eval s₂ = 0 →
      ∃ r ∈ Set.Ioo s₁ s₂, u.eval r = 0)
    (hT : ∀ s ∈ T, v.eval s = 0)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ T) (ht₂ : t₂ ∈ T) (hlt : t₁ < t₂)
    (h_no : ∀ x ∈ Set.Ioo t₁ t₂, x ∉ T)
    (hv_iff : ∀ y : ℝ, v.eval y = 0 ↔ y ∈ T) :
    u.eval t₁ * u.eval t₂ < 0 := by
  have hU_prod := (eval_eq_prod_of_card_roots hu_ne hScard le_rfl hS).1
  have hU_iff := (eval_eq_prod_of_card_roots hu_ne hScard le_rfl hS).2
  obtain ⟨r₀, hr₀_mem, hr₀_eval⟩ := h_vu t₁ t₂ hlt (hT t₁ ht₁) (hT t₂ ht₂)
  have hr₀_S : r₀ ∈ S := (hU_iff r₀).mp hr₀_eval
  have h_uniq : ∀ r ∈ S, r ≠ r₀ → r < t₁ ∨ t₂ < r := by
    intro r hr hne
    by_contra h_in
    rw [not_or] at h_in
    have h_not_t1 : r ≠ t₁ := fun heq => h_no_common r (hS r hr) (heq ▸ hT t₁ ht₁)
    have h_not_t2 : r ≠ t₂ := fun heq => h_no_common r (hS r hr) (heq ▸ hT t₂ ht₂)
    have hr_Ioo : r ∈ Set.Ioo t₁ t₂ :=
      ⟨lt_of_le_of_ne (not_lt.mp h_in.1) h_not_t1.symm, lt_of_le_of_ne (not_lt.mp h_in.2) h_not_t2⟩
    rcases lt_or_gt_of_ne hne with h | h
    · obtain ⟨s, hs_mem, hs_eval⟩ := h_uv r r₀ h (hS r hr) hr₀_eval
      exact h_no s ⟨lt_trans hr_Ioo.1 hs_mem.1, lt_trans hs_mem.2 hr₀_mem.2⟩ ((hv_iff s).mp hs_eval)
    · obtain ⟨s, hs_mem, hs_eval⟩ := h_uv r₀ r h hr₀_eval (hS r hr)
      exact h_no s ⟨lt_trans hr₀_mem.1 hs_mem.1, lt_trans hs_mem.2 hr_Ioo.2⟩ ((hv_iff s).mp hs_eval)
  rw [hU_prod t₁, hU_prod t₂]
  have h_mul : u.leadingCoeff * (∏ r ∈ S, (t₁ - r)) * (u.leadingCoeff * ∏ r ∈ S, (t₂ - r)) =
      (u.leadingCoeff * u.leadingCoeff) * ∏ r ∈ S, (t₁ - r) * (t₂ - r) := by
    calc u.leadingCoeff * (∏ r ∈ S, (t₁ - r)) * (u.leadingCoeff * ∏ r ∈ S, (t₂ - r))
        = (u.leadingCoeff * u.leadingCoeff) * ((∏ r ∈ S, (t₁ - r)) * ∏ r ∈ S, (t₂ - r)) := by ring
      _ = (u.leadingCoeff * u.leadingCoeff) * ∏ r ∈ S, (t₁ - r) * (t₂ - r) := by
          rw [← Finset.prod_mul_distrib]
  rw [h_mul]
  refine mul_neg_of_pos_of_neg (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hu_ne)) ?_
  rw [← Finset.mul_prod_erase S _ hr₀_S]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hr₀_mem.1) (sub_pos.mpr hr₀_mem.2)) ?_
  refine Finset.prod_pos fun r hr => ?_
  rcases h_uniq r (Finset.mem_of_mem_erase hr) (Finset.ne_of_mem_erase hr) with h_lo | h_hi
  · exact mul_pos (sub_pos.mpr h_lo) (sub_pos.mpr (lt_trans h_lo hlt))
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_trans hlt h_hi)) (sub_neg.mpr h_hi)

private lemma prod_outside_roots_sign {f : Polynomial ℝ} {S : Finset ℝ} {y : ℝ}
    (hf_ne : f ≠ 0) (hf_prod : ∀ x : ℝ, f.eval x = f.leadingCoeff * ∏ r ∈ S, (x - r))
    (hy : ∀ r ∈ S, r < y) :
    0 < f.leadingCoeff * f.eval y := by
  rw [hf_prod y, ← mul_assoc]
  exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne))
    (Finset.prod_pos fun r hr => sub_pos.mpr (hy r hr))

private lemma prod_below_roots_sign {f : Polynomial ℝ} {S : Finset ℝ} {y : ℝ}
    (hf_ne : f ≠ 0) (hf_prod : ∀ x : ℝ, f.eval x = f.leadingCoeff * ∏ r ∈ S, (x - r))
    (hy : ∀ r ∈ S, y < r) :
    0 < (-1 : ℝ) ^ S.card * f.leadingCoeff * f.eval y := by
  rw [hf_prod y]
  have hprod : ∏ r ∈ S, (y - r) = (-1 : ℝ) ^ S.card * ∏ r ∈ S, (r - y) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by ring
  rw [hprod]
  have h_eq : (-1 : ℝ) ^ S.card * f.leadingCoeff * (f.leadingCoeff * ((-1 : ℝ) ^ S.card * ∏ r ∈ S, (r - y))) =
      ((-1 : ℝ) * (-1 : ℝ)) ^ S.card * (f.leadingCoeff * f.leadingCoeff) * ∏ r ∈ S, (r - y) := by
    calc (-1 : ℝ) ^ S.card * f.leadingCoeff * (f.leadingCoeff * ((-1 : ℝ) ^ S.card * ∏ r ∈ S, (r - y)))
        = ((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ S.card) * (f.leadingCoeff * f.leadingCoeff) * ∏ r ∈ S, (r - y) := by ring
      _ = ((-1 : ℝ) * (-1 : ℝ)) ^ S.card * (f.leadingCoeff * f.leadingCoeff) * ∏ r ∈ S, (r - y) := by rw [← mul_pow]
  rw [h_eq]
  have h_one : ((-1 : ℝ) * (-1 : ℝ)) ^ S.card = 1 := by norm_num
  rw [h_one, one_mul]
  exact mul_pos (mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hf_ne))
    (Finset.prod_pos fun r hr => sub_pos.mpr (hy r hr))

private lemma exists_root_gt_last_of_interlace {u v : Polynomial ℝ} {S T : Finset ℝ}
    (hScard : S.card = T.card + 1) (hT_pos : 1 ≤ T.card)
    (hS : ∀ r ∈ S, u.eval r = 0) (_hT : ∀ s ∈ T, v.eval s = 0)
    (h_uv : ∀ r₁ r₂ : ℝ, r₁ < r₂ → u.eval r₁ = 0 → u.eval r₂ = 0 →
      ∃ s ∈ Set.Ioo r₁ r₂, v.eval s = 0)
    (hv_iff : ∀ y : ℝ, v.eval y = 0 ↔ y ∈ T) :
    ∃ r ∈ S, (∀ r' ∈ S, r' ≤ r) ∧ (∀ s ∈ T, s < r) := by
  let L_S := S.sort (· ≤ ·)
  have hLS_len : L_S.length = S.card := S.length_sort (· ≤ ·)
  have hLS_sorted : L_S.Pairwise (· < ·) := pairwise_sort_lt S
  have hLS_mem : ∀ r : ℝ, r ∈ L_S ↔ r ∈ S := fun r => S.mem_sort (· ≤ ·)
  let r_last := L_S[L_S.length - 1]'(by omega)
  have hr_last_S : r_last ∈ S := (hLS_mem _).mp (List.getElem_mem _)
  refine ⟨r_last, hr_last_S, fun r' hr' => ?_, fun s hs => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hLS_mem r').mpr hr')
    rcases eq_or_lt_of_le (show i ≤ L_S.length - 1 by omega) with h | h
    · exact le_of_eq (by congr 1)
    · exact ((List.pairwise_iff_getElem.mp hLS_sorted) i (L_S.length - 1) hi (by omega) h).le
  · by_contra hle
    push Not at hle
    have h_mid_T : ∀ j (hj : j + 1 < L_S.length), ∃ t ∈ T, L_S[j] < t ∧ t < L_S[j + 1] := by
      intro j hj
      have h_lt : L_S[j] < L_S[j + 1] :=
        (List.pairwise_iff_getElem.mp hLS_sorted) j (j + 1) (by omega) hj (by omega)
      obtain ⟨t, ht, hvt⟩ := h_uv L_S[j] L_S[j + 1] h_lt
        (hS _ ((hLS_mem _).mp (List.getElem_mem _)))
        (hS _ ((hLS_mem _).mp (List.getElem_mem _)))
      exact ⟨t, (hv_iff t).mp hvt, ht.1, ht.2⟩
    let f_T : Fin (L_S.length - 1) → ℝ := fun j => (h_mid_T j.val (by omega)).choose
    have hf_mem : ∀ j : Fin (L_S.length - 1), f_T j ∈ T :=
      fun j => (h_mid_T j.val (by omega)).choose_spec.1
    have hf_oo : ∀ j : Fin (L_S.length - 1), L_S[j.val] < f_T j ∧ f_T j < L_S[j.val + 1] :=
      fun j => (h_mid_T j.val (by omega)).choose_spec.2
    have hf_inj : Function.Injective f_T := by
      intro j₁ j₂ heq
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hle' : L_S[j₁.val + 1] ≤ L_S[j₂.val] := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
          · exact le_of_eq (by congr 1)
          · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h').le
        linarith [(hf_oo j₁).2, (hf_oo j₂).1]
      · have hle' : L_S[j₂.val + 1] ≤ L_S[j₁.val] := by
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
          · exact le_of_eq (by congr 1)
          · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j₂.val + 1) j₁.val (by omega) (by omega) h').le
        linarith [(hf_oo j₂).2, (hf_oo j₁).1]
    have h_sub : Finset.univ.image f_T ⊆ T := by
      intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact hf_mem j
    have h_card_eq : (Finset.univ.image f_T).card = T.card := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin, hLS_len, hScard]
      omega
    have h_eq_T : Finset.univ.image f_T = T := Finset.eq_of_subset_of_card_le h_sub (by omega)
    obtain ⟨j, _, hj_eq⟩ := Finset.mem_image.mp (h_eq_T.symm ▸ hs)
    have hj_lt : f_T j < r_last := by
      have hle' : L_S[j.val + 1] ≤ r_last := by
        rcases eq_or_lt_of_le (show j.val + 1 ≤ L_S.length - 1 by omega) with h | h
        · exact le_of_eq (by congr 1)
        · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j.val + 1) (L_S.length - 1) (by omega) (by omega) h).le
      exact lt_of_lt_of_le (hf_oo j).2 hle'
    rw [hj_eq] at hj_lt
    exact absurd (lt_of_lt_of_le hj_lt hle) (lt_irrefl _)

private lemma routhReduce_hurwitz_fwd {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (hp_lead : 0 < p.leadingCoeff) :
    IsHurwitz p → 0 < p.coeff (p.natDegree - 1) ∧ IsHurwitz (routhReduce p) := by
    set n := p.natDegree
    set q := routhReduce p
    have hp_ne : p ≠ 0 := leadingCoeff_ne_zero.mp hp_lead.ne'
    intro hp
    have ha1 : 0 < p.coeff (n - 1) := stodola_pos hp hp_lead (n - 1) (Nat.sub_le _ _)
    refine ⟨ha1, ?_⟩
    have hq_deg : q.natDegree = n - 1 := routhReduce_natDegree hdeg ha1.ne'
    have hq_lead : q.leadingCoeff = p.coeff (n - 1) := by
      rw [leadingCoeff, hq_deg, show q = routhReduce p from rfl, routhReduce_coeff]
      have : (p.natDegree - (n - 1)) % 2 ≠ 0 := by omega
      simp [this]
    have hq_lead_pos : 0 < q.leadingCoeff := by rwa [hq_lead]
    have hq_ne : q ≠ 0 := leadingCoeff_ne_zero.mp hq_lead_pos.ne'
    have h_hb := (hermite_biehler (by omega : 1 ≤ p.natDegree)).mp hp
    rcases h_hb with ⟨_, hprod, h_no_common, h_uv, h_vu, ⟨S, hScard, hS⟩, ⟨T, hTcard, hT⟩⟩
    have hu_ne : hermiteU p ≠ 0 := hermiteU_ne_zero (by omega) hprod
    have hv_ne : hermiteV p ≠ 0 := hermiteV_ne_zero (by omega) hprod
    obtain ⟨hu_prod, hu_iff⟩ := eval_eq_prod_of_card_roots hu_ne hScard (hermiteU_natDegree_le p) hS
    obtain ⟨hv_prod, hv_iff⟩ := eval_eq_prod_of_card_roots hv_ne hTcard (hermiteV_natDegree_le p) hT
    rcases eq_or_lt_of_le hdeg with hn2 | hn3
    · have hq1 : q.natDegree = 1 := by omega
      have ha0 : 0 < p.coeff 0 := stodola_pos hp hp_lead 0 (Nat.zero_le _)
      have hq0 : q.coeff 0 = p.coeff 0 := by
        rw [show q = routhReduce p from rfl, routhReduce_coeff]; simp
      refine ⟨hq_ne, fun z hz => ?_⟩
      have hq_eq : q = C q.leadingCoeff * X + C (q.coeff 0) := by
        have h := eq_X_add_C_of_natDegree_le_one (by rw [hq1])
        rw [← hq1, ← leadingCoeff] at h
        exact h
      rw [hq_eq, map_add, map_mul, aeval_C, aeval_X, aeval_C] at hz
      have hz_eq : z = (-(q.coeff 0 / q.leadingCoeff) : ℝ) := by
        have h1 : (q.leadingCoeff : ℂ) * z = -(q.coeff 0 : ℂ) := eq_neg_of_add_eq_zero_left hz
        have hlc : (q.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_lead_pos.ne'
        rw [mul_comm, ← eq_div_iff_mul_eq hlc] at h1
        rw [h1]; push_cast; ring
      rw [hz_eq, Complex.ofReal_re, neg_lt_zero]
      exact div_pos (by rwa [hq0]) hq_lead_pos
    · refine (hermite_biehler (by omega : 1 ≤ q.natDegree)).mpr ?_
      rcases Nat.even_or_odd n with heven | hodd
      · obtain ⟨m, hm⟩ := heven
        have hn_eq : n = 2 * m := by omega
        have hm2 : 2 ≤ m := by omega
        obtain ⟨hV_eq, hU_eq⟩ := hermiteU_routhReduce_even hdeg ⟨m, hm⟩ ha1.ne'
        have hv_q_eq : hermiteV q = hermiteV p := poly_eq_of_eval_eq hV_eq
        have hV_q_deg : (hermiteV q).natDegree = n - 1 := by
          rw [hv_q_eq]
          have h1 := hermiteV_natDegree_le p
          have h2 := card_roots' (hermiteV p)
          have h3 : T.card ≤ (hermiteV p).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hv_ne).mpr (hT s hs)))
              (Multiset.toFinset_card_le _)
          omega
        have hTcard_eq : T.card = (hermiteV q).natDegree := by rw [hV_q_deg, hTcard]; omega
        have hT_q : ∀ s ∈ T, (hermiteV q).eval s = 0 := fun s hs => by rw [hv_q_eq]; exact hT s hs
        have hV_q_ne : hermiteV q ≠ 0 := by rw [hv_q_eq]; exact hv_ne
        have h_alt : ∀ t₁ t₂ : ℝ, t₁ ∈ T → t₂ ∈ T → t₁ < t₂ →
            (∀ x ∈ Set.Ioo t₁ t₂, x ∉ T) →
            (hermiteU q).eval t₁ * (hermiteU q).eval t₂ < 0 := by
          intro t₁ t₂ ht₁ ht₂ hlt h_no
          rw [hU_eq t₁, hU_eq t₂, hT t₁ ht₁, hT t₂ ht₂, mul_zero, add_zero, mul_zero, add_zero]
          exact opp_sign_of_interlace hu_ne (by rw [hScard, (hermiteU_natDegree_eq ⟨m, hm⟩ hp_ne).1, show p.natDegree = 2 * m from hn_eq]; omega)
            hS h_no_common h_uv h_vu hT ht₁ ht₂ hlt h_no hv_iff
        have hUq_deg : (hermiteU q).natDegree ≤ T.card - 1 := by
          have h1 := hermiteU_natDegree_le q
          rw [hq_deg, hn_eq] at h1
          rw [hTcard, show p.natDegree = 2 * m from hn_eq]; omega
        obtain ⟨S_q, hSq_card, hSq, h_uv_q, h_vu_q, h_no_common_q⟩ :=
          routh_iv_roots_of_interlace hTcard_eq (by rw [hTcard]; omega) hT_q hV_q_ne hUq_deg h_alt
        have hUq_ne : hermiteU q ≠ 0 := by
          intro h0
          have h_alt_fail := h_alt ((T.sort (· ≤ ·))[0]'(by rw [T.length_sort, hTcard]; omega))
            ((T.sort (· ≤ ·))[1]'(by rw [T.length_sort, hTcard]; omega))
            ((T.mem_sort (· ≤ ·)).mp (List.getElem_mem _)) ((T.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
            ((List.pairwise_iff_getElem.mp (pairwise_sort_lt T)) 0 1 (by rw [T.length_sort, hTcard]; omega)
              (by rw [T.length_sort, hTcard]; omega) (by omega))
            (fun x hx hxT => by
              obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((T.mem_sort (· ≤ ·)).mpr hxT)
              rw [← hix] at hx
              have h1 := lt_of_pairwise_getElem (pairwise_sort_lt T) (by rw [T.length_sort, hTcard]; omega) hi hx.1
              have h2 := lt_of_pairwise_getElem (pairwise_sort_lt T) hi (by rw [T.length_sort, hTcard]; omega) hx.2
              omega)
          simp [h0] at h_alt_fail
        have hUq_deg_eq : (hermiteU q).natDegree = 2 * (m - 1) := by
          have h1 := hermiteU_natDegree_le q
          have h2 := card_roots' (hermiteU q)
          have h3 : S_q.card ≤ (hermiteU q).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hUq_ne).mpr (hSq s hs)))
              (Multiset.toFinset_card_le _)
          rw [hq_deg, hSq_card, hTcard] at *
          omega
        obtain ⟨hUq_prod, hUq_iff⟩ := eval_eq_prod_of_card_roots hUq_ne hSq_card (by omega) hSq
        have hq_a1_pos : 0 < q.coeff (q.natDegree - 1) := by
          obtain ⟨r_last, hr_last_S, hr_last_max, hr_last_gt⟩ := exists_root_gt_last_of_interlace
            (by rw [hScard, hTcard]; omega) (by rw [hTcard]; omega) hS hT h_uv hv_iff
          let t_last := (T.sort (· ≤ ·))[T.card - 1]'(by rw [T.length_sort, hTcard]; omega)
          have ht_last_T : t_last ∈ T := (T.mem_sort _).mp (List.getElem_mem _)
          have ht_lt_r : t_last < r_last := hr_last_gt t_last ht_last_T
          have h_no_u : ∀ x ∈ Set.Icc t_last (r_last + 1), x ≠ r_last → x ∉ S := by
            intro x hx hne hxS
            rcases lt_or_gt_of_ne hne with h | h
            · obtain ⟨s, hs, hsv⟩ := h_uv x r_last h (hS x hxS) (hS r_last hr_last_S)
              have hsT : s ∈ T := (hv_iff s).mp hsv
              have hs_le : s ≤ t_last := by
                obtain ⟨i, hi, his⟩ := List.mem_iff_getElem.mp ((T.mem_sort (· ≤ ·)).mpr hsT)
                rw [← his]
                rcases eq_or_lt_of_le (show i ≤ T.card - 1 by rw [T.length_sort] at hi; omega) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp (pairwise_sort_lt T)) i (T.card - 1) hi
                    (by rw [T.length_sort, hTcard]; omega) h').le
              linarith [hx.1, hs.1]
            · obtain ⟨s, hs, hsv⟩ := h_uv r_last x h (hS r_last hr_last_S) (hS x hxS)
              linarith [hr_last_gt s ((hv_iff s).mp hsv), hs.1]
          have h_opp_u : (hermiteU p).eval t_last * (hermiteU p).eval (r_last + 1) < 0 := by
            rw [hu_prod t_last, hu_prod (r_last + 1)]
            exact sign_change_of_prod (leadingCoeff_ne_zero.mpr hu_ne) hr_last_S ht_lt_r (lt_add_one _)
              (fun r hr hne hIcc => h_no_u r hIcc hne hr)
          have h_pos_r : 0 < (hermiteU p).leadingCoeff * (hermiteU p).eval (r_last + 1) :=
            prod_outside_roots_sign hu_ne hu_prod (fun r hr => lt_of_le_of_lt (hr_last_max r hr) (lt_add_one _))
          have h_neg_t : (hermiteU p).leadingCoeff * (hermiteU p).eval t_last < 0 := by
            nlinarith [mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hu_ne)]
          have hUp_lead : (hermiteU p).leadingCoeff = (-1 : ℝ) ^ m * p.leadingCoeff := by
            have h1 := hermiteU_natDegree_eq ⟨m, hm⟩ hp_ne
            rw [show p.natDegree = 2 * m from hn_eq, show 2 * m / 2 = m by omega] at h1; exact h1.2
          have hUq_lead : (hermiteU q).leadingCoeff = (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) := by
            have h1 := coeff_of_hermiteU_natDegree (by omega : 1 ≤ m - 1) (by rw [hq_deg, hn_eq]; omega)
              (by rw [hUq_deg_eq])
            rw [hq_deg, hn_eq, show 2 * m - 1 - 1 = 2 * (m - 1) by omega]; exact h1
          have h_pos_qt : 0 < (hermiteU q).leadingCoeff * (hermiteU q).eval t_last := by
            apply prod_outside_roots_sign hUq_ne hUq_prod
            intro s hs
            by_contra hle
            push Not at hle
            have h_ne_t : s ≠ t_last := fun heq => h_no_common_q t_last (hT_q t_last ht_last_T) (heq ▸ hSq s hs)
            have h_lt_s : t_last < s := lt_of_le_of_ne hle h_ne_t.symm
            let LT := T.sort (· ≤ ·)
            have hLT_len : LT.length = T.card := T.length_sort (· ≤ ·)
            have hLT_sorted : LT.Pairwise (· < ·) := pairwise_sort_lt T
            have h_mid_Sq : ∀ j (hj : j + 1 < LT.length), ∃ r ∈ S_q, LT[j] < r ∧ r < LT[j + 1] := by
              intro j hj
              have h_lt : LT[j] < LT[j + 1] :=
                (List.pairwise_iff_getElem.mp hLT_sorted) j (j + 1) (by omega) hj (by omega)
              obtain ⟨r, hr, hru⟩ := h_vu_q LT[j] LT[j + 1] h_lt
                (hT_q _ ((T.mem_sort _).mp (List.getElem_mem _)))
                (hT_q _ ((T.mem_sort _).mp (List.getElem_mem _)))
              exact ⟨r, (hUq_iff r).mp hru, hr.1, hr.2⟩
            let f_Sq : Fin (LT.length - 1) → ℝ := fun j => (h_mid_Sq j.val (by omega)).choose
            have hf_inj : Function.Injective f_Sq := by
              intro j₁ j₂ heq
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · have hle' : LT[j₁.val + 1] ≤ LT[j₂.val] := by
                  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                  · exact le_of_eq (by congr 1)
                  · exact ((List.pairwise_iff_getElem.mp hLT_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h').le
                linarith [(h_mid_Sq j₁.val (by omega)).choose_spec.2.2, (h_mid_Sq j₂.val (by omega)).choose_spec.2.1]
              · have hle' : LT[j₂.val + 1] ≤ LT[j₁.val] := by
                  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                  · exact le_of_eq (by congr 1)
                  · exact ((List.pairwise_iff_getElem.mp hLT_sorted) (j₂.val + 1) j₁.val (by omega) (by omega) h').le
                linarith [(h_mid_Sq j₂.val (by omega)).choose_spec.2.2, (h_mid_Sq j₁.val (by omega)).choose_spec.2.1]
            have h_sub : Finset.univ.image f_Sq ⊆ S_q.erase s := by
              intro x hx
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              refine Finset.mem_erase.mpr ⟨?_, (h_mid_Sq j.val (by omega)).choose_spec.1⟩
              have h_le_t : LT[j.val + 1] ≤ t_last := by
                rcases eq_or_lt_of_le (show j.val + 1 ≤ T.card - 1 by omega) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLT_sorted) (j.val + 1) (T.card - 1) (by omega)
                    (by rw [hLT_len]; omega) h').le
              linarith [(h_mid_Sq j.val (by omega)).choose_spec.2.2, h_lt_s]
            have h_card_le := Finset.card_le_card h_sub
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
              Finset.card_erase_of_mem hs, hLT_len, hSq_card] at h_card_le
            omega
          have h_qt_eq : (hermiteU q).eval t_last = (hermiteU p).eval t_last := by
            rw [hU_eq t_last, hT t_last ht_last_T, mul_zero, add_zero]
          rw [h_qt_eq, hUq_lead] at h_pos_qt
          rw [hUp_lead] at h_neg_t
          have h_pow_rel : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring
          rw [h_pow_rel] at h_neg_t
          have h_prod_pos : 0 < (q.coeff (q.natDegree - 1) * p.leadingCoeff) *
              ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) ^ 2 := by
            have h1 : 0 < p.leadingCoeff * ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) := by linarith
            have h2 : 0 < q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) := by linarith
            nlinarith [mul_pos h1 h2]
          have h_sq_pos : 0 < ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) ^ 2 :=
            sq_pos_iff.mpr (by
              intro h0
              have : q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) = 0 := by
                rw [h0, mul_zero]
              linarith)
          have h_qp_pos : 0 < q.coeff (q.natDegree - 1) * p.leadingCoeff :=
            pos_of_mul_pos_left h_prod_pos h_sq_pos.le
          exact pos_of_mul_pos_left h_qp_pos hp_lead.le
        refine ⟨by omega, mul_pos hq_lead_pos hq_a1_pos, fun y hy => ?_, ?_, ?_, ⟨S_q, ?_, hSq⟩, ⟨T, ?_, hT_q⟩⟩
        · exact fun h0 => (h_no_common_q y h0) hy
        · exact fun r₁ r₂ hlt hr₁ hr₂ => h_uv_q r₁ r₂ hlt hr₁ hr₂
        · exact fun s₁ s₂ hlt hs₁ hs₂ => h_vu_q s₁ s₂ hlt hs₁ hs₂
        · rw [hq_deg, hSq_card, hTcard]; omega
        · rw [hq_deg, hTcard]; omega
      · obtain ⟨m, hm⟩ := hodd
        have hn_eq : n = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        obtain ⟨hU_eq, hV_eq⟩ := hermiteV_routhReduce_odd hdeg ⟨m, hm⟩ ha1.ne'
        have hu_q_eq : hermiteU q = hermiteU p := poly_eq_of_eval_eq hU_eq
        have hU_q_deg : (hermiteU q).natDegree = n - 1 := by
          rw [hu_q_eq]
          have h1 := hermiteU_natDegree_le p
          have h2 := card_roots' (hermiteU p)
          have h3 : S.card ≤ (hermiteU p).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hu_ne).mpr (hS s hs)))
              (Multiset.toFinset_card_le _)
          omega
        have hScard_eq : S.card = (hermiteU q).natDegree := by rw [hU_q_deg, hScard]; omega
        have hS_q : ∀ r ∈ S, (hermiteU q).eval r = 0 := fun r hr => by rw [hu_q_eq]; exact hS r hr
        have hU_q_ne : hermiteU q ≠ 0 := by rw [hu_q_eq]; exact hu_ne
        have h_alt : ∀ r₁ r₂ : ℝ, r₁ ∈ S → r₂ ∈ S → r₁ < r₂ →
            (∀ x ∈ Set.Ioo r₁ r₂, x ∉ S) →
            (hermiteV q).eval r₁ * (hermiteV q).eval r₂ < 0 := by
          intro r₁ r₂ hr₁ hr₂ hlt h_no
          rw [hV_eq r₁, hV_eq r₂, hS r₁ hr₁, hS r₂ hr₂, mul_zero, sub_zero, mul_zero, sub_zero]
          exact opp_sign_of_interlace hv_ne (by rw [hTcard, (hermiteV_natDegree_eq ⟨m, hm⟩ hp_ne).1, show p.natDegree = 2 * m + 1 from hn_eq]; omega) hT
            (fun y hy hu0 => h_no_common y hu0 hy) h_vu h_uv hS hr₁ hr₂ hlt h_no hu_iff
        have hVq_deg : (hermiteV q).natDegree ≤ S.card - 1 := by
          have h1 := hermiteV_natDegree_le q
          rw [hq_deg, hn_eq] at h1
          rw [hScard, show p.natDegree = 2 * m + 1 from hn_eq]; omega
        obtain ⟨T_q, hTq_card, hTq, h_vu_q, h_uv_q, h_no_common_q⟩ :=
          routh_iv_roots_of_interlace hScard_eq (by rw [hScard]; omega) hS_q hU_q_ne hVq_deg h_alt
        have hVq_ne : hermiteV q ≠ 0 := by
          intro h0
          have h_alt_fail := h_alt ((S.sort (· ≤ ·))[0]'(by rw [S.length_sort, hScard]; omega))
            ((S.sort (· ≤ ·))[1]'(by rw [S.length_sort, hScard]; omega))
            ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem _)) ((S.mem_sort (· ≤ ·)).mp (List.getElem_mem _))
            ((List.pairwise_iff_getElem.mp (pairwise_sort_lt S)) 0 1 (by rw [S.length_sort, hScard]; omega)
              (by rw [S.length_sort, hScard]; omega) (by omega))
            (fun x hx hxS => by
              obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr hxS)
              rw [← hix] at hx
              have h1 := lt_of_pairwise_getElem (pairwise_sort_lt S) (by rw [S.length_sort, hScard]; omega) hi hx.1
              have h2 := lt_of_pairwise_getElem (pairwise_sort_lt S) hi (by rw [S.length_sort, hScard]; omega) hx.2
              omega)
          simp [h0] at h_alt_fail
        have hVq_deg_eq : (hermiteV q).natDegree = 2 * m - 1 := by
          have h1 := hermiteV_natDegree_le q
          have h2 := card_roots' (hermiteV q)
          have h3 : T_q.card ≤ (hermiteV q).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hVq_ne).mpr (hTq s hs)))
              (Multiset.toFinset_card_le _)
          rw [hq_deg, hTq_card, hScard] at *
          omega
        obtain ⟨hVq_prod, hVq_iff⟩ := eval_eq_prod_of_card_roots hVq_ne hTq_card (by omega) hTq
        have hq_a1_pos : 0 < q.coeff (q.natDegree - 1) := by
          obtain ⟨t_last, ht_last_T, ht_last_max, ht_last_gt⟩ := exists_root_gt_last_of_interlace
            (by rw [hTcard, hScard]; omega) (by rw [hScard]; omega) hT hS h_vu hu_iff
          let s_last := (S.sort (· ≤ ·))[S.card - 1]'(by rw [S.length_sort, hScard]; omega)
          have hs_last_S : s_last ∈ S := (S.mem_sort _).mp (List.getElem_mem _)
          have hs_lt_t : s_last < t_last := ht_last_gt s_last hs_last_S
          have h_no_v : ∀ x ∈ Set.Icc s_last (t_last + 1), x ≠ t_last → x ∉ T := by
            intro x hx hne hxT
            rcases lt_or_gt_of_ne hne with h | h
            · obtain ⟨r, hr, hru⟩ := h_vu x t_last h (hT x hxT) (hT t_last ht_last_T)
              have hrS : r ∈ S := (hu_iff r).mp hru
              have hr_le : r ≤ s_last := by
                obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp ((S.mem_sort (· ≤ ·)).mpr hrS)
                rw [← hir]
                rcases eq_or_lt_of_le (show i ≤ S.card - 1 by rw [S.length_sort] at hi; omega) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp (pairwise_sort_lt S)) i (S.card - 1) hi
                    (by rw [S.length_sort, hScard]; omega) h').le
              linarith [hx.1, hr.1]
            · obtain ⟨r, hr, hru⟩ := h_vu t_last x h (hT t_last ht_last_T) (hT x hxT)
              linarith [ht_last_gt r ((hu_iff r).mp hru), hr.1]
          have h_opp_v : (hermiteV p).eval s_last * (hermiteV p).eval (t_last + 1) < 0 := by
            rw [hv_prod s_last, hv_prod (t_last + 1)]
            exact sign_change_of_prod (leadingCoeff_ne_zero.mpr hv_ne) ht_last_T hs_lt_t (lt_add_one _)
              (fun r hr hne hIcc => h_no_v r hIcc hne hr)
          have h_pos_t : 0 < (hermiteV p).leadingCoeff * (hermiteV p).eval (t_last + 1) :=
            prod_outside_roots_sign hv_ne hv_prod (fun t ht => lt_of_le_of_lt (ht_last_max t ht) (lt_add_one _))
          have h_neg_s : (hermiteV p).leadingCoeff * (hermiteV p).eval s_last < 0 := by
            nlinarith [mul_self_pos.mpr (leadingCoeff_ne_zero.mpr hv_ne)]
          have hVp_lead : (hermiteV p).leadingCoeff = (-1 : ℝ) ^ m * p.leadingCoeff := by
            have h1 := hermiteV_natDegree_eq ⟨m, hm⟩ hp_ne
            rw [show p.natDegree = 2 * m + 1 from hn_eq, show (2 * m + 1) / 2 = m by omega] at h1; exact h1.2
          have hVq_lead : (hermiteV q).leadingCoeff = (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) := by
            have h1 := coeff_of_hermiteV_natDegree hm1 (by rw [hq_deg, hn_eq]; omega)
              (by rw [hVq_deg_eq])
            rw [hq_deg, hn_eq, show 2 * m + 1 - 1 - 1 = 2 * m - 1 by omega]; exact h1
          have h_pos_qs : 0 < (hermiteV q).leadingCoeff * (hermiteV q).eval s_last := by
            apply prod_outside_roots_sign hVq_ne hVq_prod
            intro t ht
            by_contra hle
            push Not at hle
            have h_ne_s : t ≠ s_last := fun heq => h_no_common_q s_last (hS_q s_last hs_last_S) (heq.symm ▸ hTq t ht)
            have h_lt_t : s_last < t := lt_of_le_of_ne hle h_ne_s.symm
            let LS := S.sort (· ≤ ·)
            have hLS_len : LS.length = S.card := S.length_sort (· ≤ ·)
            have hLS_sorted : LS.Pairwise (· < ·) := pairwise_sort_lt S
            have h_mid_Tq : ∀ j (hj : j + 1 < LS.length), ∃ r ∈ T_q, LS[j] < r ∧ r < LS[j + 1] := by
              intro j hj
              have h_lt : LS[j] < LS[j + 1] :=
                (List.pairwise_iff_getElem.mp hLS_sorted) j (j + 1) (by omega) hj (by omega)
              obtain ⟨r, hr, hrv⟩ := h_uv_q LS[j] LS[j + 1] h_lt
                (hS_q _ ((S.mem_sort _).mp (List.getElem_mem _)))
                (hS_q _ ((S.mem_sort _).mp (List.getElem_mem _)))
              exact ⟨r, (hVq_iff r).mp hrv, hr.1, hr.2⟩
            let f_Tq : Fin (LS.length - 1) → ℝ := fun j => (h_mid_Tq j.val (by omega)).choose
            have hf_inj : Function.Injective f_Tq := by
              intro j₁ j₂ heq
              by_contra hne
              rcases lt_or_gt_of_ne hne with h | h
              · have hle' : LS[j₁.val + 1] ≤ LS[j₂.val] := by
                  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                  · exact le_of_eq (by congr 1)
                  · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h').le
                linarith [(h_mid_Tq j₁.val (by omega)).choose_spec.2.2, (h_mid_Tq j₂.val (by omega)).choose_spec.2.1]
              · have hle' : LS[j₂.val + 1] ≤ LS[j₁.val] := by
                  rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                  · exact le_of_eq (by congr 1)
                  · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j₂.val + 1) j₁.val (by omega) (by omega) h').le
                linarith [(h_mid_Tq j₂.val (by omega)).choose_spec.2.2, (h_mid_Tq j₁.val (by omega)).choose_spec.2.1]
            have h_sub : Finset.univ.image f_Tq ⊆ T_q.erase t := by
              intro x hx
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
              refine Finset.mem_erase.mpr ⟨?_, (h_mid_Tq j.val (by omega)).choose_spec.1⟩
              have h_le_s : LS[j.val + 1] ≤ s_last := by
                rcases eq_or_lt_of_le (show j.val + 1 ≤ S.card - 1 by omega) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j.val + 1) (S.card - 1) (by omega)
                    (by rw [hLS_len]; omega) h').le
              linarith [(h_mid_Tq j.val (by omega)).choose_spec.2.2, h_lt_t]
            have h_card_le := Finset.card_le_card h_sub
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
              Finset.card_erase_of_mem ht, hLS_len, hTq_card] at h_card_le
            omega
          have h_qs_eq : (hermiteV q).eval s_last = (hermiteV p).eval s_last := by
            rw [hV_eq s_last, hS s_last hs_last_S, mul_zero, sub_zero]
          rw [h_qs_eq, hVq_lead] at h_pos_qs
          rw [hVp_lead] at h_neg_s
          have h_pow_rel : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring
          rw [h_pow_rel] at h_neg_s
          have h_prod_pos : 0 < (q.coeff (q.natDegree - 1) * p.leadingCoeff) *
              ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) ^ 2 := by
            have h1 : 0 < p.leadingCoeff * ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) := by linarith
            have h2 : 0 < q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) := by linarith
            nlinarith [mul_pos h1 h2]
          have h_sq_pos : 0 < ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) ^ 2 :=
            sq_pos_iff.mpr (by
              intro h0
              have : q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) = 0 := by
                rw [h0, mul_zero]
              linarith)
          have h_qp_pos : 0 < q.coeff (q.natDegree - 1) * p.leadingCoeff :=
            pos_of_mul_pos_left h_prod_pos h_sq_pos.le
          exact pos_of_mul_pos_left h_qp_pos hp_lead.le
        refine ⟨by omega, mul_pos hq_lead_pos hq_a1_pos, fun y hy => ?_, ?_, ?_, ⟨S, ?_, hS_q⟩, ⟨T_q, ?_, hTq⟩⟩
        · exact h_no_common_q y hy
        · exact fun r₁ r₂ hlt hr₁ hr₂ => h_uv_q r₁ r₂ hlt hr₁ hr₂
        · exact fun s₁ s₂ hlt hs₁ hs₂ => h_vu_q s₁ s₂ hlt hs₁ hs₂
        · rw [hq_deg, hScard]; omega
        · rw [hq_deg, hTq_card, hScard]; omega

private lemma routhReduce_hurwitz_bwd {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (hp_lead : 0 < p.leadingCoeff) :
    0 < p.coeff (p.natDegree - 1) ∧ IsHurwitz (routhReduce p) → IsHurwitz p := by
    set n := p.natDegree
    set q := routhReduce p
    have hp_ne : p ≠ 0 := leadingCoeff_ne_zero.mp hp_lead.ne'
    rintro ⟨ha1, hq⟩
    have hq_deg : q.natDegree = n - 1 := routhReduce_natDegree hdeg ha1.ne'
    have hq_lead : q.leadingCoeff = p.coeff (n - 1) := by
      rw [leadingCoeff, hq_deg, show q = routhReduce p from rfl, routhReduce_coeff]
      have : (p.natDegree - (n - 1)) % 2 ≠ 0 := by omega
      simp [this]
    have hq_lead_pos : 0 < q.leadingCoeff := by rwa [hq_lead]
    have hq_ne : q ≠ 0 := leadingCoeff_ne_zero.mp hq_lead_pos.ne'
    rcases eq_or_lt_of_le hdeg with hn2 | hn3
    · have ha0 : 0 < p.coeff 0 := by
        have hq0 := stodola_pos hq hq_lead_pos 0 (Nat.zero_le _)
        have h_eq : q.coeff 0 = p.coeff 0 := by
          rw [show q = routhReduce p from rfl, routhReduce_coeff]; simp
        rwa [h_eq] at hq0
      refine ⟨hp_ne, fun z hz => ?_⟩
      have hp_eq : p = C p.leadingCoeff * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
        ext k
        rcases lt_trichotomy k 2 with hk | rfl | hk
        · interval_cases k <;> simp [coeff_X_pow]
        · rw [leadingCoeff, show p.natDegree = 2 from hn2.symm]; simp
        · rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < k by rw [show p.natDegree = 2 from hn2.symm]; omega)]
          simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
            show k ≠ 0 by omega, show 1 ≠ k by omega, show k ≠ 2 by omega, ↓reduceIte, mul_zero, add_zero]
      rw [hp_eq, map_add, map_add, map_mul, map_mul, map_pow, aeval_C, aeval_C, aeval_C, aeval_X] at hz
      by_contra h_re
      push Not at h_re
      have him := congr_arg Complex.im hz
      simp only [Complex.coe_algebraMap, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.zero_im] at him
      have h_im_eq : z.im * (2 * p.leadingCoeff * z.re + p.coeff 1) = 0 := by
        have : (z ^ 2).im = 2 * z.re * z.im := by rw [sq, Complex.mul_im]; ring
        rw [this] at him; linarith
      have ha1' : 0 < p.coeff 1 := by rwa [show 1 = n - 1 by omega]
      rcases mul_eq_zero.mp h_im_eq with hzim | h_lin
      · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
        rw [hz_eq] at hz
        have hz_real : p.leadingCoeff * z.re ^ 2 + p.coeff 1 * z.re + p.coeff 0 = 0 := by
          have := congr_arg Complex.re hz
          simpa [sq] using this
        nlinarith [sq_nonneg z.re]
      · nlinarith [mul_nonneg hp_lead.le h_re]
    · have h_hb_q := (hermite_biehler (by omega : 1 ≤ q.natDegree)).mp hq
      rcases h_hb_q with ⟨_, hprod_q, h_no_common_q, h_uv_q, h_vu_q, ⟨S_q, hSq_card, hSq⟩, ⟨T_q, hTq_card, hTq⟩⟩
      have hu_q_ne : hermiteU q ≠ 0 := hermiteU_ne_zero (by omega) hprod_q
      have hv_q_ne : hermiteV q ≠ 0 := hermiteV_ne_zero (by omega) hprod_q
      obtain ⟨hUq_prod, hUq_iff⟩ := eval_eq_prod_of_card_roots hu_q_ne hSq_card (hermiteU_natDegree_le q) hSq
      obtain ⟨hVq_prod, hVq_iff⟩ := eval_eq_prod_of_card_roots hv_q_ne hTq_card (hermiteV_natDegree_le q) hTq
      have hq_a1_pos : 0 < q.coeff (q.natDegree - 1) := stodola_pos hq hq_lead_pos (q.natDegree - 1) (Nat.sub_le _ _)
      refine (hermite_biehler (by omega : 1 ≤ p.natDegree)).mpr ?_
      rcases Nat.even_or_odd n with heven | hodd
      · obtain ⟨m, hm⟩ := heven
        have hn_eq : n = 2 * m := by omega
        have hm2 : 2 ≤ m := by omega
        obtain ⟨hV_eq, hU_eq⟩ := hermiteU_routhReduce_even hdeg ⟨m, hm⟩ ha1.ne'
        have hv_p_eq : hermiteV p = hermiteV q := (poly_eq_of_eval_eq hV_eq).symm
        have hV_p_ne : hermiteV p ≠ 0 := by rw [hv_p_eq]; exact hv_q_ne
        have hT_p : ∀ s ∈ T_q, (hermiteV p).eval s = 0 := fun s hs => by rw [hv_p_eq]; exact hTq s hs
        have hV_p_deg : (hermiteV p).natDegree = 2 * (m - 1) + 1 := by
          rw [hv_p_eq]
          have h1 := hermiteV_natDegree_le q
          have h2 := card_roots' (hermiteV q)
          have h3 : T_q.card ≤ (hermiteV q).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hv_q_ne).mpr (hTq s hs)))
              (Multiset.toFinset_card_le _)
          rw [hq_deg, hn_eq] at h1
          rw [hTq_card, hq_deg, hn_eq] at h3
          omega
        have hTq_card_eq : T_q.card = (hermiteV p).natDegree := by
          rw [hV_p_deg, hTq_card, hq_deg, hn_eq]; omega
        have hUq_deg_eq : (hermiteU q).natDegree = 2 * (m - 1) := by
          have h1 := hermiteU_natDegree_le q
          have h2 := card_roots' (hermiteU q)
          have h3 : S_q.card ≤ (hermiteU q).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hu_q_ne).mpr (hSq s hs)))
              (Multiset.toFinset_card_le _)
          rw [hq_deg, hn_eq] at h1
          rw [hSq_card, hq_deg, hn_eq] at h3
          omega
        have h_alt : ∀ t₁ t₂ : ℝ, t₁ ∈ T_q → t₂ ∈ T_q → t₁ < t₂ →
            (∀ x ∈ Set.Ioo t₁ t₂, x ∉ T_q) →
            (hermiteU p).eval t₁ * (hermiteU p).eval t₂ < 0 := by
          intro t₁ t₂ ht₁ ht₂ hlt h_no
          have h1 : (hermiteU p).eval t₁ = (hermiteU q).eval t₁ := by
            have := hU_eq t₁; rw [hv_p_eq, hTq t₁ ht₁, mul_zero, add_zero] at this; exact this.symm
          have h2 : (hermiteU p).eval t₂ = (hermiteU q).eval t₂ := by
            have := hU_eq t₂; rw [hv_p_eq, hTq t₂ ht₂, mul_zero, add_zero] at this; exact this.symm
          rw [h1, h2]
          exact opp_sign_of_interlace hu_q_ne (by rw [hSq_card, hUq_deg_eq, hq_deg, hn_eq]; omega) hSq h_no_common_q h_uv_q h_vu_q hTq ht₁ ht₂ hlt h_no hVq_iff
        have hUp_deg_eq : (hermiteU p).natDegree = 2 * m ∧
            (hermiteU p).leadingCoeff = (-1 : ℝ) ^ m * p.leadingCoeff := by
          have h1 := hermiteU_natDegree_eq ⟨m, hm⟩ hp_ne
          rw [show p.natDegree = 2 * m from hn_eq, show 2 * m / 2 = m by omega] at h1; exact h1
        have hUq_lead : (hermiteU q).leadingCoeff = (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) := by
          have h1 := coeff_of_hermiteU_natDegree (by omega : 1 ≤ m - 1) (by rw [hq_deg, hn_eq]; omega) hUq_deg_eq
          rw [hq_deg, hn_eq, show 2 * m - 1 - 1 = 2 * (m - 1) by omega]; exact h1
        let LT := T_q.sort (· ≤ ·)
        have hLT_len : LT.length = T_q.card := T_q.length_sort (· ≤ ·)
        have hLT_sorted : LT.Pairwise (· < ·) := pairwise_sort_lt T_q
        let t_first := LT[0]'(by rw [hLT_len, hTq_card, hq_deg, hn_eq]; omega)
        let t_last := LT[T_q.card - 1]'(by rw [hLT_len, hTq_card, hq_deg, hn_eq]; omega)
        have ht_first_T : t_first ∈ T_q := (T_q.mem_sort _).mp (List.getElem_mem _)
        have ht_last_T : t_last ∈ T_q := (T_q.mem_sort _).mp (List.getElem_mem _)
        have h_Sq_between : ∀ r ∈ S_q, t_first < r ∧ r < t_last := by
          intro r hr
          by_contra h_not
          have h_out : r ≤ t_first ∨ t_last ≤ r := by
            rw [not_and_or] at h_not; rcases h_not with h | h <;> [left; right] <;> linarith
          have h_ne1 : r ≠ t_first := fun heq => h_no_common_q r (hSq r hr) (heq ▸ hTq t_first ht_first_T)
          have h_ne2 : r ≠ t_last := fun heq => h_no_common_q r (hSq r hr) (heq ▸ hTq t_last ht_last_T)
          have h_mid_Sq : ∀ j (hj : j + 1 < LT.length), ∃ x ∈ S_q, LT[j] < x ∧ x < LT[j + 1] := by
            intro j hj
            have h_lt : LT[j] < LT[j + 1] :=
              (List.pairwise_iff_getElem.mp hLT_sorted) j (j + 1) (by omega) hj (by omega)
            obtain ⟨x, hx, hxu⟩ := h_vu_q LT[j] LT[j + 1] h_lt
              (hTq _ ((T_q.mem_sort _).mp (List.getElem_mem _)))
              (hTq _ ((T_q.mem_sort _).mp (List.getElem_mem _)))
            exact ⟨x, (hUq_iff x).mp hxu, hx.1, hx.2⟩
          let f_Sq : Fin (LT.length - 1) → ℝ := fun j => (h_mid_Sq j.val (by omega)).choose
          have hf_inj : Function.Injective f_Sq := by
            intro j₁ j₂ heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have hle' : LT[j₁.val + 1] ≤ LT[j₂.val] := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLT_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h').le
              linarith [(h_mid_Sq j₁.val (by omega)).choose_spec.2.2, (h_mid_Sq j₂.val (by omega)).choose_spec.2.1]
            · have hle' : LT[j₂.val + 1] ≤ LT[j₁.val] := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLT_sorted) (j₂.val + 1) j₁.val (by omega) (by omega) h').le
              linarith [(h_mid_Sq j₂.val (by omega)).choose_spec.2.2, (h_mid_Sq j₁.val (by omega)).choose_spec.2.1]
          have h_sub : Finset.univ.image f_Sq ⊆ S_q.erase r := by
            intro x hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            refine Finset.mem_erase.mpr ⟨?_, (h_mid_Sq j.val (by omega)).choose_spec.1⟩
            rcases h_out with h_lo | h_hi
            · have h_ge_t : t_first ≤ LT[j.val] := by
                rcases Nat.eq_zero_or_pos j.val with h0 | hp
                · exact le_of_eq (by dsimp only [t_first]; congr 1; exact h0.symm)
                · exact ((List.pairwise_iff_getElem.mp hLT_sorted) 0 j.val (by omega) (by omega) hp).le
              linarith [(h_mid_Sq j.val (by omega)).choose_spec.2.1]
            · have h_le_t : LT[j.val + 1] ≤ t_last := by
                rcases eq_or_lt_of_le (show j.val + 1 ≤ T_q.card - 1 by rw [hLT_len] at *; omega) with h' | h'
                · exact le_of_eq (by dsimp only [t_last]; congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLT_sorted) (j.val + 1) (T_q.card - 1) (by omega)
                    (by rw [hLT_len]; omega) h').le
              linarith [(h_mid_Sq j.val (by omega)).choose_spec.2.2]
          have h_card_le := Finset.card_le_card h_sub
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem hr, hLT_len, hTq_card, hSq_card] at h_card_le
          omega
        have h_hi : ∃ y_hi : ℝ, (∀ r ∈ T_q, r < y_hi) ∧
            (hermiteU p).eval t_last * (hermiteU p).eval y_hi < 0 := by
          have h_ev := eventually_sign_atTop (by rw [hUp_deg_eq.1]; omega : 1 ≤ (hermiteU p).natDegree)
          obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp h_ev
          let y_hi := max B (t_last + 1)
          have hy_hi_sign := hB y_hi (le_max_left _ _)
          have h_t_sign : 0 < (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) * (hermiteU p).eval t_last := by
            have h1 := prod_outside_roots_sign hu_q_ne hUq_prod (fun r hr => (h_Sq_between r hr).2)
            have h_eq : (hermiteU q).eval t_last = (hermiteU p).eval t_last := by
              have := hU_eq t_last; rw [hv_p_eq, hTq t_last ht_last_T, mul_zero, add_zero] at this; exact this
            rwa [hUq_lead, h_eq] at h1
          rw [hUp_deg_eq.2, show (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring] at hy_hi_sign
          have h_mul : ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) *
              ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_hi) < 0 := by
            have h_mul_pos : 0 < q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) := by
              linarith
            have h1 : 0 < (-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last :=
              pos_of_mul_pos_right h_mul_pos hq_a1_pos.le
            have h2 : (-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_hi < 0 :=
              neg_pos.mp (pos_of_mul_pos_right (by linarith [hy_hi_sign] :
                0 < p.leadingCoeff * -((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_hi)) hp_lead.le)
            exact mul_neg_of_pos_of_neg h1 h2
          have h_sq : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h_opp : (hermiteU p).eval t_last * (hermiteU p).eval y_hi < 0 := by
            have : ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_last) *
                ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_hi) =
                ((-1 : ℝ) ^ (m - 1)) ^ 2 * ((hermiteU p).eval t_last * (hermiteU p).eval y_hi) := by ring
            rw [this, h_sq, one_mul] at h_mul; exact h_mul
          refine ⟨y_hi, fun r hr => ?_, h_opp⟩
          have hr_le : r ≤ t_last := by
            obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp ((T_q.mem_sort (· ≤ ·)).mpr hr)
            rw [← hir]
            have hi' : i < LT.length := by rw [hLT_len, ← T_q.length_sort (· ≤ ·)]; exact hi
            rcases eq_or_lt_of_le (show i ≤ T_q.card - 1 by rw [← hLT_len]; exact Nat.le_pred_of_lt hi') with rfl | h'
            · dsimp only [t_last]; exact le_rfl
            · exact ((List.pairwise_iff_getElem.mp hLT_sorted) i (T_q.card - 1) hi'
                (by rw [hLT_len]; omega) h').le
          exact lt_of_le_of_lt hr_le (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
        have h_lo : ∃ y_lo : ℝ, (∀ r ∈ T_q, y_lo < r) ∧
            (hermiteU p).eval y_lo * (hermiteU p).eval t_first < 0 := by
          have h_ev := eventually_sign_atBot (by rw [hUp_deg_eq.1]; omega : 1 ≤ (hermiteU p).natDegree)
          obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp h_ev
          let y_lo := min B (t_first - 1)
          have hy_lo_sign := hB y_lo (min_le_left _ _)
          have h_even_pow : (-1 : ℝ) ^ (hermiteU p).natDegree = 1 := by
            rw [hUp_deg_eq.1, pow_mul]; norm_num
          rw [h_even_pow, one_mul, hUp_deg_eq.2, show (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring] at hy_lo_sign
          have h_t_sign : 0 < (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) * (hermiteU p).eval t_first := by
            have h1 := prod_below_roots_sign hu_q_ne hUq_prod (fun r hr => (h_Sq_between r hr).1)
            have h_even_q : (-1 : ℝ) ^ S_q.card = 1 := by
              rw [hSq_card, hq_deg, hn_eq, show (2 * m - 1) / 2 = m - 1 by omega, pow_mul]; norm_num
            have h_eq : (hermiteU q).eval t_first = (hermiteU p).eval t_first := by
              have := hU_eq t_first; rw [hv_p_eq, hTq t_first ht_first_T, mul_zero, add_zero] at this; exact this
            rwa [h_even_q, one_mul, hUq_lead, h_eq] at h1
          have h_mul : ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_lo) *
              ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_first) < 0 := by
            have hy_lo' : 0 < p.leadingCoeff * -((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_lo) := by
              rwa [show -((-1 : ℝ) ^ (m - 1)) * p.leadingCoeff * (hermiteU p).eval y_lo =
                p.leadingCoeff * -((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_lo) by ring] at hy_lo_sign
            have h1 : (-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_lo < 0 :=
              neg_pos.mp (pos_of_mul_pos_right hy_lo' hp_lead.le)
            have h_mul_pos : 0 < q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_first) := by
              rwa [show (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) * (hermiteU p).eval t_first =
                q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_first) by ring] at h_t_sign
            have h2 : 0 < (-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_first :=
              pos_of_mul_pos_right h_mul_pos hq_a1_pos.le
            exact mul_neg_of_neg_of_pos h1 h2
          have h_sq : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h_opp : (hermiteU p).eval y_lo * (hermiteU p).eval t_first < 0 := by
            have : ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval y_lo) *
                ((-1 : ℝ) ^ (m - 1) * (hermiteU p).eval t_first) =
                ((-1 : ℝ) ^ (m - 1)) ^ 2 * ((hermiteU p).eval y_lo * (hermiteU p).eval t_first) := by ring
            rw [this, h_sq, one_mul] at h_mul; exact h_mul
          refine ⟨y_lo, fun r hr => ?_, h_opp⟩
          have hr_ge : t_first ≤ r := by
            obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp ((T_q.mem_sort (· ≤ ·)).mpr hr)
            rw [← hir]
            rcases Nat.eq_zero_or_pos i with rfl | hp
            · dsimp only [t_first]; exact le_rfl
            · exact ((List.pairwise_iff_getElem.mp (pairwise_sort_lt T_q)) 0 i
                (by rw [T_q.length_sort, hTq_card, hq_deg, hn_eq]; omega) hi hp).le
          exact lt_of_lt_of_le (lt_of_le_of_lt (min_le_right _ _) (sub_one_lt _)) hr_ge
        obtain ⟨S_p, hSp_card, hSp, h_uv_p, h_vu_p, h_no_common_p⟩ :=
          routh_iv_roots_extend hTq_card_eq (by rw [hTq_card, hq_deg, hn_eq]; omega) hT_p hV_p_ne
            (by rw [hTq_card, hq_deg, hn_eq]; have := hermiteU_natDegree_le p; omega) h_alt
            (by convert h_lo using 2) (by convert h_hi using 3)
        refine ⟨by omega, mul_pos hp_lead ha1, fun y hy => ?_, ?_, ?_, ⟨S_p, ?_, hSp⟩, ⟨T_q, ?_, hT_p⟩⟩
        · exact fun h0 => (h_no_common_p y h0) hy
        · exact fun r₁ r₂ hlt hr₁ hr₂ => h_uv_p r₁ r₂ hlt hr₁ hr₂
        · exact fun s₁ s₂ hlt hs₁ hs₂ => h_vu_p s₁ s₂ hlt hs₁ hs₂
        · rw [hSp_card, hTq_card, hq_deg, hn_eq]; omega
        · rw [hTq_card, hq_deg, hn_eq]; omega
      · obtain ⟨m, hm⟩ := hodd
        have hn_eq : n = 2 * m + 1 := by omega
        have hm1 : 1 ≤ m := by omega
        obtain ⟨hU_eq, hV_eq⟩ := hermiteV_routhReduce_odd hdeg ⟨m, hm⟩ ha1.ne'
        have hu_p_eq : hermiteU p = hermiteU q := (poly_eq_of_eval_eq hU_eq).symm
        have hU_p_ne : hermiteU p ≠ 0 := by rw [hu_p_eq]; exact hu_q_ne
        have hS_p : ∀ r ∈ S_q, (hermiteU p).eval r = 0 := fun r hr => by rw [hu_p_eq]; exact hSq r hr
        have hU_p_deg : (hermiteU p).natDegree = 2 * m := by
          rw [hu_p_eq]
          have h1 := hermiteU_natDegree_le q
          have h2 := card_roots' (hermiteU q)
          have h3 : S_q.card ≤ (hermiteU q).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hu_q_ne).mpr (hSq s hs)))
              (Multiset.toFinset_card_le _)
          rw [hq_deg, hn_eq] at h1
          rw [hSq_card, hq_deg, hn_eq] at h3
          omega
        have hSq_card_eq : S_q.card = (hermiteU p).natDegree := by
          rw [hU_p_deg, hSq_card, hq_deg, hn_eq]; omega
        have hVq_deg_eq : (hermiteV q).natDegree = 2 * m - 1 := by
          have h1 := hermiteV_natDegree_le q
          have h2 := card_roots' (hermiteV q)
          have h3 : T_q.card ≤ (hermiteV q).roots.card :=
            le_trans (Finset.card_le_card fun s hs => Multiset.mem_toFinset.mpr ((mem_roots hv_q_ne).mpr (hTq s hs)))
              (Multiset.toFinset_card_le _)
          rw [hq_deg, hn_eq] at h1
          rw [hTq_card, hq_deg, hn_eq] at h3
          omega
        have h_alt : ∀ r₁ r₂ : ℝ, r₁ ∈ S_q → r₂ ∈ S_q → r₁ < r₂ →
            (∀ x ∈ Set.Ioo r₁ r₂, x ∉ S_q) →
            (hermiteV p).eval r₁ * (hermiteV p).eval r₂ < 0 := by
          intro r₁ r₂ hr₁ hr₂ hlt h_no
          have h1 : (hermiteV p).eval r₁ = (hermiteV q).eval r₁ := by
            have := hV_eq r₁; rw [hu_p_eq, hSq r₁ hr₁, mul_zero, sub_zero] at this; exact this.symm
          have h2 : (hermiteV p).eval r₂ = (hermiteV q).eval r₂ := by
            have := hV_eq r₂; rw [hu_p_eq, hSq r₂ hr₂, mul_zero, sub_zero] at this; exact this.symm
          rw [h1, h2]
          exact opp_sign_of_interlace hv_q_ne (by rw [hTq_card, hVq_deg_eq, hq_deg, hn_eq]; omega) hTq
            (fun y hy hu0 => h_no_common_q y hu0 hy) h_vu_q h_uv_q hSq hr₁ hr₂ hlt h_no hUq_iff
        have hVp_deg_eq : (hermiteV p).natDegree = 2 * m + 1 ∧
            (hermiteV p).leadingCoeff = (-1 : ℝ) ^ m * p.leadingCoeff := by
          have h1 := hermiteV_natDegree_eq ⟨m, hm⟩ hp_ne
          rw [show p.natDegree = 2 * m + 1 from hn_eq, show (2 * m + 1) / 2 = m by omega] at h1; exact h1
        have hVq_lead : (hermiteV q).leadingCoeff = (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) := by
          have h1 := coeff_of_hermiteV_natDegree hm1 (by rw [hq_deg, hn_eq]; omega) hVq_deg_eq
          rw [hq_deg, hn_eq, show 2 * m + 1 - 1 - 1 = 2 * m - 1 by omega]; exact h1
        let LS := S_q.sort (· ≤ ·)
        have hLS_len : LS.length = S_q.card := S_q.length_sort (· ≤ ·)
        have hLS_sorted : LS.Pairwise (· < ·) := pairwise_sort_lt S_q
        let s_first := LS[0]'(by rw [hLS_len, hSq_card, hq_deg, hn_eq]; omega)
        let s_last := LS[S_q.card - 1]'(by rw [hLS_len, hSq_card, hq_deg, hn_eq]; omega)
        have hs_first_S : s_first ∈ S_q := (S_q.mem_sort _).mp (List.getElem_mem _)
        have hs_last_S : s_last ∈ S_q := (S_q.mem_sort _).mp (List.getElem_mem _)
        have h_Tq_between : ∀ t ∈ T_q, s_first < t ∧ t < s_last := by
          intro t ht
          by_contra h_not
          have h_out : t ≤ s_first ∨ s_last ≤ t := by
            rw [not_and_or] at h_not; rcases h_not with h | h <;> [left; right] <;> linarith
          have h_ne1 : t ≠ s_first := fun heq => h_no_common_q s_first (hSq s_first hs_first_S) (heq ▸ hTq t ht)
          have h_ne2 : t ≠ s_last := fun heq => h_no_common_q s_last (hSq s_last hs_last_S) (heq ▸ hTq t ht)
          have h_mid_Tq : ∀ j (hj : j + 1 < LS.length), ∃ x ∈ T_q, LS[j] < x ∧ x < LS[j + 1] := by
            intro j hj
            have h_lt : LS[j] < LS[j + 1] :=
              (List.pairwise_iff_getElem.mp hLS_sorted) j (j + 1) (by omega) hj (by omega)
            obtain ⟨x, hx, hxv⟩ := h_uv_q LS[j] LS[j + 1] h_lt
              (hSq _ ((S_q.mem_sort _).mp (List.getElem_mem _)))
              (hSq _ ((S_q.mem_sort _).mp (List.getElem_mem _)))
            exact ⟨x, (hVq_iff x).mp hxv, hx.1, hx.2⟩
          let f_Tq : Fin (LS.length - 1) → ℝ := fun j => (h_mid_Tq j.val (by omega)).choose
          have hf_inj : Function.Injective f_Tq := by
            intro j₁ j₂ heq
            by_contra hne
            rcases lt_or_gt_of_ne hne with h | h
            · have hle' : LS[j₁.val + 1] ≤ LS[j₂.val] := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j₁.val + 1) j₂.val (by omega) (by omega) h').le
              linarith [(h_mid_Tq j₁.val (by omega)).choose_spec.2.2, (h_mid_Tq j₂.val (by omega)).choose_spec.2.1]
            · have hle' : LS[j₂.val + 1] ≤ LS[j₁.val] := by
                rcases eq_or_lt_of_le (Nat.succ_le_of_lt h) with h' | h'
                · exact le_of_eq (by congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j₂.val + 1) j₁.val (by omega) (by omega) h').le
              linarith [(h_mid_Tq j₂.val (by omega)).choose_spec.2.2, (h_mid_Tq j₁.val (by omega)).choose_spec.2.1]
          have h_sub : Finset.univ.image f_Tq ⊆ T_q.erase t := by
            intro x hx
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
            refine Finset.mem_erase.mpr ⟨?_, (h_mid_Tq j.val (by omega)).choose_spec.1⟩
            rcases h_out with h_lo | h_hi
            · have h_ge_s : s_first ≤ LS[j.val] := by
                rcases Nat.eq_zero_or_pos j.val with h0 | hp
                · exact le_of_eq (by dsimp only [s_first]; congr 1; exact h0.symm)
                · exact ((List.pairwise_iff_getElem.mp hLS_sorted) 0 j.val (by omega) (by omega) hp).le
              linarith [(h_mid_Tq j.val (by omega)).choose_spec.2.1]
            · have h_le_s : LS[j.val + 1] ≤ s_last := by
                rcases eq_or_lt_of_le (show j.val + 1 ≤ S_q.card - 1 by rw [hLS_len] at *; omega) with h' | h'
                · exact le_of_eq (by dsimp only [s_last]; congr 1)
                · exact ((List.pairwise_iff_getElem.mp hLS_sorted) (j.val + 1) (S_q.card - 1) (by omega)
                    (by rw [hLS_len]; omega) h').le
              linarith [(h_mid_Tq j.val (by omega)).choose_spec.2.2]
          have h_card_le := Finset.card_le_card h_sub
          rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin,
            Finset.card_erase_of_mem ht, hLS_len, hSq_card, hTq_card] at h_card_le
          omega
        have h_hi : ∃ y_hi : ℝ, (∀ r ∈ S_q, r < y_hi) ∧
            (hermiteV p).eval s_last * (hermiteV p).eval y_hi < 0 := by
          have h_ev := eventually_sign_atTop (by rw [hVp_deg_eq.1]; omega : 1 ≤ (hermiteV p).natDegree)
          obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp h_ev
          let y_hi := max B (s_last + 1)
          have hy_hi_sign := hB y_hi (le_max_left _ _)
          have h_s_sign : 0 < (-1 : ℝ) ^ (m - 1) * q.coeff (q.natDegree - 1) * (hermiteV p).eval s_last := by
            have h1 := prod_outside_roots_sign hv_q_ne hVq_prod (fun t ht => (h_Tq_between t ht).2)
            have h_eq : (hermiteV q).eval s_last = (hermiteV p).eval s_last := by
              have := hV_eq s_last; rw [hu_p_eq, hSq s_last hs_last_S, mul_zero, sub_zero] at this; exact this
            rwa [hVq_lead, h_eq] at h1
          rw [hVp_deg_eq.2, show (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring] at hy_hi_sign
          have h_mul : ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) *
              ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval y_hi) < 0 := by
            have h_mul_pos : 0 < q.coeff (q.natDegree - 1) * ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) := by
              linarith
            have h1 : 0 < (-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last :=
              pos_of_mul_pos_right h_mul_pos hq_a1_pos.le
            have h2 : (-1 : ℝ) ^ (m - 1) * (hermiteV p).eval y_hi < 0 := by nlinarith [hp_lead]
            nlinarith
          have h_sq : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h_opp : (hermiteV p).eval s_last * (hermiteV p).eval y_hi < 0 := by
            have : ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_last) *
                ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval y_hi) =
                ((-1 : ℝ) ^ (m - 1)) ^ 2 * ((hermiteV p).eval s_last * (hermiteV p).eval y_hi) := by ring
            rw [this, h_sq, one_mul] at h_mul; exact h_mul
          refine ⟨y_hi, fun r hr => ?_, h_opp⟩
          have hr_le : r ≤ s_last := by
            obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp ((S_q.mem_sort (· ≤ ·)).mpr hr)
            rw [← hir]
            rcases eq_or_lt_of_le (show i ≤ S_q.card - 1 by rw [S_q.length_sort (· ≤ ·)] at hi; omega) with h' | h'
            · exact le_of_eq (by congr 1)
            · exact ((List.pairwise_iff_getElem.mp (pairwise_sort_lt S_q)) i (S_q.card - 1) hi
                (by rw [S_q.length_sort, hSq_card, hq_deg, hn_eq]; omega) h').le
          exact lt_of_le_of_lt hr_le (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
        have h_lo : ∃ y_lo : ℝ, (∀ r ∈ S_q, y_lo < r) ∧
            (hermiteV p).eval y_lo * (hermiteV p).eval s_first < 0 := by
          have h_ev := eventually_sign_atBot (by rw [hVp_deg_eq.1]; omega : 1 ≤ (hermiteV p).natDegree)
          obtain ⟨B, hB⟩ := Filter.eventually_atBot.mp h_ev
          let y_lo := min B (s_first - 1)
          have hy_lo_sign := hB y_lo (min_le_left _ _)
          have h_odd_pow : (-1 : ℝ) ^ (hermiteV p).natDegree = -1 := by
            rw [hVp_deg_eq.1, pow_succ', pow_mul]; norm_num
          rw [h_odd_pow, neg_one_mul, hVp_deg_eq.2, show (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) by
            conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
            ring] at hy_lo_sign
          have h_s_sign : 0 < (-1 : ℝ) ^ m * q.coeff (q.natDegree - 1) * (hermiteV p).eval s_first := by
            have h1 := prod_below_roots_sign hv_q_ne hVq_prod (fun t ht => (h_Tq_between t ht).1)
            have h_odd_q : (-1 : ℝ) ^ T_q.card = -1 := by
              rw [hTq_card, hq_deg, hn_eq, show 2 * m + 1 - 1 - 1 = 2 * (m - 1) + 1 by omega,
                pow_succ', pow_mul]; norm_num
            have h_eq : (hermiteV q).eval s_first = (hermiteV p).eval s_first := by
              have := hV_eq s_first; rw [hu_p_eq, hSq s_first hs_first_S, mul_zero, sub_zero] at this; exact this
            rw [h_odd_q, neg_one_mul, hVq_lead, h_eq] at h1
            have h_pow_rel : -((-1 : ℝ) ^ (m - 1)) = (-1 : ℝ) ^ m := by
              conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
              ring
            rw [← h_pow_rel]
            simpa [mul_assoc] using h1
          have h_mul : ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval y_lo) *
              ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_first) < 0 := by
            have h1 : 0 < (-1 : ℝ) ^ (m - 1) * (hermiteV p).eval y_lo := by nlinarith [hp_lead]
            have h2 : (-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_first < 0 := by
              have h_pow_rel : (-1 : ℝ) ^ m = -((-1 : ℝ) ^ (m - 1)) := by
                conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
                ring
              rw [h_pow_rel] at h_s_sign
              nlinarith [hq_a1_pos]
            nlinarith
          have h_sq : ((-1 : ℝ) ^ (m - 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h_opp : (hermiteV p).eval y_lo * (hermiteV p).eval s_first < 0 := by
            have : ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval y_lo) *
                ((-1 : ℝ) ^ (m - 1) * (hermiteV p).eval s_first) =
                ((-1 : ℝ) ^ (m - 1)) ^ 2 * ((hermiteV p).eval y_lo * (hermiteV p).eval s_first) := by ring
            rw [this, h_sq, one_mul] at h_mul; exact h_mul
          refine ⟨y_lo, fun r hr => ?_, h_opp⟩
          have hr_ge : s_first ≤ r := by
            obtain ⟨i, hi, hir⟩ := List.mem_iff_getElem.mp ((S_q.mem_sort (· ≤ ·)).mpr hr)
            rw [← hir]
            rcases Nat.eq_zero_or_pos i with rfl | hp
            · dsimp only [s_first]; exact le_rfl
            · exact ((List.pairwise_iff_getElem.mp (pairwise_sort_lt S_q)) 0 i
                (by rw [S_q.length_sort, hSq_card, hq_deg, hn_eq]; omega) hi hp).le
          exact lt_of_lt_of_le (lt_of_le_of_lt (min_le_right _ _) (sub_one_lt _)) hr_ge
        obtain ⟨T_p, hTp_card, hTp, h_vu_p, h_uv_p, h_no_common_p⟩ :=
          routh_iv_roots_extend hSq_card_eq (by rw [hSq_card, hq_deg, hn_eq]; omega) hS_p hU_p_ne
            (by rw [hSq_card, hq_deg, hn_eq]; have := hermiteV_natDegree_le p; omega) h_alt
            (by convert h_lo using 2) (by convert h_hi using 3)
        refine ⟨by omega, mul_pos hp_lead ha1, fun y hy hu0 => ?_, ?_, ?_, ⟨S_q, ?_, hS_p⟩, ⟨T_p, ?_, hTp⟩⟩
        · exact h_no_common_p y hy hu0
        · exact fun r₁ r₂ hlt hr₁ hr₂ => h_uv_p r₁ r₂ hlt hr₁ hr₂
        · exact fun s₁ s₂ hlt hs₁ hs₂ => h_vu_p s₁ s₂ hlt hs₁ hs₂
        · rw [hSq_card, hq_deg, hn_eq]; omega
        · rw [hTp_card, hSq_card, hq_deg, hn_eq]; omega

/-- **Routh reduction step**: for `p : Polynomial ℝ` of degree `n ≥ 2` with
`0 < p.leadingCoeff`, `p` is Hurwitz stable if and only if `0 < p.coeff (n - 1)` and
`routhReduce p` is Hurwitz stable. -/
theorem routhReduce_hurwitz_iff {p : Polynomial ℝ} (hdeg : 2 ≤ p.natDegree)
    (hp_lead : 0 < p.leadingCoeff) :
    IsHurwitz p ↔ 0 < p.coeff (p.natDegree - 1) ∧ IsHurwitz (routhReduce p) :=
  ⟨routhReduce_hurwitz_fwd hdeg hp_lead, routhReduce_hurwitz_bwd hdeg hp_lead⟩

private lemma hurwitzDet_one {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree) :
    hurwitzDet p 1 = p.coeff (p.natDegree - 1) := by
  unfold hurwitzDet
  rw [Matrix.det_fin_one]
  have h0 : p.natDegree ≠ 0 := by omega
  simp [hurwitzMatrix, h0]

/-- **Routh-Hurwitz criterion**: For `p : Polynomial ℝ` of degree `n ≥ 1` with
`0 < p.leadingCoeff`, `p` is Hurwitz stable if and only if all leading principal
Hurwitz determinants `Δ₁, ..., Δₙ` are strictly positive. -/
theorem routh_hurwitz_criterion {p : Polynomial ℝ} (hdeg : 1 ≤ p.natDegree)
    (hp_lead : 0 < p.leadingCoeff) :
    IsHurwitz p ↔ ∀ k ∈ Set.Icc 1 p.natDegree, 0 < hurwitzDet p k := by
  suffices h_gen : ∀ n : ℕ, 1 ≤ n → ∀ p : Polynomial ℝ, p.natDegree = n →
      0 < p.leadingCoeff → (IsHurwitz p ↔ ∀ k ∈ Set.Icc 1 n, 0 < hurwitzDet p k) from
    h_gen p.natDegree hdeg p rfl hp_lead
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn1 p hn hp_lead
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have hp_ne : p ≠ 0 := leadingCoeff_ne_zero.mp hp_lead.ne'
      have h_det1 : hurwitzDet p 1 = p.coeff 0 := by rw [hurwitzDet_one (by omega), hn]
      constructor
      · intro hp k hk
        have hk1 : k = 1 := by simp only [Set.mem_Icc] at hk; omega
        rw [hk1, h_det1]
        exact stodola_pos hp hp_lead 0 (Nat.zero_le _)
      · intro h_pos
        have ha0 : 0 < p.coeff 0 := by rw [← h_det1]; exact h_pos 1 ⟨le_refl _, le_refl _⟩
        refine ⟨hp_ne, fun z hz => ?_⟩
        have hp_eq : p = C p.leadingCoeff * X + C (p.coeff 0) := by
          have h := eq_X_add_C_of_natDegree_le_one (by rw [hn])
          rwa [← hn, ← leadingCoeff] at h
        rw [hp_eq, map_add, map_mul, aeval_C, aeval_X, aeval_C] at hz
        have hz_eq : z = (-(p.coeff 0 / p.leadingCoeff) : ℝ) := by
          have h1 : (p.leadingCoeff : ℂ) * z = -(p.coeff 0 : ℂ) := eq_neg_of_add_eq_zero_left hz
          have hlc : (p.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_lead.ne'
          rw [mul_comm, ← eq_div_iff_mul_eq hlc] at h1
          rw [h1]; push_cast; ring
        rw [hz_eq, Complex.ofReal_re, neg_lt_zero]
        exact div_pos ha0 hp_lead
    · have h_routh := routhReduce_hurwitz_iff (by omega : 2 ≤ p.natDegree) hp_lead
      rw [h_routh]
      have h_det1 : hurwitzDet p 1 = p.coeff (p.natDegree - 1) := hurwitzDet_one (by omega)
      constructor
      · rintro ⟨ha1, hq⟩ k hk
        have hq_deg : (routhReduce p).natDegree = n - 1 := by
          rw [routhReduce_natDegree (by omega) ha1.ne', hn]
        have hq_lead : 0 < (routhReduce p).leadingCoeff := by
          rw [leadingCoeff, routhReduce_natDegree (by omega) ha1.ne', routhReduce_coeff]
          have : (p.natDegree - (p.natDegree - 1)) % 2 ≠ 0 := by omega
          simpa [this] using ha1
        have h_ih := (ih (n - 1) (by omega) (by omega) (routhReduce p) hq_deg hq_lead).mp hq
        simp only [Set.mem_Icc] at hk
        rcases eq_or_lt_of_le hk.1 with rfl | hk2
        · rwa [h_det1]
        · rw [show k = (k - 1) + 1 by omega, hurwitzDet_routhReduce (by omega) ha1.ne']
          exact mul_pos ha1 (h_ih (k - 1) ⟨by omega, by omega⟩)
      · intro h_pos
        have ha1 : 0 < p.coeff (p.natDegree - 1) := by
          rw [← h_det1]; exact h_pos 1 ⟨le_refl _, by omega⟩
        refine ⟨ha1, ?_⟩
        have hq_deg : (routhReduce p).natDegree = n - 1 := by
          rw [routhReduce_natDegree (by omega) ha1.ne', hn]
        have hq_lead : 0 < (routhReduce p).leadingCoeff := by
          rw [leadingCoeff, routhReduce_natDegree (by omega) ha1.ne', routhReduce_coeff]
          have : (p.natDegree - (p.natDegree - 1)) % 2 ≠ 0 := by omega
          simpa [this] using ha1
        refine (ih (n - 1) (by omega) (by omega) (routhReduce p) hq_deg hq_lead).mpr fun k hk => ?_
        simp only [Set.mem_Icc] at hk
        have h_det_k1 := h_pos (k + 1) ⟨by omega, by omega⟩
        rw [hurwitzDet_routhReduce (by omega) ha1.ne'] at h_det_k1
        exact pos_of_mul_pos_right h_det_k1 ha1.le

/-- **Routh-Hurwitz criterion for degree 2**: `a₂ X² + a₁ X + a₀` with `a₂ > 0`
is Hurwitz stable if and only if `a₁ > 0` and `a₀ > 0`. -/
theorem routh_hurwitz_deg2 {p : Polynomial ℝ} (hdeg : p.natDegree = 2)
    (hp_lead : 0 < p.leadingCoeff) :
    IsHurwitz p ↔ 0 < p.coeff 1 ∧ 0 < p.coeff 0 := by
  rw [routh_hurwitz_criterion (by omega) hp_lead]
  have h1 : hurwitzDet p 1 = p.coeff 1 := by rw [hurwitzDet_one (by omega), hdeg]
  have h2 : hurwitzDet p 2 = p.coeff 1 * p.coeff 0 := by
    unfold hurwitzDet
    rw [Matrix.det_fin_two]
    simp [hurwitzMatrix, hdeg]
  constructor
  · intro h
    have hd1 : 0 < p.coeff 1 := h1 ▸ h 1 ⟨by omega, by omega⟩
    have hd2 : 0 < p.coeff 1 * p.coeff 0 := h2 ▸ h 2 ⟨by omega, by omega⟩
    exact ⟨hd1, pos_of_mul_pos_right hd2 hd1.le⟩
  · rintro ⟨ha1, ha0⟩ k hk
    simp only [Set.mem_Icc, hdeg] at hk
    rcases hk with ⟨hk1, hk2⟩
    interval_cases k
    · rwa [h1]
    · rw [h2]; exact mul_pos ha1 ha0

/-- **Routh-Hurwitz criterion for degree 3**: `a₃ X³ + a₂ X² + a₁ X + a₀` with `a₃ > 0`
is Hurwitz stable if and only if `a₂ > 0`, `a₀ > 0`, and `a₃ * a₀ < a₂ * a₁`. -/
theorem routh_hurwitz_deg3 {p : Polynomial ℝ} (hdeg : p.natDegree = 3)
    (hp_lead : 0 < p.leadingCoeff) :
    IsHurwitz p ↔ 0 < p.coeff 2 ∧ 0 < p.coeff 0 ∧ p.coeff 3 * p.coeff 0 < p.coeff 2 * p.coeff 1 := by
  rw [routh_hurwitz_criterion (by omega) hp_lead]
  have h1 : hurwitzDet p 1 = p.coeff 2 := by rw [hurwitzDet_one (by omega), hdeg]
  have h2 : hurwitzDet p 2 = p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0 := by
    unfold hurwitzDet
    rw [Matrix.det_fin_two]
    simp [hurwitzMatrix, hdeg]
    ring
  have h3 : hurwitzDet p 3 = p.coeff 0 * (p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0) := by
    unfold hurwitzDet
    rw [Matrix.det_fin_three]
    simp [hurwitzMatrix, hdeg]
    ring
  constructor
  · intro h
    have hd1 : 0 < p.coeff 2 := h1 ▸ h 1 ⟨by omega, by omega⟩
    have hd2 : 0 < p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0 := h2 ▸ h 2 ⟨by omega, by omega⟩
    have hd3 : 0 < p.coeff 0 * (p.coeff 2 * p.coeff 1 - p.coeff 3 * p.coeff 0) := h3 ▸ h 3 ⟨by omega, by omega⟩
    exact ⟨hd1, pos_of_mul_pos_left hd3 hd2.le, sub_pos.mp hd2⟩
  · rintro ⟨ha2, ha0, h_ineq⟩ k hk
    simp only [Set.mem_Icc, hdeg] at hk
    rcases hk with ⟨hk1, hk2⟩
    interval_cases k
    · rwa [h1]
    · rw [h2]; exact sub_pos.mpr h_ineq
    · rw [h3]; exact mul_pos ha0 (sub_pos.mpr h_ineq)

/-- **Routh-Hurwitz criterion for degree 4**: `a₄ X⁴ + a₃ X³ + a₂ X² + a₁ X + a₀` with `a₄ > 0`
is Hurwitz stable if and only if `a₃ > 0`, `a₀ > 0`, `a₃ a₂ - a₄ a₁ > 0`, and
`(a₃ a₂ - a₄ a₁) a₁ - a₃² a₀ > 0`. -/
theorem routh_hurwitz_deg4 {p : Polynomial ℝ} (hdeg : p.natDegree = 4)
    (hp_lead : 0 < p.leadingCoeff) :
    IsHurwitz p ↔ 0 < p.coeff 3 ∧ 0 < p.coeff 0 ∧
      0 < p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1 ∧
      0 < (p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1) * p.coeff 1 - p.coeff 3 ^ 2 * p.coeff 0 := by
  rw [routh_hurwitz_criterion (by omega) hp_lead]
  have h1 : hurwitzDet p 1 = p.coeff 3 := by rw [hurwitzDet_one (by omega), hdeg]
  have h2 : hurwitzDet p 2 = p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1 := by
    unfold hurwitzDet
    rw [Matrix.det_fin_two]
    simp [hurwitzMatrix, hdeg]
    ring
  have h3 : hurwitzDet p 3 = (p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1) * p.coeff 1 -
      p.coeff 3 ^ 2 * p.coeff 0 := by
    unfold hurwitzDet
    rw [Matrix.det_fin_three]
    simp [hurwitzMatrix, hdeg]
    ring
  have h4 : hurwitzDet p 4 = p.coeff 0 *
      ((p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1) * p.coeff 1 - p.coeff 3 ^ 2 * p.coeff 0) := by
    by_cases ha3 : p.coeff 3 = 0
    · unfold hurwitzDet
      rw [Matrix.det_succ_row_zero]
      simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, hurwitzMatrix, hdeg, ha3, Fin.succAbove]
      ring
    · rw [hurwitzDet_routhReduce (by rw [hdeg]; omega) (by rw [hdeg]; exact ha3) 3]
      set q := routhReduce p
      have hq_deg : q.natDegree = 3 := by
        rw [routhReduce_natDegree (by rw [hdeg]; omega) (by rw [hdeg]; exact ha3), hdeg]
      have hq3 : q.coeff 3 = p.coeff 3 := by
        rw [show q = routhReduce p from rfl, routhReduce_coeff]; simp [hdeg]
      have hq2 : q.coeff 2 = p.coeff 2 - (p.leadingCoeff / p.coeff 3) * p.coeff 1 := by
        rw [show q = routhReduce p from rfl, routhReduce_coeff]; simp [hdeg]
      have hq1 : q.coeff 1 = p.coeff 1 := by
        rw [show q = routhReduce p from rfl, routhReduce_coeff]; simp [hdeg]
      have hq0 : q.coeff 0 = p.coeff 0 := by
        rw [show q = routhReduce p from rfl, routhReduce_coeff]; simp
      have h_det_q3 : hurwitzDet q 3 = q.coeff 0 * (q.coeff 2 * q.coeff 1 - q.coeff 3 * q.coeff 0) := by
        unfold hurwitzDet
        rw [Matrix.det_fin_three]
        simp [hurwitzMatrix, hq_deg]
        ring
      rw [h_det_q3, hq0, hq1, hq2, hq3, leadingCoeff, hdeg]
      field_simp
  constructor
  · intro h
    have hd1 : 0 < p.coeff 3 := h1 ▸ h 1 ⟨by omega, by omega⟩
    have hd2 : 0 < p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1 := h2 ▸ h 2 ⟨by omega, by omega⟩
    have hd3 : 0 < (p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1) * p.coeff 1 - p.coeff 3 ^ 2 * p.coeff 0 :=
      h3 ▸ h 3 ⟨by omega, by omega⟩
    have hd4 : 0 < p.coeff 0 *
        ((p.coeff 3 * p.coeff 2 - p.coeff 4 * p.coeff 1) * p.coeff 1 - p.coeff 3 ^ 2 * p.coeff 0) :=
      h4 ▸ h 4 ⟨by omega, by omega⟩
    exact ⟨hd1, pos_of_mul_pos_left hd4 hd3.le, hd2, hd3⟩
  · rintro ⟨ha3, ha0, hd2, hd3⟩ k hk
    simp only [Set.mem_Icc, hdeg] at hk
    rcases hk with ⟨hk1, hk2⟩
    interval_cases k
    · rwa [h1]
    · rwa [h2]
    · rwa [h3]
    · rw [h4]; exact mul_pos ha0 hd3

end RouthHurwitz
