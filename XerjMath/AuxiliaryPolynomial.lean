module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

public section

namespace AuxiliaryPolynomial

open Polynomial

/-- **Siegel's lemma**: for any `m < n` and integer matrix `A : Fin m → Fin n → ℤ`
with `|A i j| ≤ B`, there exists a nonzero integer vector `x : Fin n → ℤ` in the
kernel of `A` with `|x j| ≤ ⌊(n * B) ^ (m / (n - m))⌋`. -/
theorem siegels_lemma {m n : ℕ} (hmn : m < n) (A : Fin m → Fin n → ℤ) (B : ℕ)
    (hB_pos : 0 < B) (hB : ∀ i j, |A i j| ≤ B) :
    ∃ x : Fin n → ℤ,
      x ≠ 0 ∧
      (∀ i : Fin m, ∑ j : Fin n, A i j * x j = 0) ∧
      ∀ j : Fin n, |x j| ≤
        (Nat.floor (((n : ℝ) * (B : ℝ)) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))) : ℤ) := by
  let H : ℕ := Nat.floor (((n : ℝ) * (B : ℝ)) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)))
  have hpow_lt : (n * B * H + 1) ^ m < (H + 1) ^ n := by
    have hM_pos : 0 < n * B := Nat.mul_pos (by omega) hB_pos
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < n - m)
    have hM_real : (0 : ℝ) < (n : ℝ) * (B : ℝ) := by
      exact_mod_cast hM_pos
    have hH_lt : ((n : ℝ) * (B : ℝ)) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ)) < (H : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hpow_real : (n : ℝ) ^ m * (B : ℝ) ^ m < ((H : ℝ) + 1) ^ (n - m) := by
      have h1 : (((n : ℝ) * (B : ℝ)) ^ ((m : ℝ) / ((n - m : ℕ) : ℝ))) ^ ((n - m : ℕ) : ℝ) <
          ((H : ℝ) + 1) ^ ((n - m : ℕ) : ℝ) :=
        Real.rpow_lt_rpow (by positivity) hH_lt hnm_pos
      rw [← Real.rpow_mul hM_real.le, div_mul_cancel₀ _ hnm_pos.ne'] at h1
      rw [Real.rpow_natCast, Real.rpow_natCast, mul_pow] at h1
      exact h1
    have hpow_nat : (n * B) ^ m < (H + 1) ^ (n - m) := by
      have hcast : (((n * B) ^ m : ℕ) : ℝ) < (((H + 1) ^ (n - m) : ℕ) : ℝ) := by
        push_cast
        rw [mul_pow]
        exact hpow_real
      exact_mod_cast hcast
    calc (n * B * H + 1) ^ m
        ≤ (n * B * (H + 1)) ^ m := by
          gcongr
          rw [mul_add, mul_one]
          omega
      _ = (n * B) ^ m * (H + 1) ^ m := mul_pow _ _ _
      _ < (H + 1) ^ (n - m) * (H + 1) ^ m := by
          gcongr
      _ = (H + 1) ^ n := by
          rw [← pow_add, Nat.sub_add_cancel hmn.le]
  let P : Fin m → ℕ := fun i => ∑ j : Fin n, (A i j).toNat
  let N : Fin m → ℕ := fun i => ∑ j : Fin n, (-A i j).toNat
  have hPN : ∀ i : Fin m, P i + N i ≤ n * B := by
    intro i
    calc P i + N i
        = ∑ j : Fin n, ((A i j).toNat + (-A i j).toNat) := by
          simp only [P, N, Finset.sum_add_distrib]
      _ = ∑ j : Fin n, (|A i j|).toNat := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          rcases le_or_gt 0 (A i j) with hge | hlt
          · rw [abs_of_nonneg hge]; omega
          · rw [abs_of_neg hlt]; omega
      _ ≤ ∑ _j : Fin n, B := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          rw [← Int.ofNat_le, Int.toNat_of_nonneg (abs_nonneg _)]
          exact hB i j
      _ = n * B := by simp
  let Box := Fin n → Fin (H + 1)
  let L : Box → Fin m → ℤ := fun x i => ∑ j : Fin n, A i j * (x j : ℤ)
  have hL_range : ∀ (x : Box) (i : Fin m),
      -(N i : ℤ) * (H : ℤ) ≤ L x i ∧ L x i ≤ (P i : ℤ) * (H : ℤ) := by
    intro x i
    have hterm_lo : ∀ j : Fin n, -((-A i j).toNat : ℤ) * (H : ℤ) ≤ A i j * (x j : ℤ) := by
      intro j
      have hx0 : (0 : ℤ) ≤ (x j : ℤ) := Int.natCast_nonneg _
      rcases le_or_gt 0 (A i j) with hge | hlt
      · have h1 : 0 ≤ A i j * (x j : ℤ) := mul_nonneg hge hx0
        have h2 : -((-A i j).toNat : ℤ) * (H : ℤ) ≤ 0 := by
          have : (-A i j).toNat = 0 := by omega
          simp [this]
        linarith
      · have hto : ((-A i j).toNat : ℤ) = -A i j := by omega
        have hxH : (x j : ℤ) ≤ (H : ℤ) := by
          exact_mod_cast Nat.le_of_lt_succ (x j).2
        rw [hto, neg_neg]
        nlinarith
    have hterm_hi : ∀ j : Fin n, A i j * (x j : ℤ) ≤ ((A i j).toNat : ℤ) * (H : ℤ) := by
      intro j
      have hx0 : (0 : ℤ) ≤ (x j : ℤ) := Int.natCast_nonneg _
      have hxH : (x j : ℤ) ≤ (H : ℤ) := by
        exact_mod_cast Nat.le_of_lt_succ (x j).2
      rcases le_or_gt 0 (A i j) with hge | hlt
      · have hto : ((A i j).toNat : ℤ) = A i j := by omega
        rw [hto]
        exact mul_le_mul_of_nonneg_left hxH hge
      · have h1 : A i j * (x j : ℤ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlt.le hx0
        have h2 : 0 ≤ ((A i j).toNat : ℤ) * (H : ℤ) := by positivity
        linarith
    constructor
    · calc -(N i : ℤ) * (H : ℤ)
          = ∑ j : Fin n, -((-A i j).toNat : ℤ) * (H : ℤ) := by
            simp only [N, Nat.cast_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
        _ ≤ ∑ j : Fin n, A i j * (x j : ℤ) := Finset.sum_le_sum (fun j _ => hterm_lo j)
    · calc ∑ j : Fin n, A i j * (x j : ℤ)
          ≤ ∑ j : Fin n, ((A i j).toNat : ℤ) * (H : ℤ) :=
            Finset.sum_le_sum (fun j _ => hterm_hi j)
        _ = (P i : ℤ) * (H : ℤ) := by
            simp only [P, Nat.cast_sum, Finset.sum_mul]
  let Target := Fin m → Fin (n * B * H + 1)
  let φ : Box → Target := fun x i =>
    Fin.mk ((L x i + (N i : ℤ) * (H : ℤ)).toNat) (by
      have hlo := (hL_range x i).1
      have hhi := (hL_range x i).2
      have hpn_mul : (P i : ℤ) * (H : ℤ) + (N i : ℤ) * (H : ℤ) ≤ ((n * B * H : ℕ) : ℤ) := by
        have hnat : (P i + N i) * H ≤ n * B * H := Nat.mul_le_mul_right H (hPN i)
        have hcast : ((P i + N i : ℕ) : ℤ) * (H : ℤ) ≤ ((n * B * H : ℕ) : ℤ) := by
          exact_mod_cast hnat
        rw [Nat.cast_add, add_mul] at hcast
        exact hcast
      omega)
  have hcard : Fintype.card Target < Fintype.card Box := by
    simp only [Target, Box, Fintype.card_fun, Fintype.card_fin]
    exact hpow_lt
  obtain ⟨x₁, x₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
  refine ⟨fun j => (x₁ j : ℤ) - (x₂ j : ℤ), ?_, ?_, ?_⟩
  · intro hzero
    apply hne
    ext j
    have hj := congr_fun hzero j
    simp only [Pi.zero_apply] at hj
    omega
  · intro i
    have hi : (φ x₁ i).1 = (φ x₂ i).1 := congr_arg (fun f => (f i).1) heq
    have hlo1 := (hL_range x₁ i).1
    have hlo2 := (hL_range x₂ i).1
    have hLeq : L x₁ i = L x₂ i := by
      dsimp only [φ] at hi
      have hi' : ((L x₁ i + (N i : ℤ) * (H : ℤ)).toNat : ℤ) =
          ((L x₂ i + (N i : ℤ) * (H : ℤ)).toNat : ℤ) := congr_arg (fun n : ℕ => (n : ℤ)) hi
      rw [neg_mul] at hlo1 hlo2
      rw [Int.toNat_of_nonneg (by linarith), Int.toNat_of_nonneg (by linarith)] at hi'
      linarith
    calc ∑ j : Fin n, A i j * ((x₁ j : ℤ) - (x₂ j : ℤ))
        = ∑ j : Fin n, (A i j * (x₁ j : ℤ) - A i j * (x₂ j : ℤ)) := by
          refine Finset.sum_congr rfl (fun j _ => mul_sub _ _ _)
      _ = L x₁ i - L x₂ i := by simp only [L, Finset.sum_sub_distrib]
      _ = 0 := sub_eq_zero.mpr hLeq
  · intro j
    have h1 : (0 : ℤ) ≤ (x₁ j : ℤ) ∧ (x₁ j : ℤ) ≤ H :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (x₁ j).2⟩
    have h2 : (0 : ℤ) ≤ (x₂ j : ℤ) ∧ (x₂ j : ℤ) ≤ H :=
      ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ (x₂ j).2⟩
    dsimp only
    rw [abs_le]
    constructor <;> omega

private lemma eval_hasseDeriv_of_sum {R : Type*} [CommRing R] (D s : ℕ)
    (c : Fin (D + 1) → R) (a : R) :
    (hasseDeriv s (∑ j : Fin (D + 1), C (c j) * X ^ (j : ℕ))).eval a =
      ∑ j : Fin (D + 1), c j * (Nat.choose j.1 s : R) * a ^ (j.1 - s) := by
  rw [map_sum, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [C_mul_X_pow_eq_monomial, hasseDeriv_monomial, eval_monomial]
  ring

private lemma X_sub_C_pow_dvd_of_hasseDeriv {R : Type*} [CommRing R] (r : ℕ) (a : R)
    (P : R[X]) (h : ∀ s < r, (hasseDeriv s P).eval a = 0) :
    (X - C a) ^ r ∣ P := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    have hroot : P.IsRoot a := by
      have := h 0 (Nat.zero_lt_succ r)
      rwa [hasseDeriv_zero'] at this
    obtain ⟨Q, rfl⟩ := dvd_iff_isRoot.mpr hroot
    rw [pow_succ']
    refine mul_dvd_mul_left (X - C a) (ih Q (fun s hs => ?_))
    have hs1 := h (s + 1) (Nat.succ_lt_succ hs)
    rw [hasseDeriv_mul, ← Polynomial.coe_evalRingHom, map_sum] at hs1
    simp only [Polynomial.coe_evalRingHom] at hs1
    have hsplit : ∑ x ∈ Finset.antidiagonal (s + 1),
        (hasseDeriv x.1 (X - C a)).eval a * (hasseDeriv x.2 Q).eval a =
        (hasseDeriv s Q).eval a := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hterm : ∀ k ∈ Finset.range (s + 2),
          (hasseDeriv k (X - C a)).eval a * (hasseDeriv (s + 1 - k) Q).eval a =
          if k = 1 then (hasseDeriv s Q).eval a else 0 := by
        intro k _
        rcases k with _ | _ | k
        · simp
        · simp [derivative_sub, derivative_X, derivative_C]
        · have hk2 : 1 < k + 2 := by omega
          have hk0 : 0 < k + 2 := by omega
          have hX : hasseDeriv (k + 1 + 1) (X : R[X]) = 0 := by
            rw [← monomial_one_one_eq_X, hasseDeriv_monomial, Nat.choose_eq_zero_of_lt hk2]
            simp
          have hC : hasseDeriv (k + 1 + 1) (C a) = 0 := hasseDeriv_C (k + 1 + 1) a hk0
          simp [map_sub, hX, hC]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Finset.mem_range]
    have h0 : ∑ x ∈ Finset.antidiagonal (s + 1),
        ((hasseDeriv x.1 (X - C a) * hasseDeriv x.2 Q)).eval a = 0 := hs1
    simp only [eval_mul] at h0
    rwa [hsplit] at h0

/-- **Auxiliary polynomial theorem**: given `k` integer points `α : Fin k → ℤ`,
multiplicity `r`, and degree bound `D` with `k * r ≤ D`, there exists a nonzero
polynomial `P : ℤ[X]` of degree `≤ D` vanishing to multiplicity `≥ r` at every `α i`
with explicit Siegel coefficient height bound. -/
theorem auxiliary_polynomial_exists {k r D : ℕ} (hk : k * r ≤ D) (α : Fin k → ℤ)
    (A : ℕ) (hA : ∀ i : Fin k, |α i| ≤ A) :
    ∃ P : ℤ[X],
      P ≠ 0 ∧
      P.natDegree ≤ D ∧
      (∀ i : Fin k, ∀ s < r, (hasseDeriv s P).eval (α i) = 0) ∧
      (∀ i : Fin k, (X - C (α i)) ^ r ∣ P) ∧
      ∀ j : ℕ, |P.coeff j| ≤
        (Nat.floor (((D + 1 : ℝ) * ((2 ^ D * (max A 1) ^ D : ℕ) : ℝ)) ^
          ((k * r : ℝ) / ((D + 1 - k * r : ℕ) : ℝ))) : ℤ) := by
  let m := k * r
  let n := D + 1
  have hmn : m < n := by omega
  let e : Fin k × Fin r ≃ Fin m := finProdFinEquiv
  let M : Fin m → Fin n → ℤ := fun p j =>
    let ⟨i, s⟩ := e.symm p
    (Nat.choose j.1 s.1 : ℤ) * (α i) ^ (j.1 - s.1)
  let B : ℕ := 2 ^ D * (max A 1) ^ D
  have hB : ∀ p j, |M p j| ≤ B := by
    intro p j
    dsimp only [M]
    rcases e.symm p with ⟨i, s⟩
    rw [abs_mul, Nat.abs_cast, abs_pow]
    have hch : Nat.choose j.1 s.1 ≤ 2 ^ D := by
      calc Nat.choose j.1 s.1
          ≤ ∑ t ∈ Finset.range (j.1 + 1), Nat.choose j.1 t := by
            by_cases hsj : s.1 ≤ j.1
            · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
                (Finset.mem_range.mpr (by omega))
            · rw [Nat.choose_eq_zero_of_lt (by omega)]
              exact Nat.zero_le _
        _ = 2 ^ j.1 := Nat.sum_range_choose j.1
        _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hα : |α i| ^ (j.1 - s.1) ≤ ((max A 1 : ℕ) : ℤ) ^ D := by
      have h1 : |α i| ≤ (max A 1 : ℕ) := by
        have := hA i
        omega
      have h2 : (1 : ℤ) ≤ (max A 1 : ℕ) := by omega
      calc |α i| ^ (j.1 - s.1)
          ≤ ((max A 1 : ℕ) : ℤ) ^ (j.1 - s.1) := by gcongr
        _ ≤ ((max A 1 : ℕ) : ℤ) ^ D := by
            gcongr
            omega
    calc (Nat.choose j.1 s.1 : ℤ) * |α i| ^ (j.1 - s.1)
        ≤ (2 ^ D : ℕ) * ((max A 1 : ℕ) : ℤ) ^ D := by gcongr
      _ = B := by push_cast [B]; rfl
  have hB_pos : 0 < B := by positivity
  obtain ⟨c, hc_ne, hc_ker, hc_bound⟩ := siegels_lemma hmn M B hB_pos hB
  let P : ℤ[X] := ∑ j : Fin (D + 1), C (c j) * X ^ (j : ℕ)
  have hP_coeff : ∀ j : ℕ, P.coeff j = if hj : j < D + 1 then c ⟨j, hj⟩ else 0 := by
    intro j
    dsimp only [P]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
    by_cases hj : j < D + 1
    · simp only [hj, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨j, hj⟩]
      · simp
      · intro b _ hb
        split_ifs with hbj
        · exact absurd (Fin.ext hbj.symm) hb
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hj, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun b _ => ?_)
      split_ifs with hbj
      · omega
      · rfl
  refine ⟨P, ?_, ?_, ?_, ?_, ?_⟩
  · intro hP0
    apply hc_ne
    ext j
    have h0 := congr_arg (fun Q : ℤ[X] => Q.coeff j.1) hP0
    rw [hP_coeff j.1, coeff_zero] at h0
    split_ifs at h0
    · exact h0
    · exact absurd j.2 ‹_›
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hP_coeff j]
    simp [show ¬ (j < D + 1) by omega]
  · intro i s hs
    rw [eval_hasseDeriv_of_sum]
    have hker := hc_ker (e (i, ⟨s, hs⟩))
    convert hker using 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [M, Equiv.symm_apply_apply]
    ring
  · intro i
    refine X_sub_C_pow_dvd_of_hasseDeriv r (α i) P (fun s hs => ?_)
    rw [eval_hasseDeriv_of_sum]
    have hker := hc_ker (e (i, ⟨s, hs⟩))
    convert hker using 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [M, Equiv.symm_apply_apply]
    ring
  · intro j
    rw [hP_coeff j]
    split_ifs with hj
    · simpa only [m, n, B, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hc_bound ⟨j, hj⟩
    · simp

end AuxiliaryPolynomial

end
