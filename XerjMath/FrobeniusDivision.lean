module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Frobenius's theorem on real division algebras

This file proves **Frobenius's theorem (1877)** (`Q1361031` in the Xerj Math observatory):
every finite-dimensional associative division algebra `D` over `ℝ` is isomorphic as an
`ℝ`-algebra to `ℝ`, `ℂ`, or the Hamilton quaternions `Quaternion ℝ`.

Main results:

* `FrobeniusDivision.frobenius_theorem`:
  `Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] Quaternion ℝ)`.
* `FrobeniusDivision.finrank_eq_one_two_or_four`:
  `Module.finrank ℝ D = 1 ∨ Module.finrank ℝ D = 2 ∨ Module.finrank ℝ D = 4`.
-/

namespace FrobeniusDivision

section Proof

variable {D : Type*} [DivisionRing D] [Algebra ℝ D]

/-- The set of pure imaginary elements of `D`: elements whose square is a non-positive real
multiple of `1`. -/
private def isPureImag (x : D) : Prop :=
  ∃ r : ℝ, r ≤ 0 ∧ x ^ 2 = algebraMap ℝ D r

private lemma algebraMap_inj : Function.Injective (algebraMap ℝ D) :=
  RingHom.injective (algebraMap ℝ D)

private lemma algebraMap_eq_smul_one (r : ℝ) : algebraMap ℝ D r = r • (1 : D) :=
  Algebra.algebraMap_eq_smul_one r

private lemma zero_isPureImag : isPureImag (0 : D) :=
  ⟨0, le_refl 0, by simp⟩

private lemma smul_isPureImag {x : D} (hx : isPureImag x) (c : ℝ) : isPureImag (c • x) := by
  obtain ⟨r, hr, hsq⟩ := hx
  refine ⟨c ^ 2 * r, by nlinarith [sq_nonneg c], ?_⟩
  rw [sq, smul_mul_smul_comm, ← sq x, hsq, ← sq c, algebraMap_eq_smul_one, smul_smul,
    ← algebraMap_eq_smul_one]

private lemma eq_zero_of_isPureImag_of_mem_real {x : D} (hx : isPureImag x)
    {a : ℝ} (ha : x = algebraMap ℝ D a) : x = 0 := by
  obtain ⟨r, hr, hsq⟩ := hx
  rw [ha, ← map_pow] at hsq
  have ha2 : a ^ 2 = r := algebraMap_inj hsq
  have ha0 : a = 0 := by nlinarith [sq_nonneg a]
  rw [ha, ha0, map_zero]

private lemma neg_of_sq_mem_real_of_not_mem_real {x : D}
    (hnot : ∀ a : ℝ, x ≠ algebraMap ℝ D a) {r : ℝ} (hsq : x ^ 2 = algebraMap ℝ D r) :
    r < 0 := by
  by_contra hge
  push Not at hge
  set s : ℝ := Real.sqrt r
  have hs2 : s ^ 2 = r := Real.sq_sqrt hge
  have hfac : (x - algebraMap ℝ D s) * (x + algebraMap ℝ D s) = 0 := by
    have hcomm : x * algebraMap ℝ D s = algebraMap ℝ D s * x := Algebra.commutes s x |>.symm
    calc (x - algebraMap ℝ D s) * (x + algebraMap ℝ D s)
        = x * x + x * algebraMap ℝ D s - algebraMap ℝ D s * x -
            algebraMap ℝ D s * algebraMap ℝ D s := by noncomm_ring
      _ = x ^ 2 - algebraMap ℝ D (s ^ 2) := by
            rw [hcomm, ← sq x, map_pow, sq (algebraMap ℝ D s)]; abel
      _ = 0 := by rw [hsq, hs2, sub_self]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact hnot s (sub_eq_zero.mp h1)
  · exact hnot (-s) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h2)

/-- Every element of a finite-dimensional real division algebra satisfies a monic polynomial
of degree 1 or 2 over `ℝ`, hence decomposes as `a • 1 + v` with `v` pure imaginary. -/
private lemma exists_real_add_pureImag [FiniteDimensional ℝ D] (x : D) :
    ∃ (a : ℝ) (v : D), isPureImag v ∧ x = algebraMap ℝ D a + v := by
  by_cases hmem : ∃ a : ℝ, x = algebraMap ℝ D a
  · obtain ⟨a, rfl⟩ := hmem
    exact ⟨a, 0, zero_isPureImag, by simp⟩
  · push Not at hmem
    have hint : IsIntegral ℝ x := Algebra.IsIntegral.isIntegral x
    have hirr : Irreducible (minpoly ℝ x) := minpoly.irreducible hint
    have hdeg : (minpoly ℝ x).natDegree ≤ 2 := hirr.natDegree_le_two
    have hdeg_pos : 0 < (minpoly ℝ x).natDegree := minpoly.natDegree_pos hint
    have hmonic : (minpoly ℝ x).Monic := minpoly.monic hint
    have haeval : Polynomial.aeval x (minpoly ℝ x) = 0 := minpoly.aeval ℝ x
    by_cases hd1 : (minpoly ℝ x).natDegree = 1
    · exfalso
      have hlin : minpoly ℝ x = Polynomial.X + Polynomial.C ((minpoly ℝ x).coeff 0) := by
        have h := Polynomial.eq_X_add_C_of_natDegree_le_one (p := minpoly ℝ x) (by omega)
        have hc1 : (minpoly ℝ x).coeff 1 = 1 := by
          have := hmonic.coeff_natDegree; rwa [hd1] at this
        rw [hc1, map_one, one_mul] at h
        exact h
      rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at haeval
      exact hmem (-((minpoly ℝ x).coeff 0)) (by rw [map_neg]; exact eq_neg_of_add_eq_zero_left haeval)
    · have hd2 : (minpoly ℝ x).natDegree = 2 := by omega
      set b : ℝ := (minpoly ℝ x).coeff 1
      set c : ℝ := (minpoly ℝ x).coeff 0
      have hpoly : minpoly ℝ x = Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c := by
        ext n
        rcases n with _ | _ | _ | n
        · simp [c]
        · simp [b]
        · have hc2 : (minpoly ℝ x).coeff 2 = 1 := by
            have := hmonic.coeff_natDegree; rwa [hd2] at this
          simp [hc2]
        · have hgt : (minpoly ℝ x).natDegree < n + 3 := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
      rw [hpoly, map_add, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        Polynomial.aeval_C] at haeval
      set a : ℝ := -(b / 2)
      set v : D := x - algebraMap ℝ D a
      have hv_not : ∀ t : ℝ, v ≠ algebraMap ℝ D t := by
        intro t ht
        exact hmem (a + t) (by rw [map_add]; exact eq_add_of_sub_eq' ht)
      have hv_sq : v ^ 2 = algebraMap ℝ D (b ^ 2 / 4 - c) := by
        have hcomm : x * algebraMap ℝ D a = algebraMap ℝ D a * x := (Algebra.commutes a x).symm
        have h2a : algebraMap ℝ D (2 * a) = -algebraMap ℝ D b := by
          rw [← map_neg]; congr 1; dsimp only [a]; ring
        have hmul2 : algebraMap ℝ D (2 * a) * x = algebraMap ℝ D a * x + algebraMap ℝ D a * x := by
          rw [show (2 : ℝ) * a = a + a by ring, map_add, add_mul]
        calc v ^ 2
            = (x - algebraMap ℝ D a) * (x - algebraMap ℝ D a) := sq v
          _ = x * x - x * algebraMap ℝ D a - algebraMap ℝ D a * x +
                algebraMap ℝ D a * algebraMap ℝ D a := by noncomm_ring
          _ = x ^ 2 - (algebraMap ℝ D a * x + algebraMap ℝ D a * x) +
                algebraMap ℝ D (a ^ 2) := by
                rw [hcomm, ← sq x, map_pow, sq (algebraMap ℝ D a)]; abel
          _ = x ^ 2 + algebraMap ℝ D b * x + algebraMap ℝ D (a ^ 2) := by
                rw [← hmul2, h2a, neg_mul, sub_neg_eq_add]
          _ = (x ^ 2 + algebraMap ℝ D b * x + algebraMap ℝ D c) +
                algebraMap ℝ D (a ^ 2 - c) := by rw [map_sub]; abel
          _ = algebraMap ℝ D (b ^ 2 / 4 - c) := by
                rw [haeval, zero_add]; congr 1; dsimp only [a]; ring
      have hr_neg : b ^ 2 / 4 - c < 0 := neg_of_sq_mem_real_of_not_mem_real hv_not hv_sq
      exact ⟨a, v, ⟨b ^ 2 / 4 - c, hr_neg.le, hv_sq⟩, by dsimp only [v]; abel⟩

/-- If `x, y` are pure imaginary and `ℝ`-linearly independent, then `1, x, y` are `ℝ`-linearly
independent. -/
private lemma linIndep_one_pureImag {x y : D} (hx : isPureImag x) (hy : isPureImag y)
    (hdep : ∀ c₁ c₂ : ℝ, c₁ • x + c₂ • y = 0 → c₁ = 0 ∧ c₂ = 0) :
    ∀ a b c : ℝ, algebraMap ℝ D a + b • x + c • y = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
  intro a b c heq
  by_cases ha : a = 0
  · rw [ha, map_zero, zero_add] at heq
    exact ⟨ha, hdep b c heq⟩
  · exfalso
    obtain ⟨rx, _, hrx⟩ := hx
    obtain ⟨ry, _, hry⟩ := hy
    have h1 : algebraMap ℝ D 1 = (-(b / a)) • x + (-(c / a)) • y := by
      have hscale : a⁻¹ • (algebraMap ℝ D a + b • x + c • y) = 0 := by rw [heq, smul_zero]
      rw [smul_add, smul_add, smul_smul, smul_smul, algebraMap_eq_smul_one, smul_smul,
        inv_mul_cancel₀ ha, one_smul] at hscale
      rw [map_one]
      have hne1 : -(b / a) = -(a⁻¹ * b) := by ring
      have hne2 : -(c / a) = -(a⁻¹ * c) := by ring
      rw [hne1, hne2, neg_smul, neg_smul]
      exact eq_add_of_sub_eq' (by rw [sub_neg_eq_add]; exact eq_neg_of_add_eq_zero_left hscale)
    set u : ℝ := -(b / a)
    set w : ℝ := -(c / a)
    have hux : u • x - 1 = (-w) • y := by
      rw [map_one] at h1
      rw [h1, neg_smul w]; abel
    have hsq := congrArg (fun z : D => z ^ 2) hux
    have hlhs : (u • x - 1) ^ 2 = algebraMap ℝ D (u ^ 2 * rx + 1) - (2 * u) • x := by
      rw [sq, sub_mul, mul_sub, mul_sub, mul_one, one_mul, one_mul,
        smul_mul_smul_comm, ← sq x, hrx, ← sq u, algebraMap_eq_smul_one, smul_smul,
        map_add, algebraMap_eq_smul_one, map_one,
        show (2 : ℝ) * u = u + u by ring, add_smul]
      abel
    have hrhs : ((-w) • y) ^ 2 = algebraMap ℝ D (w ^ 2 * ry) := by
      rw [sq, smul_mul_smul_comm, ← sq y, hry, algebraMap_eq_smul_one, smul_smul,
        algebraMap_eq_smul_one]
      congr 1; ring
    rw [hlhs, hrhs] at hsq
    have h2ux : (2 * u) • x = algebraMap ℝ D (u ^ 2 * rx + 1 - w ^ 2 * ry) := by
      rw [map_sub]
      exact eq_sub_of_add_eq (by rw [add_comm, ← hsq]; abel)
    have h2ux0 : (2 * u) • x = 0 :=
      eq_zero_of_isPureImag_of_mem_real (smul_isPureImag ⟨rx, by assumption, hrx⟩ (2 * u)) h2ux
    have hx_ne : x ≠ 0 := by
      intro hx0
      have := hdep 1 0 (by simp [hx0])
      norm_num at this
    have hu0 : u = 0 := by
      rcases smul_eq_zero.mp h2ux0 with h2u | hx0
      · linarith
      · exact absurd hx0 hx_ne
    rw [hu0, zero_smul, zero_add] at h1
    have hwy0 : w • y = 0 :=
      eq_zero_of_isPureImag_of_mem_real (smul_isPureImag ⟨ry, by assumption, hry⟩ w) h1.symm
    rw [hwy0, map_one] at h1
    exact one_ne_zero h1

/-- Palais's key lemma: the sum of two pure imaginary elements is pure imaginary! -/
private lemma add_isPureImag [FiniteDimensional ℝ D] {x y : D}
    (hx : isPureImag x) (hy : isPureImag y) : isPureImag (x + y) := by
  by_cases hdep : ∃ c₁ c₂ : ℝ, (c₁ ≠ 0 ∨ c₂ ≠ 0) ∧ c₁ • x + c₂ • y = 0
  · obtain ⟨c₁, c₂, hne, hsum⟩ := hdep
    rcases hne with hc1 | hc2
    · have hx_eq : x = (-(c₂ / c₁)) • y := by
        have h1 : c₁⁻¹ • (c₁ • x + c₂ • y) = 0 := by rw [hsum, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc1, one_smul] at h1
        have h2 : x = (-(c₁⁻¹ * c₂)) • y := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h1
        rw [h2]; congr 1; ring
      rw [hx_eq, show (-(c₂ / c₁)) • y + y = (-(c₂ / c₁) + 1) • y by rw [add_smul, one_smul]]
      exact smul_isPureImag hy _
    · have hy_eq : y = (-(c₁ / c₂)) • x := by
        have h1 : c₂⁻¹ • (c₁ • x + c₂ • y) = 0 := by rw [hsum, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc2, one_smul] at h1
        have h2 : y = (-(c₂⁻¹ * c₁)) • x := by
          rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h1
        rw [h2]; congr 1; ring
      rw [hy_eq, show x + (-(c₁ / c₂)) • x = (1 + -(c₁ / c₂)) • x by rw [add_smul, one_smul]]
      exact smul_isPureImag hx _
  · push Not at hdep
    have hind : ∀ c₁ c₂ : ℝ, c₁ • x + c₂ • y = 0 → c₁ = 0 ∧ c₂ = 0 := by
      intro c₁ c₂ hsum
      by_contra hc
      have : c₁ ≠ 0 ∨ c₂ ≠ 0 := by tauto
      exact hdep c₁ c₂ this hsum
    have ⟨rx, _, hrx⟩ := hx
    have ⟨ry, _, hry⟩ := hy
    obtain ⟨α, v, ⟨rv, hrv_le, hrv⟩, hxy_add⟩ := exists_real_add_pureImag (x + y)
    obtain ⟨β, w, ⟨rw_, _, hrw⟩, hxy_sub⟩ := exists_real_add_pureImag (x - y)
    have hsq_add : (x + y) ^ 2 = algebraMap ℝ D (rv - α ^ 2) + (2 * α) • (x + y) := by
      have hv_eq : v = (x + y) - algebraMap ℝ D α := eq_sub_of_add_eq' hxy_add.symm
      have hcomm : v * algebraMap ℝ D α = algebraMap ℝ D α * v := (Algebra.commutes α v).symm
      calc (x + y) ^ 2
          = (algebraMap ℝ D α + v) * (algebraMap ℝ D α + v) := by rw [hxy_add, sq]
        _ = algebraMap ℝ D α * algebraMap ℝ D α + algebraMap ℝ D α * v +
              v * algebraMap ℝ D α + v * v := by noncomm_ring
        _ = algebraMap ℝ D (α ^ 2) + (2 * α) • v + algebraMap ℝ D rv := by
              rw [hcomm, ← sq v, hrv, map_pow, sq (algebraMap ℝ D α),
                show (2 : ℝ) * α = α + α by ring, add_smul, algebraMap_eq_smul_one α]
              simp only [smul_mul_assoc, one_mul]; abel
        _ = algebraMap ℝ D (rv - α ^ 2) + (2 * α) • (x + y) := by
              rw [hv_eq, smul_sub, map_sub]
              simp only [algebraMap_eq_smul_one, smul_smul]
              rw [show (2 : ℝ) * α * α = α ^ 2 + α ^ 2 by ring, add_smul]
              abel
    have hsq_sub : (x - y) ^ 2 = algebraMap ℝ D (rw_ - β ^ 2) + (2 * β) • (x - y) := by
      have hw_eq : w = (x - y) - algebraMap ℝ D β := eq_sub_of_add_eq' hxy_sub.symm
      have hcomm : w * algebraMap ℝ D β = algebraMap ℝ D β * w := (Algebra.commutes β w).symm
      calc (x - y) ^ 2
          = (algebraMap ℝ D β + w) * (algebraMap ℝ D β + w) := by rw [hxy_sub, sq]
        _ = algebraMap ℝ D β * algebraMap ℝ D β + algebraMap ℝ D β * w +
              w * algebraMap ℝ D β + w * w := by noncomm_ring
        _ = algebraMap ℝ D (β ^ 2) + (2 * β) • w + algebraMap ℝ D rw_ := by
              rw [hcomm, ← sq w, hrw, map_pow, sq (algebraMap ℝ D β),
                show (2 : ℝ) * β = β + β by ring, add_smul, algebraMap_eq_smul_one β]
              simp only [smul_mul_assoc, one_mul]; abel
        _ = algebraMap ℝ D (rw_ - β ^ 2) + (2 * β) • (x - y) := by
              rw [hw_eq, smul_sub, map_sub]
              simp only [algebraMap_eq_smul_one, smul_smul]
              rw [show (2 : ℝ) * β * β = β ^ 2 + β ^ 2 by ring, add_smul]
              abel
    have hpar : (x + y) ^ 2 + (x - y) ^ 2 = algebraMap ℝ D (2 * rx + 2 * ry) := by
      calc (x + y) ^ 2 + (x - y) ^ 2
          = (x + y) * (x + y) + (x - y) * (x - y) := by rw [sq, sq]
        _ = (x * x + x * x) + (y * y + y * y) := by noncomm_ring
        _ = algebraMap ℝ D (2 * rx + 2 * ry) := by
              rw [← sq, ← sq, hrx, hry, map_add, map_mul, map_mul,
                show (2 : ℝ) = 1 + 1 by ring, map_add, map_one]; noncomm_ring
    have hlin : algebraMap ℝ D ((rv - α ^ 2) + (rw_ - β ^ 2) - (2 * rx + 2 * ry)) +
        (2 * α + 2 * β) • x + (2 * α - 2 * β) • y = 0 := by
      have h1 : algebraMap ℝ D (rv - α ^ 2) + (2 * α) • (x + y) +
          (algebraMap ℝ D (rw_ - β ^ 2) + (2 * β) • (x - y)) =
          algebraMap ℝ D (2 * rx + 2 * ry) := by rw [← hsq_add, ← hsq_sub, hpar]
      rw [map_sub, map_add, add_smul, sub_smul]
      rw [smul_add, smul_sub] at h1
      have h2 := sub_eq_zero.mpr h1
      rw [← h2]; abel
    have ⟨_, h2a, h2b⟩ := linIndep_one_pureImag hx hy hind _ _ _ hlin
    have hα0 : α = 0 := by linarith
    rw [hxy_add, hα0, map_zero, zero_add]
    exact ⟨rv, hrv_le, hrv⟩

/-- For any two pure imaginary elements `x, y`, their anticommutator `x * y + y * x` is a real
multiple of `1`. -/
private lemma exists_anticomm_real [FiniteDimensional ℝ D] {x y : D}
    (hx : isPureImag x) (hy : isPureImag y) :
    ∃ t : ℝ, x * y + y * x = algebraMap ℝ D (-2 * t) := by
  have ⟨rx, _, hrx⟩ := hx
  have ⟨ry, _, hry⟩ := hy
  obtain ⟨rxy, _, hrxy⟩ := add_isPureImag hx hy
  refine ⟨-(rxy - rx - ry) / 2, ?_⟩
  have h1 : x * y + y * x = (x + y) ^ 2 - x ^ 2 - y ^ 2 := by rw [sq, sq, sq]; noncomm_ring
  rw [h1, hrxy, hrx, hry, ← map_sub, ← map_sub]
  congr 1; ring

/-- The unique real inner product `B x y` of two pure imaginary elements, satisfying
`x * y + y * x = algebraMap ℝ D (-2 * B x y)`. -/
private noncomputable def pureInner [FiniteDimensional ℝ D] (x y : D) : ℝ :=
  by classical
  exact if h : isPureImag x ∧ isPureImag y then
    Classical.choose (exists_anticomm_real h.1 h.2)
  else 0

private lemma anticomm_eq_pureInner [FiniteDimensional ℝ D] {x y : D}
    (hx : isPureImag x) (hy : isPureImag y) :
    x * y + y * x = algebraMap ℝ D (-2 * pureInner x y) := by
  simp only [pureInner, hx, hy, and_self, ↓reduceDIte]
  exact Classical.choose_spec (exists_anticomm_real hx hy)

private lemma pureInner_self_eq [FiniteDimensional ℝ D] {x : D} (hx : isPureImag x) :
    x ^ 2 = algebraMap ℝ D (-(pureInner x x)) := by
  have h := anticomm_eq_pureInner hx hx
  have ⟨r, _, hr⟩ := hx
  rw [← sq x, hr] at h
  have h2 : algebraMap ℝ D (2 * r) = algebraMap ℝ D (-2 * pureInner x x) := by
    rw [show (2 : ℝ) * r = r + r by ring, map_add]; exact h
  have hr_eq : r = -(pureInner x x) := by
    have := algebraMap_inj h2; linarith
  rw [hr, hr_eq]

private lemma pureInner_self_pos [FiniteDimensional ℝ D] {x : D} (hx : isPureImag x)
    (hne : x ≠ 0) : 0 < pureInner x x := by
  have ⟨r, hr_le, hr⟩ := hx
  have h1 := pureInner_self_eq hx
  rw [hr] at h1
  have hr_eq : r = -(pureInner x x) := algebraMap_inj h1
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, map_zero, sq] at hr
    exact hne (mul_self_eq_zero.mp hr)
  have hr_lt : r < 0 := lt_of_le_of_ne hr_le hr_ne
  linarith

private lemma pureInner_sub_left [FiniteDimensional ℝ D] {x y z : D}
    (hx : isPureImag x) (hy : isPureImag y) (hz : isPureImag z) :
    pureInner (x - y) z = pureInner x z - pureInner y z := by
  have hny : isPureImag (-y) := by
    have := smul_isPureImag hy (-1); simpa using this
  have hxy : isPureImag (x - y) := by
    rw [sub_eq_add_neg]; exact add_isPureImag hx hny
  have h1 := anticomm_eq_pureInner hxy hz
  have h2 := anticomm_eq_pureInner hx hz
  have h3 := anticomm_eq_pureInner hy hz
  have hcomb : (x - y) * z + z * (x - y) = (x * z + z * x) - (y * z + z * y) := by noncomm_ring
  rw [h1, h2, h3, ← map_sub] at hcomb
  have := algebraMap_inj hcomb
  linarith

private lemma pureInner_smul_left [FiniteDimensional ℝ D] {x y : D}
    (hx : isPureImag x) (hy : isPureImag y) (c : ℝ) :
    pureInner (c • x) y = c * pureInner x y := by
  have hcx := smul_isPureImag hx c
  have h1 := anticomm_eq_pureInner hcx hy
  have h2 := anticomm_eq_pureInner hx hy
  have hcomb : (c • x) * y + y * (c • x) = c • (x * y + y * x) := by
    rw [smul_mul_assoc, mul_smul_comm, smul_add]
  rw [h1, h2, algebraMap_eq_smul_one (-2 * pureInner x y), smul_smul,
    ← algebraMap_eq_smul_one] at hcomb
  have := algebraMap_inj hcomb
  linarith

private lemma pureInner_comm [FiniteDimensional ℝ D] {x y : D}
    (hx : isPureImag x) (hy : isPureImag y) :
    pureInner x y = pureInner y x := by
  have h1 := anticomm_eq_pureInner hx hy
  have h2 := anticomm_eq_pureInner hy hx
  rw [add_comm] at h2
  rw [h1] at h2
  have := algebraMap_inj h2
  linarith

private lemma exists_unit_pureImag [FiniteDimensional ℝ D] {x : D}
    (hx : isPureImag x) (hne : x ≠ 0) :
    ∃ i : D, isPureImag i ∧ i ^ 2 = -1 ∧ ∃ c : ℝ, c ≠ 0 ∧ i = c • x := by
  have hpos : 0 < pureInner x x := pureInner_self_pos hx hne
  set c : ℝ := (Real.sqrt (pureInner x x))⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr hpos)
  refine ⟨c • x, smul_isPureImag hx c, ?_, c, hc_ne, rfl⟩
  rw [sq, smul_mul_smul_comm, ← sq x, pureInner_self_eq hx, algebraMap_eq_smul_one, smul_smul]
  have hval : c * c * -pureInner x x = -1 := by
    dsimp only [c]
    have hsq : Real.sqrt (pureInner x x) * Real.sqrt (pureInner x x) = pureInner x x :=
      Real.mul_self_sqrt hpos.le
    have hne' : Real.sqrt (pureInner x x) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
    field_simp [hne']
    linarith
  rw [hval, neg_smul, one_smul]

/-- Explicit `ℝ`-algebra isomorphism `ℝ ≃ₐ[ℝ] D` when `D` has no nonzero pure imaginary elements. -/
private noncomputable def algEquivReal [FiniteDimensional ℝ D]
    (h0 : ∀ v : D, isPureImag v → v = 0) : D ≃ₐ[ℝ] ℝ :=
  (AlgEquiv.ofBijective (Algebra.ofId ℝ D) ⟨algebraMap_inj, fun x => by
    obtain ⟨a, v, hv, rfl⟩ := exists_real_add_pureImag x
    exact ⟨a, by simp [h0 v hv]⟩⟩).symm

/-- Explicit `ℝ`-algebra isomorphism `ℂ ≃ₐ[ℝ] D` when `V` is 1-dimensional spanned by `i` (`i² = -1`). -/
private noncomputable def algEquivComplex [FiniteDimensional ℝ D] {i : D}
    (hi_pure : isPureImag i) (hi2 : i ^ 2 = -1)
    (hspan : ∀ v : D, isPureImag v → ∃ b : ℝ, v = b • i) : D ≃ₐ[ℝ] ℂ := by
  let φ : ℂ →ₐ[ℝ] D :=
    { toFun := fun z => algebraMap ℝ D z.re + z.im • i
      map_one' := by simp
      map_mul' := fun z w => by
        simp only [Complex.mul_re, Complex.mul_im]
        have hcomm : ∀ r : ℝ, i * algebraMap ℝ D r = algebraMap ℝ D r * i :=
          fun r => (Algebra.commutes r i).symm
        have hmul_smul : ∀ (a b : ℝ), algebraMap ℝ D a * (b • i) = (a * b) • i := fun a b => by
          rw [algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul]
        have hsmul_mul : ∀ (a b : ℝ), (a • i) * algebraMap ℝ D b = (a * b) • i := fun a b => by
          rw [algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one]
        calc algebraMap ℝ D (z.re * w.re - z.im * w.im) + (z.re * w.im + z.im * w.re) • i
            = algebraMap ℝ D (z.re * w.re) - algebraMap ℝ D (z.im * w.im) +
                (z.re * w.im) • i + (z.im * w.re) • i := by rw [map_sub, add_smul]; abel
          _ = algebraMap ℝ D z.re * algebraMap ℝ D w.re +
                algebraMap ℝ D z.re * (w.im • i) +
                (z.im • i) * algebraMap ℝ D w.re +
                (z.im • i) * (w.im • i) := by
                rw [map_mul, hmul_smul, hsmul_mul, smul_mul_smul_comm, ← sq i, hi2,
                  smul_neg, ← algebraMap_eq_smul_one]; abel
          _ = (algebraMap ℝ D z.re + z.im • i) * (algebraMap ℝ D w.re + w.im • i) := by
                simp only [add_mul, mul_add]; abel
      map_zero' := by simp
      map_add' := fun z w => by
        simp only [Complex.add_re, Complex.add_im, map_add, add_smul]; abel
      commutes' := fun r => by simp }
  have hbij : Function.Bijective φ := by
    constructor
    · intro z w hzw
      have hdiff : algebraMap ℝ D (z.re - w.re) + (z.im - w.im) • i = 0 := by
        simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hzw
        rw [map_sub, sub_smul]
        have hsub : (algebraMap ℝ D z.re + z.im • i) - (algebraMap ℝ D w.re + w.im • i) = 0 :=
          sub_eq_zero.mpr hzw
        rw [← hsub]; abel
      have him_eq : (z.im - w.im) • i = algebraMap ℝ D (-(z.re - w.re)) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_right hdiff
      have him0 : (z.im - w.im) • i = 0 :=
        eq_zero_of_isPureImag_of_mem_real (smul_isPureImag hi_pure _) him_eq
      have hi_ne : i ≠ 0 := by
        intro h0; rw [h0, sq, mul_zero] at hi2; exact one_ne_zero (neg_eq_zero.mp hi2.symm)
      have hz_im : z.im = w.im := sub_eq_zero.mp ((smul_eq_zero.mp him0).resolve_right hi_ne)
      rw [hz_im, sub_self, zero_smul, add_zero] at hdiff
      have hz_re : z.re = w.re := sub_eq_zero.mp (algebraMap_inj (by rw [hdiff, map_zero]))
      exact Complex.ext hz_re hz_im
    · intro x
      obtain ⟨a, v, hv, rfl⟩ := exists_real_add_pureImag x
      obtain ⟨b, rfl⟩ := hspan v hv
      exact ⟨⟨a, b⟩, rfl⟩
  exact (AlgEquiv.ofBijective φ hbij).symm

/-- Explicit `ℝ`-algebra isomorphism `Quaternion ℝ ≃ₐ[ℝ] D` when `V` is 3-dimensional with an
orthonormal quaternion basis `i, j, k = i * j`. -/
private noncomputable def algEquivQuaternion [FiniteDimensional ℝ D] {i j : D}
    (hi_pure : isPureImag i) (hj_pure : isPureImag j)
    (hi2 : i ^ 2 = -1) (hj2 : j ^ 2 = -1) (hij : i * j + j * i = 0) :
    D ≃ₐ[ℝ] Quaternion ℝ := by
  set k : D := i * j
  have hji : j * i = -k := eq_neg_of_add_eq_zero_right hij
  have hk2 : k ^ 2 = -1 := by
    calc k ^ 2 = i * (j * i) * j := by rw [sq]; dsimp only [k]; noncomm_ring
      _ = i * (-k) * j := by rw [hji]
      _ = -(i * i * (j * j)) := by dsimp only [k]; noncomm_ring
      _ = -1 := by rw [← sq, ← sq, hi2, hj2]; norm_num
  have hk_pure : isPureImag k := ⟨-1, by norm_num, by rw [hk2, map_neg, map_one]⟩
  have hik : i * k = -j := by
    calc i * k = (i * i) * j := by dsimp only [k]; rw [mul_assoc]
      _ = -j := by rw [← sq, hi2]; simp
  have hki : k * i = j := by
    calc k * i = i * (j * i) := by dsimp only [k]; rw [mul_assoc]
      _ = i * (-(i * j)) := by rw [hji]
      _ = -((i * i) * j) := by noncomm_ring
      _ = j := by rw [← sq, hi2]; simp
  have hjk : j * k = i := by
    calc j * k = (j * i) * j := by dsimp only [k]; rw [mul_assoc]
      _ = (-(i * j)) * j := by rw [hji]
      _ = -(i * (j * j)) := by noncomm_ring
      _ = i := by rw [← sq, hj2]; simp
  have hkj : k * j = -i := by
    calc k * j = i * (j * j) := by dsimp only [k]; rw [mul_assoc]
      _ = -i := by rw [← sq, hj2]; simp
  have hBi : pureInner i i = 1 := by
    have h := pureInner_self_eq hi_pure
    rw [hi2, ← map_one (algebraMap ℝ D), ← map_neg] at h
    have := algebraMap_inj h; linarith
  have hBj : pureInner j j = 1 := by
    have h := pureInner_self_eq hj_pure
    rw [hj2, ← map_one (algebraMap ℝ D), ← map_neg] at h
    have := algebraMap_inj h; linarith
  have hBk : pureInner k k = 1 := by
    have h := pureInner_self_eq hk_pure
    rw [hk2, ← map_one (algebraMap ℝ D), ← map_neg] at h
    have := algebraMap_inj h; linarith
  have hBij : pureInner i j = 0 := by
    have h := anticomm_eq_pureInner hi_pure hj_pure
    rw [hij, ← map_zero (algebraMap ℝ D)] at h
    have := algebraMap_inj h; linarith
  have hBik : pureInner i k = 0 := by
    have h := anticomm_eq_pureInner hi_pure hk_pure
    rw [hik, hki, neg_add_cancel, ← map_zero (algebraMap ℝ D)] at h
    have := algebraMap_inj h; linarith
  have hBjk : pureInner j k = 0 := by
    have h := anticomm_eq_pureInner hj_pure hk_pure
    rw [hjk, hkj, add_neg_cancel, ← map_zero (algebraMap ℝ D)] at h
    have := algebraMap_inj h; linarith
  have hk_ne : k ≠ 0 := by
    intro h0; rw [h0, sq, mul_zero] at hk2; exact one_ne_zero (neg_eq_zero.mp hk2.symm)
  -- Every pure imaginary element lies in `span {i, j, k}`!
  have hspan : ∀ v : D, isPureImag v →
      v = pureInner v i • i + pureInner v j • j + pureInner v k • k := by
    intro v hv
    set u : D := v - pureInner v i • i - pureInner v j • j - pureInner v k • k
    have hu_pure : isPureImag u := by
      have h1 : isPureImag (v - pureInner v i • i) := by
        rw [sub_eq_add_neg]; exact add_isPureImag hv (by simpa using smul_isPureImag hi_pure (-pureInner v i))
      have h2 : isPureImag (v - pureInner v i • i - pureInner v j • j) := by
        rw [sub_eq_add_neg]; exact add_isPureImag h1 (by simpa using smul_isPureImag hj_pure (-pureInner v j))
      rw [show u = (v - pureInner v i • i - pureInner v j • j) + (-pureInner v k) • k by
        dsimp only [u]; rw [neg_smul]; abel]
      exact add_isPureImag h2 (smul_isPureImag hk_pure _)
    have hBui : pureInner u i = 0 := by
      have h1 : isPureImag (v - pureInner v i • i) := by
        rw [sub_eq_add_neg]; exact add_isPureImag hv (by simpa using smul_isPureImag hi_pure (-pureInner v i))
      have h2 : isPureImag (v - pureInner v i • i - pureInner v j • j) := by
        rw [sub_eq_add_neg]; exact add_isPureImag h1 (by simpa using smul_isPureImag hj_pure (-pureInner v j))
      dsimp only [u]
      rw [pureInner_sub_left h2 (smul_isPureImag hk_pure _) hi_pure,
          pureInner_sub_left h1 (smul_isPureImag hj_pure _) hi_pure,
          pureInner_sub_left hv (smul_isPureImag hi_pure _) hi_pure,
          pureInner_smul_left hi_pure hi_pure, pureInner_smul_left hj_pure hi_pure,
          pureInner_smul_left hk_pure hi_pure,
          pureInner_comm hj_pure hi_pure, pureInner_comm hk_pure hi_pure,
          hBi, hBij, hBik]
      ring
    have hBuj : pureInner u j = 0 := by
      have h1 : isPureImag (v - pureInner v i • i) := by
        rw [sub_eq_add_neg]; exact add_isPureImag hv (by simpa using smul_isPureImag hi_pure (-pureInner v i))
      have h2 : isPureImag (v - pureInner v i • i - pureInner v j • j) := by
        rw [sub_eq_add_neg]; exact add_isPureImag h1 (by simpa using smul_isPureImag hj_pure (-pureInner v j))
      dsimp only [u]
      rw [pureInner_sub_left h2 (smul_isPureImag hk_pure _) hj_pure,
          pureInner_sub_left h1 (smul_isPureImag hj_pure _) hj_pure,
          pureInner_sub_left hv (smul_isPureImag hi_pure _) hj_pure,
          pureInner_smul_left hi_pure hj_pure, pureInner_smul_left hj_pure hj_pure,
          pureInner_smul_left hk_pure hj_pure,
          pureInner_comm hk_pure hj_pure,
          hBj, hBij, hBjk]
      ring
    have hBuk : pureInner u k = 0 := by
      have h1 : isPureImag (v - pureInner v i • i) := by
        rw [sub_eq_add_neg]; exact add_isPureImag hv (by simpa using smul_isPureImag hi_pure (-pureInner v i))
      have h2 : isPureImag (v - pureInner v i • i - pureInner v j • j) := by
        rw [sub_eq_add_neg]; exact add_isPureImag h1 (by simpa using smul_isPureImag hj_pure (-pureInner v j))
      dsimp only [u]
      rw [pureInner_sub_left h2 (smul_isPureImag hk_pure _) hk_pure,
          pureInner_sub_left h1 (smul_isPureImag hj_pure _) hk_pure,
          pureInner_sub_left hv (smul_isPureImag hi_pure _) hk_pure,
          pureInner_smul_left hi_pure hk_pure, pureInner_smul_left hj_pure hk_pure,
          pureInner_smul_left hk_pure hk_pure,
          hBk, hBik, hBjk]
      ring
    have hui : u * i = -(i * u) := by
      have h := anticomm_eq_pureInner hu_pure hi_pure
      rw [hBui, mul_zero, map_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have huj : u * j = -(j * u) := by
      have h := anticomm_eq_pureInner hu_pure hj_pure
      rw [hBuj, mul_zero, map_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have huk : u * k = -(k * u) := by
      have h := anticomm_eq_pureInner hu_pure hk_pure
      rw [hBuk, mul_zero, map_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    have huk' : u * k = k * u := by
      calc u * k = (u * i) * j := by dsimp only [k]; rw [mul_assoc]
        _ = -(i * (u * j)) := by rw [hui]; noncomm_ring
        _ = i * (j * u) := by rw [huj]; noncomm_ring
        _ = k * u := by dsimp only [k]; rw [mul_assoc]
    have h2ku : (2 : ℝ) • (k * u) = 0 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      have hneg : k * u = -(k * u) := huk'.symm.trans huk
      exact add_eq_zero_iff_eq_neg.mpr hneg
    have hku0 : k * u = 0 := (smul_eq_zero.mp h2ku).resolve_left (by norm_num)
    have hu0 : u = 0 := (mul_eq_zero.mp hku0).resolve_left hk_ne
    dsimp only [u] at hu0
    exact sub_eq_zero.mp (by rw [← hu0]; abel)
  -- Build the `ℝ`-algebra hom `Quaternion ℝ →ₐ[ℝ] D`
  let φ : Quaternion ℝ →ₐ[ℝ] D :=
    { toFun := fun q => algebraMap ℝ D q.re + q.imI • i + q.imJ • j + q.imK • k
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun p q => by
        rcases p with ⟨p0, p1, p2, p3⟩
        rcases q with ⟨q0, q1, q2, q3⟩
        simp only [QuaternionAlgebra.mk_add_mk, map_add, add_smul]
        abel
      commutes' := fun r => by simp
      map_mul' := fun p q => by
        simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul,
          QuaternionAlgebra.imJ_mul, QuaternionAlgebra.imK_mul]
        have hmul_smul : ∀ (a b : ℝ) (x : D), algebraMap ℝ D a * (b • x) = (a * b) • x :=
          fun a b x => by rw [algebraMap_eq_smul_one, smul_mul_smul_comm, one_mul]
        have hsmul_mul : ∀ (a b : ℝ) (x : D), (a • x) * algebraMap ℝ D b = (a * b) • x :=
          fun a b x => by rw [algebraMap_eq_smul_one, smul_mul_smul_comm, mul_one]
        have hii : i * i = -1 := by rw [← sq, hi2]
        have hjj : j * j = -1 := by rw [← sq, hj2]
        have hkk : k * k = -1 := by rw [← sq, hk2]
        have hij' : i * j = k := rfl
        have hR : (algebraMap ℝ D p.re + p.imI • i + p.imJ • j + p.imK • k) *
            (algebraMap ℝ D q.re + q.imI • i + q.imJ • j + q.imK • k) =
            algebraMap ℝ D (p.re * q.re) +
            (p.re * q.imI) • i + (p.re * q.imJ) • j + (p.re * q.imK) • k +
            (p.imI * q.re) • i + (p.imI * q.imI) • (-1 : D) + (p.imI * q.imJ) • k + (p.imI * q.imK) • (-j) +
            (p.imJ * q.re) • j + (p.imJ * q.imI) • (-k) + (p.imJ * q.imJ) • (-1 : D) + (p.imJ * q.imK) • i +
            (p.imK * q.re) • k + (p.imK * q.imI) • j + (p.imK * q.imJ) • (-i) + (p.imK * q.imK) • (-1 : D) := by
          simp only [add_mul, mul_add, ← map_mul, hmul_smul, hsmul_mul, smul_mul_smul_comm,
            hii, hjj, hkk, hij', hji, hik, hki, hjk, hkj]
          abel
        rw [hR]
        simp only [zero_mul, add_zero, neg_mul, one_mul, neg_neg, sub_neg_eq_add,
          map_sub, map_add, map_neg, add_smul, sub_smul, neg_smul, smul_neg, algebraMap_eq_smul_one]
        abel }
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have hdiff : algebraMap ℝ D (p.re - q.re) +
          ((p.imI - q.imI) • i + (p.imJ - q.imJ) • j + (p.imK - q.imK) • k) = 0 := by
        simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] at hpq
        rw [map_sub, sub_smul, sub_smul, sub_smul]
        have hsub : (algebraMap ℝ D p.re + p.imI • i + p.imJ • j + p.imK • k) -
            (algebraMap ℝ D q.re + q.imI • i + q.imJ • j + q.imK • k) = 0 :=
          sub_eq_zero.mpr hpq
        rw [← hsub]; abel
      set v : D := (p.imI - q.imI) • i + (p.imJ - q.imJ) • j + (p.imK - q.imK) • k
      have hv_pure : isPureImag v :=
        add_isPureImag (add_isPureImag (smul_isPureImag hi_pure _) (smul_isPureImag hj_pure _))
          (smul_isPureImag hk_pure _)
      have hv_eq : v = algebraMap ℝ D (-(p.re - q.re)) := by
        rw [map_neg]; exact eq_neg_of_add_eq_zero_right hdiff
      have hv0 : v = 0 := eq_zero_of_isPureImag_of_mem_real hv_pure hv_eq
      have hre : p.re = q.re := by
        rw [hv0, add_zero] at hdiff
        exact sub_eq_zero.mp (algebraMap_inj (by rw [hdiff, map_zero]))
      have hBvi : pureInner v i = p.imI - q.imI := by
        have h12 := add_isPureImag (smul_isPureImag hi_pure (p.imI - q.imI))
          (smul_isPureImag hj_pure (p.imJ - q.imJ))
        have hsub1 : ∀ {a b c : D}, isPureImag a → isPureImag b → isPureImag c →
            pureInner (a + b) c = pureInner a c + pureInner b c := by
          intro a b c ha hb hc
          have := pureInner_sub_left ha (by simpa using smul_isPureImag hb (-1)) hc
          have hnb : pureInner (-b) c = -pureInner b c := by
            have := pureInner_smul_left hb hc (-1); simpa using this
          rw [sub_neg_eq_add, hnb, sub_neg_eq_add] at this
          exact this
        dsimp only [v]
        rw [hsub1 h12 (smul_isPureImag hk_pure _) hi_pure,
            hsub1 (smul_isPureImag hi_pure _) (smul_isPureImag hj_pure _) hi_pure,
            pureInner_smul_left hi_pure hi_pure, pureInner_smul_left hj_pure hi_pure,
            pureInner_smul_left hk_pure hi_pure,
            pureInner_comm hj_pure hi_pure, pureInner_comm hk_pure hi_pure,
            hBi, hBij, hBik]
        ring
      have hBvj : pureInner v j = p.imJ - q.imJ := by
        have h12 := add_isPureImag (smul_isPureImag hi_pure (p.imI - q.imI))
          (smul_isPureImag hj_pure (p.imJ - q.imJ))
        have hsub1 : ∀ {a b c : D}, isPureImag a → isPureImag b → isPureImag c →
            pureInner (a + b) c = pureInner a c + pureInner b c := by
          intro a b c ha hb hc
          have := pureInner_sub_left ha (by simpa using smul_isPureImag hb (-1)) hc
          have hnb : pureInner (-b) c = -pureInner b c := by
            have := pureInner_smul_left hb hc (-1); simpa using this
          rw [sub_neg_eq_add, hnb, sub_neg_eq_add] at this
          exact this
        dsimp only [v]
        rw [hsub1 h12 (smul_isPureImag hk_pure _) hj_pure,
            hsub1 (smul_isPureImag hi_pure _) (smul_isPureImag hj_pure _) hj_pure,
            pureInner_smul_left hi_pure hj_pure, pureInner_smul_left hj_pure hj_pure,
            pureInner_smul_left hk_pure hj_pure,
            pureInner_comm hk_pure hj_pure,
            hBj, hBij, hBjk]
        ring
      have hBvk : pureInner v k = p.imK - q.imK := by
        have h12 := add_isPureImag (smul_isPureImag hi_pure (p.imI - q.imI))
          (smul_isPureImag hj_pure (p.imJ - q.imJ))
        have hsub1 : ∀ {a b c : D}, isPureImag a → isPureImag b → isPureImag c →
            pureInner (a + b) c = pureInner a c + pureInner b c := by
          intro a b c ha hb hc
          have := pureInner_sub_left ha (by simpa using smul_isPureImag hb (-1)) hc
          have hnb : pureInner (-b) c = -pureInner b c := by
            have := pureInner_smul_left hb hc (-1); simpa using this
          rw [sub_neg_eq_add, hnb, sub_neg_eq_add] at this
          exact this
        dsimp only [v]
        rw [hsub1 h12 (smul_isPureImag hk_pure _) hk_pure,
            hsub1 (smul_isPureImag hi_pure _) (smul_isPureImag hj_pure _) hk_pure,
            pureInner_smul_left hi_pure hk_pure, pureInner_smul_left hj_pure hk_pure,
            pureInner_smul_left hk_pure hk_pure,
            hBk, hBik, hBjk]
        ring
      have hB0 : ∀ x : D, isPureImag x → pureInner 0 x = 0 := by
        intro x hx
        have h := anticomm_eq_pureInner zero_isPureImag hx
        simp only [zero_mul, mul_zero, add_zero] at h
        have := algebraMap_inj (h.symm.trans (map_zero (algebraMap ℝ D)).symm)
        linarith
      rw [hv0, hB0 i hi_pure] at hBvi
      rw [hv0, hB0 j hj_pure] at hBvj
      rw [hv0, hB0 k hk_pure] at hBvk
      ext
      · exact hre
      · linarith
      · linarith
      · linarith
    · intro x
      obtain ⟨a, v, hv, rfl⟩ := exists_real_add_pureImag x
      refine ⟨⟨a, pureInner v i, pureInner v j, pureInner v k⟩, ?_⟩
      simp only [φ, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      conv_rhs => rw [hspan v hv]
      abel
  exact (AlgEquiv.ofBijective φ hbij).symm

public section

/-- **Frobenius's theorem (1877)**: every finite-dimensional associative real division algebra
`D` is isomorphic as an `ℝ`-algebra to `ℝ`, `ℂ`, or `Quaternion ℝ`. -/
theorem frobenius_theorem [FiniteDimensional ℝ D] :
    Nonempty (D ≃ₐ[ℝ] ℝ) ∨ Nonempty (D ≃ₐ[ℝ] ℂ) ∨ Nonempty (D ≃ₐ[ℝ] Quaternion ℝ) := by
  by_cases h0 : ∀ v : D, isPureImag v → v = 0
  · exact Or.inl ⟨algEquivReal h0⟩
  · push Not at h0
    obtain ⟨x, hx_pure, hx_ne⟩ := h0
    obtain ⟨i, hi_pure, hi2, _, _, _⟩ := exists_unit_pureImag hx_pure hx_ne
    by_cases h1 : ∀ v : D, isPureImag v → ∃ b : ℝ, v = b • i
    · exact Or.inr (Or.inl ⟨algEquivComplex hi_pure hi2 h1⟩)
    · push Not at h1
      obtain ⟨v, hv_pure, hv_not⟩ := h1
      set w : D := v - pureInner v i • i
      have hw_pure : isPureImag w := by
        rw [show w = v + (-pureInner v i) • i by dsimp only [w]; rw [neg_smul]; abel]
        exact add_isPureImag hv_pure (smul_isPureImag hi_pure _)
      have hw_ne : w ≠ 0 := by
        intro hw0
        exact hv_not (pureInner v i) (sub_eq_zero.mp hw0)
      have hBi : pureInner i i = 1 := by
        have h := pureInner_self_eq hi_pure
        rw [hi2, ← map_one (algebraMap ℝ D), ← map_neg] at h
        have := algebraMap_inj h; linarith
      have hBwi : pureInner w i = 0 := by
        dsimp only [w]
        rw [pureInner_sub_left hv_pure (smul_isPureImag hi_pure _) hi_pure,
            pureInner_smul_left hi_pure hi_pure, hBi]
        ring
      obtain ⟨j, hj_pure, hj2, c, _, hj_eq⟩ := exists_unit_pureImag hw_pure hw_ne
      have hij : i * j + j * i = 0 := by
        have hBj_i : pureInner j i = 0 := by
          rw [hj_eq, pureInner_smul_left hw_pure hi_pure, hBwi, mul_zero]
        have h := anticomm_eq_pureInner hi_pure hj_pure
        rw [pureInner_comm hi_pure hj_pure, hBj_i, mul_zero, map_zero] at h
        exact h
      exact Or.inr (Or.inr ⟨algEquivQuaternion hi_pure hj_pure hi2 hj2 hij⟩)

/-- **Dimension corollary of Frobenius's theorem**: the real dimension of any finite-dimensional
associative real division algebra is `1`, `2`, or `4`. -/
theorem finrank_eq_one_two_or_four [FiniteDimensional ℝ D] :
    Module.finrank ℝ D = 1 ∨ Module.finrank ℝ D = 2 ∨ Module.finrank ℝ D = 4 := by
  rcases frobenius_theorem (D := D) with h | h | h
  · obtain ⟨e⟩ := h
    left
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_self]
  · obtain ⟨e⟩ := h
    right; left
    rw [e.toLinearEquiv.finrank_eq, Complex.finrank_real_complex]
  · obtain ⟨e⟩ := h
    right; right
    rw [e.toLinearEquiv.finrank_eq]
    let qEquiv : Quaternion ℝ ≃ₗ[ℝ] (Fin 4 → ℝ) :=
      { toFun := fun q => ![q.re, q.imI, q.imJ, q.imK]
        invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
        left_inv := fun q => by ext <;> rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        map_add' := fun p q => by ext i; fin_cases i <;> rfl
        map_smul' := fun r q => by ext i; fin_cases i <;> rfl }
    rw [qEquiv.finrank_eq, Module.finrank_fin_fun]

end

end Proof

end FrobeniusDivision
