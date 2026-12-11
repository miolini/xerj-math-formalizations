module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erdős–Anning theorem

This file proves the **Erdős–Anning theorem** (`Q3526982` in the Xerj Math observatory):
any infinite set of points in the Euclidean plane such that the distance between every pair of
points is an integer must be collinear.

* `ErdosAnning.collinear_of_infinite_nat_dist`: for `S : Set (EuclideanSpace ℝ (Fin 2))`, if `S`
  is infinite and every pairwise distance `dist p q` is a natural number, then `Collinear ℝ S`.
* `ErdosAnning.collinear_of_infinite_int_dist`: the equivalent statement with integer distances
  `∃ n : ℤ, dist p q = (n : ℝ)`.
* `ErdosAnning.collinear_complex_of_infinite_nat_dist`: the equivalent statement in `ℂ`.
-/

namespace ErdosAnning

section Private

private lemma dist_sq_eq_euclid2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.dist_eq]

private lemma finite_quadratic_roots {α β γ : ℝ} (h : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) :
    {r : ℝ | α * r ^ 2 + β * r + γ = 0}.Finite := by
  by_cases hα : α = 0
  · subst hα
    by_cases hβ : β = 0
    · subst hβ
      have hγ : γ ≠ 0 := by tauto
      have hemp : {r : ℝ | 0 * r ^ 2 + 0 * r + γ = 0} = ∅ := by
        ext r; simp [hγ]
      rw [hemp]
      exact Set.finite_empty
    · refine (Set.finite_singleton (-γ / β)).subset ?_
      intro r hr
      simp only [Set.mem_ofPred_eq, zero_mul, zero_add] at hr
      simp only [Set.mem_singleton_iff]
      field_simp [hβ]
      linarith
  · set D : ℝ := β ^ 2 - 4 * α * γ
    refine (Set.finite_singleton ((-β + Real.sqrt D) / (2 * α)) |>.union
      (Set.finite_singleton ((-β - Real.sqrt D) / (2 * α)))).subset ?_
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    have hsq : (2 * α * r + β) ^ 2 = D := by
      dsimp [D]
      linear_combination 4 * α * hr
    have hD : 0 ≤ D := hsq ▸ sq_nonneg _
    have hroot : (2 * α * r + β) ^ 2 = Real.sqrt D ^ 2 := by rw [hsq, Real.sq_sqrt hD]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot with h1 | h2
    · left
      simp only [Set.mem_singleton_iff]
      have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
      field_simp [h2α]
      linarith
    · right
      simp only [Set.mem_singleton_iff]
      have h2α : 2 * α ≠ 0 := mul_ne_zero two_ne_zero hα
      field_simp [h2α]
      linarith

private lemma finite_fiber_of_det_ne_zero
    {A B C : EuclideanSpace ℝ (Fin 2)}
    (hΔ : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0)
    (d₁ d₂ : ℤ) :
    {P : EuclideanSpace ℝ (Fin 2) |
        dist P A - dist P B = (d₁ : ℝ) ∧ dist P A - dist P C = (d₂ : ℝ)}.Finite := by
  set b₀ : ℝ := B 0 - A 0
  set b₁ : ℝ := B 1 - A 1
  set c₀ : ℝ := C 0 - A 0
  set c₁ : ℝ := C 1 - A 1
  set Δ : ℝ := b₀ * c₁ - b₁ * c₀
  set d₁' : ℝ := (d₁ : ℝ)
  set d₂' : ℝ := (d₂ : ℝ)
  set u₀ : ℝ := (d₁' * c₁ - d₂' * b₁) / Δ
  set u₁ : ℝ := (b₀ * d₂' - c₀ * d₁') / Δ
  set v₀ : ℝ := ((b₀ ^ 2 + b₁ ^ 2 - d₁' ^ 2) * c₁ - (c₀ ^ 2 + c₁ ^ 2 - d₂' ^ 2) * b₁) / (2 * Δ)
  set v₁ : ℝ := (b₀ * (c₀ ^ 2 + c₁ ^ 2 - d₂' ^ 2) - c₀ * (b₀ ^ 2 + b₁ ^ 2 - d₁' ^ 2)) / (2 * Δ)
  set α : ℝ := u₀ ^ 2 + u₁ ^ 2 - 1
  set β : ℝ := 2 * (u₀ * v₀ + u₁ * v₁)
  set γ : ℝ := v₀ ^ 2 + v₁ ^ 2
  have h2Δ : 2 * Δ ≠ 0 := mul_ne_zero two_ne_zero hΔ
  have hu_b : u₀ * b₀ + u₁ * b₁ = d₁' := by
    dsimp [u₀, u₁]; field_simp [hΔ]; dsimp [Δ]; ring
  have hu_c : u₀ * c₀ + u₁ * c₁ = d₂' := by
    dsimp [u₀, u₁]; field_simp [hΔ]; dsimp [Δ]; ring
  have hv_b : 2 * (v₀ * b₀ + v₁ * b₁) = b₀ ^ 2 + b₁ ^ 2 - d₁' ^ 2 := by
    dsimp [v₀, v₁]; field_simp [h2Δ]; dsimp [Δ]; ring
  have hv_c : 2 * (v₀ * c₀ + v₁ * c₁) = c₀ ^ 2 + c₁ ^ 2 - d₂' ^ 2 := by
    dsimp [v₀, v₁]; field_simp [h2Δ]; dsimp [Δ]; ring
  have hnondeg : α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨hα, _, hγ⟩
    have hv0 : v₀ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    have hv1 : v₁ = 0 := by nlinarith [sq_nonneg v₀, sq_nonneg v₁]
    have hdb : b₀ ^ 2 + b₁ ^ 2 = d₁' ^ 2 := by rw [hv0, hv1] at hv_b; linarith
    have hdc : c₀ ^ 2 + c₁ ^ 2 = d₂' ^ 2 := by rw [hv0, hv1] at hv_c; linarith
    have hu1 : u₀ ^ 2 + u₁ ^ 2 = 1 := by linarith
    have hlag_b : (u₀ * b₁ - u₁ * b₀) ^ 2 = 0 := by
      have hid : (u₀ * b₁ - u₁ * b₀) ^ 2 =
          (u₀ ^ 2 + u₁ ^ 2) * (b₀ ^ 2 + b₁ ^ 2) - (u₀ * b₀ + u₁ * b₁) ^ 2 := by ring
      rw [hid, hu1, hdb, hu_b, one_mul, sub_self]
    have hlag_c : (u₀ * c₁ - u₁ * c₀) ^ 2 = 0 := by
      have hid : (u₀ * c₁ - u₁ * c₀) ^ 2 =
          (u₀ ^ 2 + u₁ ^ 2) * (c₀ ^ 2 + c₁ ^ 2) - (u₀ * c₀ + u₁ * c₁) ^ 2 := by ring
      rw [hid, hu1, hdc, hu_c, one_mul, sub_self]
    have hcross_b : u₀ * b₁ - u₁ * b₀ = 0 := sq_eq_zero_iff.mp hlag_b
    have hcross_c : u₀ * c₁ - u₁ * c₀ = 0 := sq_eq_zero_iff.mp hlag_c
    have hu0Δ : u₀ * Δ = 0 := by
      dsimp [Δ]
      linear_combination b₀ * hcross_c - c₀ * hcross_b
    have hu1Δ : u₁ * Δ = 0 := by
      dsimp [Δ]
      linear_combination b₁ * hcross_c - c₁ * hcross_b
    have hu0 : u₀ = 0 := (mul_eq_zero.mp hu0Δ).resolve_right hΔ
    have hu1' : u₁ = 0 := (mul_eq_zero.mp hu1Δ).resolve_right hΔ
    rw [hu0, hu1'] at hu1
    norm_num at hu1
  have hroots : {r : ℝ | α * r ^ 2 + β * r + γ = 0}.Finite := finite_quadratic_roots hnondeg
  let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun r => WithLp.toLp 2 ![A 0 + u₀ * r + v₀, A 1 + u₁ * r + v₁]
  refine (hroots.image f).subset ?_
  intro P hP
  rcases hP with ⟨hd1, hd2⟩
  set r : ℝ := dist P A
  set x : ℝ := P 0 - A 0
  set y : ℝ := P 1 - A 1
  have hr2 : x ^ 2 + y ^ 2 = r ^ 2 := (dist_sq_eq_euclid2 P A).symm
  have hPB : dist P B = r - d₁' := by linarith
  have hPC : dist P C = r - d₂' := by linarith
  have hPB2 : (x - b₀) ^ 2 + (y - b₁) ^ 2 = (r - d₁') ^ 2 := by
    have := dist_sq_eq_euclid2 P B
    rw [hPB] at this
    have hx : P 0 - B 0 = x - b₀ := by dsimp [x, b₀]; ring
    have hy : P 1 - B 1 = y - b₁ := by dsimp [y, b₁]; ring
    rw [hx, hy] at this
    exact this.symm
  have hPC2 : (x - c₀) ^ 2 + (y - c₁) ^ 2 = (r - d₂') ^ 2 := by
    have := dist_sq_eq_euclid2 P C
    rw [hPC] at this
    have hx : P 0 - C 0 = x - c₀ := by dsimp [x, c₀]; ring
    have hy : P 1 - C 1 = y - c₁ := by dsimp [y, c₁]; ring
    rw [hx, hy] at this
    exact this.symm
  have hlinB : 2 * (x * b₀ + y * b₁) = 2 * d₁' * r + (b₀ ^ 2 + b₁ ^ 2 - d₁' ^ 2) := by
    linear_combination hr2 - hPB2
  have hlinC : 2 * (x * c₀ + y * c₁) = 2 * d₂' * r + (c₀ ^ 2 + c₁ ^ 2 - d₂' ^ 2) := by
    linear_combination hr2 - hPC2
  have hx_eq : x = u₀ * r + v₀ := by
    have hmul : 2 * Δ * x = 2 * Δ * (u₀ * r + v₀) := by
      have h1 : 2 * Δ * x = c₁ * (2 * (x * b₀ + y * b₁)) - b₁ * (2 * (x * c₀ + y * c₁)) := by
        dsimp [Δ]; ring
      rw [h1, hlinB, hlinC]
      dsimp [u₀, v₀]
      field_simp [hΔ, h2Δ]
      ring
    exact mul_left_cancel₀ h2Δ hmul
  have hy_eq : y = u₁ * r + v₁ := by
    have hmul : 2 * Δ * y = 2 * Δ * (u₁ * r + v₁) := by
      have h1 : 2 * Δ * y = b₀ * (2 * (x * c₀ + y * c₁)) - c₀ * (2 * (x * b₀ + y * b₁)) := by
        dsimp [Δ]; ring
      rw [h1, hlinB, hlinC]
      dsimp [u₁, v₁]
      field_simp [hΔ, h2Δ]
      ring
    exact mul_left_cancel₀ h2Δ hmul
  refine ⟨r, ?_, ?_⟩
  · simp only [Set.mem_ofPred_eq]
    have hquad : α * r ^ 2 + β * r + γ = (u₀ * r + v₀) ^ 2 + (u₁ * r + v₁) ^ 2 - r ^ 2 := by
      dsimp [α, β, γ]; ring
    rw [hquad, ← hx_eq, ← hy_eq, hr2, sub_self]
  · ext i
    fin_cases i
    · change A 0 + u₀ * r + v₀ = P 0
      dsimp [x] at hx_eq
      linarith
    · change A 1 + u₁ * r + v₁ = P 1
      dsimp [y] at hy_eq
      linarith

end Private

public section

/-- **Erdős–Anning theorem** (integer distance form): any infinite subset `S` of the Euclidean
plane `EuclideanSpace ℝ (Fin 2)` whose pairwise distances are integers is collinear. -/
theorem collinear_of_infinite_int_dist {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Infinite) (hint : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℤ, dist p q = (n : ℝ)) :
    Collinear ℝ S := by
  by_contra hncol
  obtain ⟨A, hA⟩ := hS.nonempty
  have hnot_all_A : ∃ B ∈ S, B ≠ A := by
    by_contra h
    push Not at h
    apply hncol
    rw [collinear_iff_of_mem hA]
    refine ⟨0, fun p hp => ⟨0, by simp [h p hp]⟩⟩
  obtain ⟨B, hB, hBA⟩ := hnot_all_A
  have hnot_line : ∃ C ∈ S, ∀ t : ℝ, C ≠ t • (B - A) + A := by
    by_contra h
    push Not at h
    apply hncol
    rw [collinear_iff_of_mem hA]
    exact ⟨B - A, fun p hp => h p hp⟩
  obtain ⟨C, hC, hCnot⟩ := hnot_line
  have hΔ : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := by
    intro h0
    have hBA' : B 0 - A 0 ≠ 0 ∨ B 1 - A 1 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hBA
      ext i
      fin_cases i
      · change B 0 = A 0; linarith [hboth.1]
      · change B 1 = A 1; linarith [hboth.2]
    rcases hBA' with hb0 | hb1
    · apply hCnot ((C 0 - A 0) / (B 0 - A 0))
      ext i
      fin_cases i
      · change C 0 = (C 0 - A 0) / (B 0 - A 0) * (B 0 - A 0) + A 0
        rw [div_mul_cancel₀ _ hb0]; ring
      · change C 1 = (C 0 - A 0) / (B 0 - A 0) * (B 1 - A 1) + A 1
        field_simp [hb0]
        linarith
    · apply hCnot ((C 1 - A 1) / (B 1 - A 1))
      ext i
      fin_cases i
      · change C 0 = (C 1 - A 1) / (B 1 - A 1) * (B 0 - A 0) + A 0
        field_simp [hb1]
        linarith
      · change C 1 = (C 1 - A 1) / (B 1 - A 1) * (B 1 - A 1) + A 1
        rw [div_mul_cancel₀ _ hb1]; ring
  set M₁ : ℤ := ⌈dist A B⌉
  set M₂ : ℤ := ⌈dist A C⌉
  let box : Set (ℤ × ℤ) := Set.Icc (-M₁) M₁ ×ˢ Set.Icc (-M₂) M₂
  have hbox_fin : box.Finite := (Set.finite_Icc (-M₁) M₁).prod (Set.finite_Icc (-M₂) M₂)
  have hS_sub :
      S ⊆ ⋃ p ∈ box,
        {P : EuclideanSpace ℝ (Fin 2) |
          dist P A - dist P B = (p.1 : ℝ) ∧ dist P A - dist P C = (p.2 : ℝ)} := by
    intro P hP
    obtain ⟨nA, hnA⟩ := hint P hP A hA
    obtain ⟨nB, hnB⟩ := hint P hP B hB
    obtain ⟨nC, hnC⟩ := hint P hP C hC
    refine Set.mem_biUnion (x := (nA - nB, nA - nC)) ?_ ?_
    · have h1 : |dist P A - dist P B| ≤ dist A B :=
        abs_le.mpr ⟨by linarith [dist_triangle P A B],
          by linarith [dist_triangle P B A, dist_comm B A]⟩
      have h2 : |dist P A - dist P C| ≤ dist A C :=
        abs_le.mpr ⟨by linarith [dist_triangle P A C],
          by linarith [dist_triangle P C A, dist_comm C A]⟩
      have hd1 : (nA - nB : ℤ) = dist P A - dist P B := by push_cast; rw [hnA, hnB]
      have hd2 : (nA - nC : ℤ) = dist P A - dist P C := by push_cast; rw [hnA, hnC]
      have hM1 : dist A B ≤ (M₁ : ℝ) := Int.le_ceil (dist A B)
      have hM2 : dist A C ≤ (M₂ : ℝ) := Int.le_ceil (dist A C)
      have h1' : |((nA - nB : ℤ) : ℝ)| ≤ (M₁ : ℝ) := by rw [hd1]; exact h1.trans hM1
      have h2' : |((nA - nC : ℤ) : ℝ)| ≤ (M₂ : ℝ) := by rw [hd2]; exact h2.trans hM2
      rw [abs_le] at h1' h2'
      refine ⟨⟨by exact_mod_cast h1'.1, by exact_mod_cast h1'.2⟩,
        ⟨by exact_mod_cast h2'.1, by exact_mod_cast h2'.2⟩⟩
    · simp only [Set.mem_ofPred_eq, Int.cast_sub, hnA, hnB, hnC, and_self]
  have hS_fin : S.Finite :=
    (hbox_fin.biUnion fun p _ => finite_fiber_of_det_ne_zero hΔ p.1 p.2).subset hS_sub
  exact hS hS_fin

/-- **Erdős–Anning theorem** (natural number distance form): any infinite subset `S` of the
Euclidean plane `EuclideanSpace ℝ (Fin 2)` whose pairwise distances are natural numbers is
collinear. -/
theorem collinear_of_infinite_nat_dist {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : S.Infinite) (hint : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℕ, dist p q = (n : ℝ)) :
    Collinear ℝ S :=
  collinear_of_infinite_int_dist hS fun p hp q hq =>
    let ⟨n, hn⟩ := hint p hp q hq
    ⟨(n : ℤ), by simpa using hn⟩

/-- **Erdős–Anning theorem** (complex plane form): any infinite subset `S : Set ℂ` whose pairwise
distances are natural numbers is collinear. -/
theorem collinear_complex_of_infinite_nat_dist {S : Set ℂ}
    (hS : S.Infinite) (hint : ∀ p ∈ S, ∀ q ∈ S, ∃ n : ℕ, dist p q = (n : ℝ)) :
    Collinear ℝ S := by
  let φ : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => WithLp.toLp 2 ![z.re, z.im]
  have hdist : ∀ z w : ℂ, dist (φ z) (φ w) = dist z w := by
    intro z w
    have hsq : dist (φ z) (φ w) ^ 2 = dist z w ^ 2 := by
      rw [dist_sq_eq_euclid2, Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
      simp [φ, sq]
    nlinarith [dist_nonneg (x := φ z) (y := φ w), dist_nonneg (x := z) (y := w)]
  have hinj : Function.Injective φ := fun z w h => by
    have : dist z w = 0 := by rw [← hdist, h, dist_self]
    exact dist_eq_zero.mp this
  have hφS_inf : (φ '' S).Infinite := hS.image hinj.injOn
  have hφS_dist : ∀ p ∈ φ '' S, ∀ q ∈ φ '' S, ∃ n : ℕ, dist p q = (n : ℝ) := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [hdist]
    exact hint z hz w hw
  have hcol := collinear_of_infinite_nat_dist hφS_inf hφS_dist
  obtain ⟨z₀, hz₀⟩ := hS.nonempty
  rw [collinear_iff_of_mem (Set.mem_image_of_mem φ hz₀)] at hcol
  rcases hcol with ⟨v, hv⟩
  rw [collinear_iff_of_mem hz₀]
  refine ⟨⟨v 0, v 1⟩, fun z hz => ?_⟩
  obtain ⟨r, hr⟩ := hv (φ z) (Set.mem_image_of_mem φ hz)
  refine ⟨r, ?_⟩
  apply Complex.ext
  · have h0 := congrFun (congrArg WithLp.ofLp hr) 0
    simpa [φ] using h0
  · have h1 := congrFun (congrArg WithLp.ofLp hr) 1
    simpa [φ] using h1

end

end ErdosAnning
