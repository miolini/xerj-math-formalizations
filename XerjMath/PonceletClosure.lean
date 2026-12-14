module

public import Mathlib

/-!
# Poncelet's Closure Theorem

This file formalizes Poncelet's closure theorem (Poncelet's porism) in three complementary ways:

1. **Abelian-group involution porism (`involution_porism`)**: On any abelian group `A` (such as the
   incidence elliptic curve or circle group), two reflected involutions `σ₁(x) = c₁ - x` and
   `σ₂(x) = c₂ - x` compose to a translation `x ↦ (c₂ - c₁) + x`. Consequently, if
   `(σ₂ ∘ σ₁)^[n](x₀) = x₀` for a single starting point `x₀`, then `(σ₂ ∘ σ₁)^[n](x) = x` for
   all `x`.
2. **Poncelet's triangle theorem and Euler's formula (`euler_triangle_formula`, `poncelet_triangle`)**:
   In the Euclidean plane `ℂ`, if a nondegenerate triangle inscribed in `Sphere O R` has its sides
   consistently tangent to `Sphere I r` (with `dist O I < R`), then `dist O I ^ 2 = R * (R - 2 * r)`.
   Conversely, whenever `dist O I ^ 2 = R * (R - 2 * r)` with `0 < r`, every point `P₀ ∈ Sphere O R`
   is the vertex of a triangle inscribed in `Sphere O R` and circumscribed about `Sphere I r`.
3. **Poncelet's quadrilateral theorem and Fuss's formula (`poncelet_quadrilateral`)**:
   Whenever `(R ^ 2 - dist O I ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + dist O I ^ 2)` with `0 < r` and
   `dist O I < R`, every point `P₀ ∈ Sphere O R` is the vertex of a quadrilateral inscribed in
   `Sphere O R` and circumscribed about `Sphere I r`.
-/

@[expose] public section

namespace PonceletClosure

open EuclideanGeometry AffineSubspace
open scoped RealInnerProductSpace Real ComplexConjugate

/-! ### 1. Abelian-group involution porism -/

/-- The reflected involution `x ↦ c - x` on an additive commutative group. -/
def sigma {A : Type*} [AddCommGroup A] (c x : A) : A := c - x

lemma sigma_involutive {A : Type*} [AddCommGroup A] (c : A) :
    Function.Involutive (sigma c) := fun x => by
  simp [sigma]

lemma sigma_comp_sigma {A : Type*} [AddCommGroup A] (c₁ c₂ x : A) :
    (sigma c₂ ∘ sigma c₁) x = (c₂ - c₁) + x := by
  simp only [Function.comp_apply, sigma]
  abel

lemma sigma_comp_iterate {A : Type*} [AddCommGroup A] (c₁ c₂ : A) (n : ℕ) (x : A) :
    ((sigma c₂ ∘ sigma c₁)^[n]) x = n • (c₂ - c₁) + x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, sigma_comp_sigma, ih]
    rw [succ_nsmul]
    abel

/-- **Abelian-group involution porism**: If two reflected involutions `σ₁(x) = c₁ - x` and
`σ₂(x) = c₂ - x` on an additive commutative group satisfy `(σ₂ ∘ σ₁)^[n](x₀) = x₀` for one
starting point `x₀`, then `(σ₂ ∘ σ₁)^[n](x) = x` for every `x`. -/
theorem involution_porism {A : Type*} [AddCommGroup A] (c₁ c₂ : A) (n : ℕ)
    (h : ∃ x₀ : A, ((sigma c₂ ∘ sigma c₁)^[n]) x₀ = x₀) :
    ∀ x : A, ((sigma c₂ ∘ sigma c₁)^[n]) x = x := by
  obtain ⟨x₀, hx₀⟩ := h
  rw [sigma_comp_iterate] at hx₀
  have h0 : n • (c₂ - c₁) = 0 := add_eq_right.mp hx₀
  intro x
  rw [sigma_comp_iterate, h0, zero_add]

/-! ### 2. Chord tangency in `ℂ` -/

/-- A line `line[ℝ, P, Q]` (with `P ≠ Q`) is tangent to `⟨I, r⟩` (with `0 ≤ r`) if and only if
`(Im ((I - P) * conj (Q - P))) ^ 2 = r ^ 2 * ‖Q - P‖ ^ 2`. -/
lemma isTangent_chord_iff {I P Q : ℂ} {r : ℝ} (hr : 0 ≤ r) (hPQ : P ≠ Q) :
    Sphere.IsTangent ⟨I, r⟩ line[ℝ, P, Q] ↔
      ((I - P) * conj (Q - P)).im ^ 2 = r ^ 2 * ‖Q - P‖ ^ 2 := by
  have : Nonempty (line[ℝ, P, Q] : Set ℂ) := ⟨⟨P, left_mem_affineSpan_pair ℝ P Q⟩⟩
  rw [← Sphere.dist_orthogonalProjection_eq_radius_iff_isTangent]
  set L := line[ℝ, P, Q]
  set X : ℂ := ((orthogonalProjection L I : L) : ℂ)
  have hX_mem : X ∈ L := orthogonalProjection_mem I
  have hXP : X - P ∈ L.direction := vsub_mem_direction hX_mem (left_mem_affineSpan_pair ℝ P Q)
  have hdir : L.direction = ℝ ∙ (Q - P) := by
    rw [direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub]
  rw [hdir, Submodule.mem_span_singleton] at hXP
  obtain ⟨t, ht⟩ := hXP
  have hIX_orth : inner ℝ (I - X) (Q - P) = 0 := by
    have hq : Q - P ∈ L.direction := vsub_mem_direction
      (right_mem_affineSpan_pair ℝ P Q) (left_mem_affineSpan_pair ℝ P Q)
    have h1 := vsub_orthogonalProjection_mem_direction_orthogonal L I
    rw [Submodule.mem_orthogonal] at h1
    simpa [real_inner_comm] using h1 (Q - P) hq
  have hPQ_ne : Q - P ≠ 0 := sub_ne_zero.mpr hPQ.symm
  have hPQ_sq : 0 < ‖Q - P‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hPQ_ne)
  have ht_val : t = inner ℝ (I - P) (Q - P) / ‖Q - P‖ ^ 2 := by
    have h1 : I - P = (I - X) + (X - P) := by abel
    have h2 : inner ℝ (I - P) (Q - P) = inner ℝ (I - X) (Q - P) + inner ℝ (X - P) (Q - P) := by
      rw [h1, inner_add_left]
    rw [hIX_orth, zero_add, ← ht, inner_smul_left, real_inner_self_eq_norm_sq] at h2
    exact (eq_div_iff hPQ_sq.ne').mpr h2.symm
  have hdist_sq : dist I X ^ 2 = ((I - P) * conj (Q - P)).im ^ 2 / ‖Q - P‖ ^ 2 := by
    rw [dist_eq_norm, show I - X = (I - P) - (X - P) by abel, ← ht,
      norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, ht_val]
    have him : ((I - P) * conj (Q - P)).im ^ 2 =
        ‖I - P‖ ^ 2 * ‖Q - P‖ ^ 2 - inner ℝ (I - P) (Q - P) ^ 2 := by
      have hre : inner ℝ (I - P) (Q - P) = ((I - P) * conj (Q - P)).re := by
        rw [Complex.inner, mul_comm]
        simp [Complex.conj_re, Complex.conj_im]
        ring
      have hnorm : ‖(I - P) * conj (Q - P)‖ ^ 2 = ‖I - P‖ ^ 2 * ‖Q - P‖ ^ 2 := by
        rw [norm_mul, Complex.norm_conj, mul_pow]
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, ← hre] at hnorm
      linarith
    rw [him]
    field_simp
    ring
  rw [← sq_eq_sq₀ dist_nonneg hr, hdist_sq, div_eq_iff hPQ_sq.ne']

/-- Unit-circle tangency criterion: for `s, t : ℂ` with `‖s‖ = 1`, `‖t‖ = 1`, `s ^ 2 ≠ t ^ 2`,
the chord `s ^ 2` to `t ^ 2` is tangent to `⟨δ, ρ⟩` (with `0 ≤ ρ`) iff
`|((s ^ 2 - δ) * conj (s * t)).re| = ρ`. -/
lemma isTangent_unit_chord_iff {s t δ : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hs : ‖s‖ = 1) (ht : ‖t‖ = 1) (hne : s ^ 2 ≠ t ^ 2) :
    Sphere.IsTangent ⟨δ, ρ⟩ line[ℝ, s ^ 2, t ^ 2] ↔
      |((s ^ 2 - δ) * conj (s * t)).re| = ρ := by
  rw [isTangent_chord_iff hρ hne]
  have hs_mul : s * conj s = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hs, one_pow, Complex.ofReal_one]
  have ht_mul : t * conj t = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ht, one_pow, Complex.ofReal_one]
  have hst_norm : ‖s * t‖ = 1 := by rw [norm_mul, hs, ht, mul_one]
  have him : ((δ - s ^ 2) * conj (t ^ 2 - s ^ 2)).im ^ 2 =
      ((s ^ 2 - δ) * conj (s * t)).re ^ 2 * ‖t ^ 2 - s ^ 2‖ ^ 2 := by
    have hfac : t ^ 2 - s ^ 2 = (2 * Complex.I * ((t * conj s).im : ℂ)) * (s * t) := by
      have him_eq : (2 * Complex.I * ((t * conj s).im : ℂ)) = t * conj s - s * conj t := by
        have h1 : conj (t * conj s) = s * conj t := by simp [mul_comm]
        rw [← h1, Complex.sub_conj]
        push_cast
        ring
      rw [him_eq]
      calc t ^ 2 - s ^ 2
          = t ^ 2 * (s * conj s) - s ^ 2 * (t * conj t) := by rw [hs_mul, ht_mul, mul_one, mul_one]
        _ = (t * conj s - s * conj t) * (s * t) := by ring
    have hnorm_sq : ‖t ^ 2 - s ^ 2‖ ^ 2 = 4 * (t * conj s).im ^ 2 := by
      rw [hfac, norm_mul, hst_norm, mul_one, norm_mul, norm_mul, Complex.norm_real,
        Complex.norm_I, Complex.norm_ofNat, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hconj : conj (t ^ 2 - s ^ 2) =
        (-2 * Complex.I * ((t * conj s).im : ℂ)) * conj (s * t) := by
      rw [hfac, map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I,
        Complex.conj_ofNat]
      ring
    rw [hconj, ← mul_assoc, mul_comm (δ - s ^ 2), hnorm_sq]
    have hre : ((-2 : ℂ) * Complex.I * ((t * conj s).im : ℂ) *
        (δ - s ^ 2) * conj (s * t)).im =
        2 * (t * conj s).im * ((s ^ 2 - δ) * conj (s * t)).re := by
      simp [Complex.mul_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [hre]
    ring
  have hne' : ‖t ^ 2 - s ^ 2‖ ^ 2 ≠ 0 := by
    simp [sub_ne_zero.mpr hne.symm]
  rw [him, mul_comm _ (‖t ^ 2 - s ^ 2‖ ^ 2), mul_comm (ρ ^ 2), mul_right_inj' hne',
    ← sq_abs ((s ^ 2 - δ) * conj (s * t)).re, sq_eq_sq₀ (abs_nonneg _) hρ]

/-! ### 3. Poncelet's triangle theorem and Euler's formula (`n = 3`) -/

/-- Three distinct points on the unit circle cannot have equal inner products with a nonzero vector. -/
lemma circle_line_eq_zero {v u₁ u₂ u₃ : ℂ} {c : ℝ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1)
    (h₁₂ : u₁ ≠ u₂) (h₂₃ : u₂ ≠ u₃) (h₁₃ : u₁ ≠ u₃)
    (hc₁ : inner ℝ v u₁ = c) (hc₂ : inner ℝ v u₂ = c) (hc₃ : inner ℝ v u₃ = c) :
    v = 0 ∧ c = 0 := by
  have hv0 : v = 0 := by
    by_contra hv
    have horth : ∀ w : ℂ, inner ℝ v w = 0 → ∃ t : ℝ, w = t • (Complex.I * v) := by
      intro w hw
      have hre : (w * conj v).re = 0 := by
        rw [Complex.inner] at hw
        exact hw
      have hmul : w * conj v = ((w * conj v).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp [hre]
      refine ⟨(w * conj v).im / ‖v‖ ^ 2, ?_⟩
      have hv2 : v * conj v = (‖v‖ ^ 2 : ℝ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hvn : (‖v‖ ^ 2 : ℂ) ≠ 0 := by
        simp [hv]
      apply mul_right_cancel₀ (star_ne_zero.mpr hv)
      rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_pow]
      calc w * conj v
          = ((w * conj v).im : ℂ) * Complex.I := hmul
        _ = (((w * conj v).im : ℂ) / (‖v‖ : ℂ) ^ 2) * Complex.I * (v * conj v) := by
            rw [hv2, Complex.ofReal_pow]; field_simp
        _ = (((w * conj v).im : ℂ) / (‖v‖ : ℂ) ^ 2) * (Complex.I * v) * conj v := by ring
    have ho₂ : inner ℝ v (u₂ - u₁) = 0 := by rw [inner_sub_right, hc₂, hc₁, sub_self]
    have ho₃ : inner ℝ v (u₃ - u₁) = 0 := by rw [inner_sub_right, hc₃, hc₁, sub_self]
    obtain ⟨t₂, ht₂⟩ := horth (u₂ - u₁) ho₂
    obtain ⟨t₃, ht₃⟩ := horth (u₃ - u₁) ho₃
    have ht₂0 : t₂ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, sub_eq_zero] at ht₂
      exact h₁₂ ht₂.symm
    set t := t₃ / t₂
    have hu₃_eq : u₃ = u₁ + t • (u₂ - u₁) := by
      have : u₃ - u₁ = t • (u₂ - u₁) := by
        rw [ht₃, ht₂, smul_smul, div_mul_cancel₀ _ ht₂0]
      linear_combination this
    have h2 : 1 = 1 + 2 * inner ℝ u₁ (u₂ - u₁) + ‖u₂ - u₁‖ ^ 2 := by
      calc (1 : ℝ) = ‖u₂‖ ^ 2 := by rw [hu₂, one_pow]
        _ = ‖u₁ + (u₂ - u₁)‖ ^ 2 := by ring_nf
        _ = ‖u₁‖ ^ 2 + 2 * inner ℝ u₁ (u₂ - u₁) + ‖u₂ - u₁‖ ^ 2 := norm_add_sq_real _ _
        _ = 1 + 2 * inner ℝ u₁ (u₂ - u₁) + ‖u₂ - u₁‖ ^ 2 := by rw [hu₁, one_pow]
    have h3 : 1 = 1 + 2 * t * inner ℝ u₁ (u₂ - u₁) + t ^ 2 * ‖u₂ - u₁‖ ^ 2 := by
      calc (1 : ℝ) = ‖u₃‖ ^ 2 := by rw [hu₃, one_pow]
        _ = ‖u₁ + t • (u₂ - u₁)‖ ^ 2 := by rw [hu₃_eq]
        _ = ‖u₁‖ ^ 2 + 2 * inner ℝ u₁ (t • (u₂ - u₁)) + ‖t • (u₂ - u₁)‖ ^ 2 := norm_add_sq_real _ _
        _ = 1 + 2 * t * inner ℝ u₁ (u₂ - u₁) + t ^ 2 * ‖u₂ - u₁‖ ^ 2 := by
          rw [hu₁, one_pow, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
    have hd0 : ‖u₂ - u₁‖ ^ 2 ≠ 0 := by
      simp [sub_ne_zero.mpr h₁₂.symm]
    have ht_eq : t * (t - 1) * ‖u₂ - u₁‖ ^ 2 = 0 := by linear_combination -h3 + t * h2
    rcases mul_eq_zero.1 ht_eq with h | h
    · rcases mul_eq_zero.1 h with ht0 | h1
      · rw [ht0, zero_smul, add_zero] at hu₃_eq
        exact h₁₃ hu₃_eq.symm
      · have : t = 1 := sub_eq_zero.1 h1
        rw [this, one_smul, add_sub_cancel] at hu₃_eq
        exact h₂₃ hu₃_eq.symm
    · exact hd0 h
  refine ⟨hv0, ?_⟩
  rw [← hc₁, hv0, inner_zero_left]

/-- **Euler's triangle formula on the unit circle**: if `t₀, t₁, t₂` on the unit circle satisfy
`((t_k ^ 2 - δ) * conj (t_k * t_{k+1})).re = -ρ` for all three cyclic pairs, then
`δ = -(t₀ * t₁ + t₁ * t₂ + t₂ * t₀)` and `ρ = (1 - ‖δ‖ ^ 2) / 2`. -/
lemma euler_unit_triangle {t₀ t₁ t₂ δ : ℂ} {ρ : ℝ}
    (ht₀ : ‖t₀‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (h₀₁ : t₀ ^ 2 ≠ t₁ ^ 2) (h₁₂ : t₁ ^ 2 ≠ t₂ ^ 2) (h₂₀ : t₂ ^ 2 ≠ t₀ ^ 2)
    (he₀₁ : ((t₀ ^ 2 - δ) * conj (t₀ * t₁)).re = -ρ)
    (he₁₂ : ((t₁ ^ 2 - δ) * conj (t₁ * t₂)).re = -ρ)
    (he₂₀ : ((t₂ ^ 2 - δ) * conj (t₂ * t₀)).re = -ρ) :
    δ = -(t₀ * t₁ + t₁ * t₂ + t₂ * t₀) ∧ ρ = (1 - ‖δ‖ ^ 2) / 2 := by
  set δ₀ := -(t₀ * t₁ + t₁ * t₂ + t₂ * t₀)
  have hmul : ∀ z : ℂ, ‖z‖ = 1 → z * conj z = 1 := fun z hz => by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
  have hm₀ := hmul t₀ ht₀
  have hm₁ := hmul t₁ ht₁
  have hm₂ := hmul t₂ ht₂
  have hδ₀_norm : ‖δ₀‖ ^ 2 = 3 + 2 * ((t₀ * conj t₁).re + (t₁ * conj t₂).re + (t₂ * conj t₀).re) := by
    have hsq : (δ₀ * conj δ₀).re = 3 + 2 * ((t₀ * conj t₁).re + (t₁ * conj t₂).re + (t₂ * conj t₀).re) := by
      have hid : δ₀ * conj δ₀ = t₀ * conj t₀ * (t₁ * conj t₁) + t₁ * conj t₁ * (t₂ * conj t₂) +
          t₂ * conj t₂ * (t₀ * conj t₀) + (t₁ * conj t₁) * (t₀ * conj t₂ + conj t₀ * t₂) +
          (t₂ * conj t₂) * (t₁ * conj t₀ + conj t₁ * t₀) +
          (t₀ * conj t₀) * (t₂ * conj t₁ + conj t₂ * t₁) := by
        simp only [δ₀, map_neg, map_add, map_mul]
        ring
      rw [hid, hm₀, hm₁, hm₂]
      simp only [one_mul, Complex.add_re, Complex.one_re]
      have hc1 : (conj t₀ * t₂).re = (t₀ * conj t₂).re := by
        rw [← Complex.conj_re (conj t₀ * t₂), map_mul, RingHomCompTriple.comp_apply]; simp
      have hc2 : (conj t₁ * t₀).re = (t₁ * conj t₀).re := by
        rw [← Complex.conj_re (conj t₁ * t₀), map_mul]; simp [mul_comm]
      have hc3 : (conj t₂ * t₁).re = (t₂ * conj t₁).re := by
        rw [← Complex.conj_re (conj t₂ * t₁), map_mul]; simp [mul_comm]
      have hc4 : (t₀ * conj t₂).re = (t₂ * conj t₀).re := by
        rw [← Complex.conj_re (t₀ * conj t₂), map_mul]; simp [mul_comm]
      have hc5 : (t₁ * conj t₀).re = (t₀ * conj t₁).re := by
        rw [← Complex.conj_re (t₁ * conj t₀), map_mul]; simp [mul_comm]
      have hc6 : (t₂ * conj t₁).re = (t₁ * conj t₂).re := by
        rw [← Complex.conj_re (t₂ * conj t₁), map_mul]; simp [mul_comm]
      linarith
    rw [← Complex.normSq_eq_norm_sq]
    have hns : Complex.normSq δ₀ = (δ₀ * conj δ₀).re := by
      rw [Complex.mul_conj, Complex.ofReal_re]
    linarith
  set ρ₀ := (1 - ‖δ₀‖ ^ 2) / 2
  have hd₀₁ : ((t₀ ^ 2 - δ₀) * conj (t₀ * t₁)).re = -ρ₀ := by
    have h1 : (t₀ ^ 2 - δ₀) * conj (t₀ * t₁) =
        (t₀ * conj t₀) * (t₀ * conj t₁) + (t₀ * conj t₀) * (t₁ * conj t₁) +
        (t₁ * conj t₁) * (t₂ * conj t₀) + (t₀ * conj t₀) * (t₂ * conj t₁) := by
      simp only [δ₀, map_mul]; ring
    simp only [h1, hm₀, hm₁, one_mul, Complex.add_re, Complex.one_re]
    have h2 : (t₂ * conj t₁).re = (t₁ * conj t₂).re := by
      rw [← Complex.conj_re (t₂ * conj t₁), map_mul]; simp [mul_comm]
    dsimp only [ρ₀]; linarith
  have hd₁₂ : ((t₁ ^ 2 - δ₀) * conj (t₁ * t₂)).re = -ρ₀ := by
    have h1 : (t₁ ^ 2 - δ₀) * conj (t₁ * t₂) =
        (t₁ * conj t₁) * (t₁ * conj t₂) + (t₁ * conj t₁) * (t₂ * conj t₂) +
        (t₂ * conj t₂) * (t₀ * conj t₁) + (t₁ * conj t₁) * (t₀ * conj t₂) := by
      simp only [δ₀, map_mul]; ring
    simp only [h1, hm₁, hm₂, one_mul, Complex.add_re, Complex.one_re]
    have h2 : (t₀ * conj t₂).re = (t₂ * conj t₀).re := by
      rw [← Complex.conj_re (t₀ * conj t₂), map_mul]; simp [mul_comm]
    dsimp only [ρ₀]; linarith
  have hd₂₀ : ((t₂ ^ 2 - δ₀) * conj (t₂ * t₀)).re = -ρ₀ := by
    have h1 : (t₂ ^ 2 - δ₀) * conj (t₂ * t₀) =
        (t₂ * conj t₂) * (t₂ * conj t₀) + (t₂ * conj t₂) * (t₀ * conj t₀) +
        (t₀ * conj t₀) * (t₁ * conj t₂) + (t₂ * conj t₂) * (t₁ * conj t₀) := by
      simp only [δ₀, map_mul]; ring
    simp only [h1, hm₂, hm₀, one_mul, Complex.add_re, Complex.one_re]
    have h2 : (t₁ * conj t₀).re = (t₀ * conj t₁).re := by
      rw [← Complex.conj_re (t₁ * conj t₀), map_mul]; simp [mul_comm]
    dsimp only [ρ₀]; linarith
  have hinner : ∀ a b : ℂ, inner ℝ a b = (a * conj b).re := fun a b => by
    rw [Complex.inner, mul_comm]; simp [Complex.conj_re, Complex.conj_im]
  have hc₁ : inner ℝ (δ - δ₀) (t₀ * t₁) = ρ - ρ₀ := by
    rw [hinner, sub_mul]; simp only [Complex.sub_re]
    have h1 : (δ * conj (t₀ * t₁)).re = (t₀ ^ 2 * conj (t₀ * t₁)).re + ρ := by
      have := he₀₁; rw [sub_mul, Complex.sub_re] at this; linarith
    have h2 : (δ₀ * conj (t₀ * t₁)).re = (t₀ ^ 2 * conj (t₀ * t₁)).re + ρ₀ := by
      have := hd₀₁; rw [sub_mul, Complex.sub_re] at this; linarith
    linarith
  have hc₂ : inner ℝ (δ - δ₀) (t₁ * t₂) = ρ - ρ₀ := by
    rw [hinner, sub_mul]; simp only [Complex.sub_re]
    have h1 : (δ * conj (t₁ * t₂)).re = (t₁ ^ 2 * conj (t₁ * t₂)).re + ρ := by
      have := he₁₂; rw [sub_mul, Complex.sub_re] at this; linarith
    have h2 : (δ₀ * conj (t₁ * t₂)).re = (t₁ ^ 2 * conj (t₁ * t₂)).re + ρ₀ := by
      have := hd₁₂; rw [sub_mul, Complex.sub_re] at this; linarith
    linarith
  have hc₃ : inner ℝ (δ - δ₀) (t₂ * t₀) = ρ - ρ₀ := by
    rw [hinner, sub_mul]; simp only [Complex.sub_re]
    have h1 : (δ * conj (t₂ * t₀)).re = (t₂ ^ 2 * conj (t₂ * t₀)).re + ρ := by
      have := he₂₀; rw [sub_mul, Complex.sub_re] at this; linarith
    have h2 : (δ₀ * conj (t₂ * t₀)).re = (t₂ ^ 2 * conj (t₂ * t₀)).re + ρ₀ := by
      have := hd₂₀; rw [sub_mul, Complex.sub_re] at this; linarith
    linarith
  have hne₁ : t₀ * t₁ ≠ t₁ * t₂ := by
    intro h
    have ht02 : t₀ = t₂ := mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [ht₁]; norm_num))
      (by linear_combination h)
    exact h₂₀ (by rw [ht02])
  have hne₂ : t₁ * t₂ ≠ t₂ * t₀ := by
    intro h
    have ht10 : t₁ = t₀ := mul_right_cancel₀ (norm_ne_zero_iff.mp (by rw [ht₂]; norm_num))
      (by linear_combination h)
    exact h₀₁ (by rw [ht10])
  have hne₃ : t₀ * t₁ ≠ t₂ * t₀ := by
    intro h
    have ht12 : t₁ = t₂ := mul_left_cancel₀ (norm_ne_zero_iff.mp (by rw [ht₀]; norm_num))
      (by linear_combination h)
    exact h₁₂ (by rw [ht12])
  obtain ⟨hv0, hc0⟩ := circle_line_eq_zero (by rw [norm_mul, ht₀, ht₁, mul_one])
    (by rw [norm_mul, ht₁, ht₂, mul_one]) (by rw [norm_mul, ht₂, ht₀, mul_one])
    hne₁ hne₂ hne₃ hc₁ hc₂ hc₃
  have hδ : δ = δ₀ := sub_eq_zero.mp hv0
  have hρ : ρ = ρ₀ := sub_eq_zero.mp hc0
  exact ⟨hδ, by rw [hρ, hδ]⟩

/-- Scaling and translating preserves chord tangency in `ℂ`. -/
lemma isTangent_scale_add {O δ z₁ z₂ : ℂ} {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ) (hne : z₁ ≠ z₂)
    (htan : Sphere.IsTangent ⟨δ, ρ⟩ line[ℝ, z₁, z₂]) :
    Sphere.IsTangent ⟨O + R * δ, R * ρ⟩ line[ℝ, O + R * z₁, O + R * z₂] := by
  have hne' : O + R * z₁ ≠ O + R * z₂ := by
    intro h
    apply hne
    have h1 : (R : ℂ) * z₁ = (R : ℂ) * z₂ := add_left_cancel h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') h1
  rw [isTangent_chord_iff hρ hne] at htan
  rw [isTangent_chord_iff (mul_nonneg hR.le hρ) hne']
  have h1 : O + R * δ - (O + R * z₁) = (R : ℂ) * (δ - z₁) := by ring
  have h2 : O + R * z₂ - (O + R * z₁) = (R : ℂ) * (z₂ - z₁) := by ring
  rw [h1, h2, map_mul, Complex.conj_ofReal]
  have him : (((R : ℂ) * (δ - z₁)) * ((R : ℂ) * conj (z₂ - z₁))).im =
      R ^ 2 * ((δ - z₁) * conj (z₂ - z₁)).im := by
    rw [show (R : ℂ) * (δ - z₁) * ((R : ℂ) * conj (z₂ - z₁)) =
        ((R ^ 2 : ℝ) : ℂ) * ((δ - z₁) * conj (z₂ - z₁)) by push_cast; ring,
      Complex.im_ofReal_mul]
  rw [him, mul_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, mul_pow, htan]
  ring

/-- **Euler's triangle formula**: if three distinct points `P₀, P₁, P₂` on `Sphere O R` (`R > 0`)
are written as `P_k = O + R * t_k ^ 2` (`‖t_k‖ = 1`) and the three chords are consistently tangent
to `Sphere I r` (`((t_k ^ 2 - (I - O) / R) * conj (t_k * t_{k+1})).re = -(r / R)`), then
`dist O I ^ 2 = R * (R - 2 * r)`. -/
theorem euler_triangle_formula {O I : ℂ} {R r : ℝ} (hR : 0 < R)
    {t₀ t₁ t₂ : ℂ} (ht₀ : ‖t₀‖ = 1) (ht₁ : ‖t₁‖ = 1) (ht₂ : ‖t₂‖ = 1)
    (h₀₁ : t₀ ^ 2 ≠ t₁ ^ 2) (h₁₂ : t₁ ^ 2 ≠ t₂ ^ 2) (h₂₀ : t₂ ^ 2 ≠ t₀ ^ 2)
    (he₀₁ : ((t₀ ^ 2 - (I - O) / R) * conj (t₀ * t₁)).re = -(r / R))
    (he₁₂ : ((t₁ ^ 2 - (I - O) / R) * conj (t₁ * t₂)).re = -(r / R))
    (he₂₀ : ((t₂ ^ 2 - (I - O) / R) * conj (t₂ * t₀)).re = -(r / R)) :
    dist O I ^ 2 = R * (R - 2 * r) := by
  obtain ⟨_, hρ⟩ := euler_unit_triangle ht₀ ht₁ ht₂ h₀₁ h₁₂ h₂₀ he₀₁ he₁₂ he₂₀
  have hnorm : ‖(I - O) / R‖ = dist O I / R := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, dist_eq_norm, norm_sub_rev]
  rw [hnorm, div_pow] at hρ
  have hR0 : R ≠ 0 := hR.ne'
  field_simp at hρ ⊢
  linarith

/-- **Poncelet's triangle porism (`n = 3`)**: if `0 < R`, `0 < r`, and `dist O I ^ 2 = R * (R - 2 * r)`,
then for **every** starting point `P₀ ∈ Sphere O R`, there exist pairwise distinct `P₁, P₂ ∈ Sphere O R`
such that all three sides of `P₀ P₁ P₂` are tangent to `Sphere I r`. -/
theorem poncelet_triangle {O I : ℂ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hEuler : dist O I ^ 2 = R * (R - 2 * r)) {P₀ : ℂ} (hP₀ : P₀ ∈ Sphere.mk O R) :
    ∃ P₁ P₂ : ℂ, P₁ ∈ Sphere.mk O R ∧ P₂ ∈ Sphere.mk O R ∧
      P₀ ≠ P₁ ∧ P₁ ≠ P₂ ∧ P₂ ≠ P₀ ∧
      Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₀, P₁] ∧
      Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₁, P₂] ∧
      Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₂, P₀] := by
  set δ : ℂ := (I - O) / R
  set ρ : ℝ := r / R
  have hρ_pos : 0 < ρ := div_pos hr hR
  have hδ_sq : ‖δ‖ ^ 2 = 1 - 2 * ρ := by
    have hnorm : ‖δ‖ = dist O I / R := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, dist_eq_norm, norm_sub_rev]
    rw [hnorm, div_pow, hEuler]
    dsimp only [ρ]
    field_simp
  have hδ_lt : ‖δ‖ < 1 := by
    have h1 : ‖δ‖ ^ 2 < 1 := by linarith
    nlinarith [norm_nonneg δ]
  set z₀ : ℂ := (P₀ - O) / R
  have hz₀ : ‖z₀‖ = 1 := by
    rw [mem_sphere, dist_eq_norm] at hP₀
    rw [norm_div, hP₀, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, div_self hR.ne']
  set t₀ : ℂ := Complex.exp ((Complex.arg z₀ / 2 : ℝ) * Complex.I)
  have ht₀ : ‖t₀‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have ht₀_sq : t₀ ^ 2 = z₀ := by
    dsimp only [t₀]
    rw [← Complex.exp_natCast_mul]
    have h2 : ((2 : ℕ) : ℂ) * ((Complex.arg z₀ / 2 : ℝ) * Complex.I) = Complex.arg z₀ * Complex.I := by
      push_cast; ring
    rw [h2]
    simpa [hz₀] using Complex.norm_mul_exp_arg_mul_I z₀
  set δ' : ℂ := δ / t₀ ^ 2
  have hδ'_norm : ‖δ'‖ = ‖δ‖ := by
    rw [norm_div, norm_pow, ht₀, one_pow, div_one]
  have hδ'_lt : ‖δ'‖ < 1 := hδ'_norm ▸ hδ_lt
  set w : ℂ := 1 - δ'
  have hw_re : 0 < w.re := by
    have h1 : δ'.re ≤ ‖δ'‖ := Complex.re_le_norm δ'
    dsimp only [w]
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le hw_re (Complex.re_le_norm w)
  have hw_lt : ‖w‖ < 2 := by
    calc ‖1 - δ'‖ ≤ ‖(1 : ℂ)‖ + ‖δ'‖ := norm_sub_le _ _
      _ = 1 + ‖δ'‖ := by simp
      _ < 2 := by linarith
  set φ : ℝ := Complex.arg w
  set c : ℝ := ‖w‖ / 2 - w.re / ‖w‖
  have hc_lt : c < 1 := by
    have h1 : 0 < w.re / ‖w‖ := div_pos hw_re hw_pos
    dsimp only [c]
    linarith
  have hgt_c : -1 < c := by
    have h1 : w.re / ‖w‖ ≤ 1 := (div_le_one hw_pos).mpr (Complex.re_le_norm w)
    dsimp only [c]
    linarith
  set ψ : ℝ := Real.arccos c
  have hψ_pos : 0 < ψ := Real.arccos_pos.mpr hc_lt
  have hψ_lt : ψ < π := Real.arccos_lt_pi.mpr hgt_c
  have hcosψ : Real.cos ψ = c := Real.cos_arccos hgt_c.le hc_lt.le
  set u : ℂ := Complex.exp (((φ + ψ : ℝ) : ℂ) * Complex.I)
  set v : ℂ := Complex.exp (((φ - ψ : ℝ) : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hv : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hcosφ : Real.cos φ = w.re / ‖w‖ := by
    have := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I w)
    rw [Complex.exp_ofReal_mul_I] at this
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
      Complex.I_re, mul_zero, zero_mul, sub_zero, add_zero] at this
    exact (eq_div_iff hw_pos.ne').mpr (by linarith)
  have huv_prod : (1 + u) * (1 + v) = w := by
    have hhalf : ∀ θ : ℝ, 1 + Complex.exp ((θ : ℂ) * Complex.I) =
        Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) * (2 * Real.cos (θ / 2) : ℝ) := fun θ => by
      have h1 : Complex.exp (((θ : ℂ)) * Complex.I) =
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : (1 : ℂ) = Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; simp
      nth_rewrite 1 [h2]
      rw [h1, ← mul_add, Complex.exp_mul_I, Complex.exp_mul_I]
      simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
      push_cast; ring
    rw [hhalf (φ + ψ), hhalf (φ - ψ)]
    have hsum_exp : Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hcos_prod : 2 * Real.cos ((φ + ψ) / 2) * (2 * Real.cos ((φ - ψ) / 2)) =
        2 * (Real.cos φ + Real.cos ψ) := by
      have := Real.cos_add ((φ + ψ) / 2) ((φ - ψ) / 2)
      have := Real.cos_sub ((φ + ψ) / 2) ((φ - ψ) / 2)
      ring_nf at *
      linarith
    calc Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * Complex.I) * (2 * Real.cos ((φ + ψ) / 2) : ℝ) *
          (Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * Complex.I) * (2 * Real.cos ((φ - ψ) / 2) : ℝ))
        = (Complex.exp ((((φ + ψ) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp ((((φ - ψ) / 2 : ℝ) : ℂ) * Complex.I)) *
          ((2 * Real.cos ((φ + ψ) / 2) * (2 * Real.cos ((φ - ψ) / 2)) : ℝ) : ℂ) := by
          push_cast; ring
      _ = Complex.exp ((φ : ℂ) * Complex.I) * ((2 * (Real.cos φ + Real.cos ψ) : ℝ) : ℂ) := by
          rw [hsum_exp, hcos_prod]
      _ = Complex.exp ((φ : ℂ) * Complex.I) * (‖w‖ : ℂ) := by
          rw [hcosφ, hcosψ]; dsimp only [c]; ring_nf
      _ = w := by rw [mul_comm]; exact Complex.norm_mul_exp_arg_mul_I w
  -- Verify `u^2 ≠ 1`, `v^2 ≠ 1`, `u^2 ≠ v^2`
  have hu_sq_ne : u ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.1 h with hu1 | hu1
    · have hcos1 : Real.cos (φ + ψ) = 1 := by
        have h := congrArg Complex.re hu1
        dsimp only [u] at h
        rw [Complex.exp_ofReal_mul_I_re] at h
        simpa using h
      have hsin1 : Real.sin (φ + ψ) = 0 := by
        have h := congrArg Complex.im hu1
        dsimp only [u] at h
        rw [Complex.exp_ofReal_mul_I_im] at h
        simpa using h
      have hcc : Real.cos ψ = Real.cos φ := by
        calc Real.cos ψ = Real.cos ((φ + ψ) - φ) := by ring_nf
          _ = Real.cos (φ + ψ) * Real.cos φ + Real.sin (φ + ψ) * Real.sin φ := Real.cos_sub _ _
          _ = Real.cos φ := by rw [hcos1, hsin1]; ring
      rw [hcosψ, hcosφ] at hcc
      have hnorm2 : ‖w‖ ^ 2 = 4 * w.re := by
        dsimp only [c] at hcc
        have h1 : ‖w‖ / 2 = 2 * (w.re / ‖w‖) := by linarith
        field_simp [hw_pos.ne'] at h1
        linarith
      have hnorm_w : ‖w‖ ^ 2 = 1 - 2 * δ'.re + ‖δ'‖ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, norm_one, one_pow]
        have hre : inner ℝ (1 : ℂ) δ' = δ'.re := by simp [Complex.inner]
        rw [hre]
      have hre_w : w.re = 1 - δ'.re := by simp [w]
      have h3 : ‖δ'‖ ^ 2 + 2 * δ'.re = 3 := by linarith
      have h4 : δ'.re ≤ ‖δ'‖ := Complex.re_le_norm δ'
      nlinarith
    · rw [hu1] at huv_prod
      simp only [add_neg_cancel, zero_mul] at huv_prod
      rw [← huv_prod] at hw_re
      simp at hw_re
  have hv_sq_ne : v ^ 2 ≠ 1 := by
    intro h
    rcases sq_eq_one_iff.1 h with hv1 | hv1
    · have hcos1 : Real.cos (φ - ψ) = 1 := by
        have h := congrArg Complex.re hv1
        dsimp only [v] at h
        rw [Complex.exp_ofReal_mul_I_re] at h
        simpa using h
      have hsin1 : Real.sin (φ - ψ) = 0 := by
        have h := congrArg Complex.im hv1
        dsimp only [v] at h
        rw [Complex.exp_ofReal_mul_I_im] at h
        simpa using h
      have hcc : Real.cos ψ = Real.cos φ := by
        calc Real.cos ψ = Real.cos (φ - (φ - ψ)) := by ring_nf
          _ = Real.cos φ * Real.cos (φ - ψ) + Real.sin φ * Real.sin (φ - ψ) := Real.cos_sub _ _
          _ = Real.cos φ := by rw [hcos1, hsin1]; ring
      rw [hcosψ, hcosφ] at hcc
      have hnorm2 : ‖w‖ ^ 2 = 4 * w.re := by
        dsimp only [c] at hcc
        have h1 : ‖w‖ / 2 = 2 * (w.re / ‖w‖) := by linarith
        field_simp [hw_pos.ne'] at h1
        linarith
      have hnorm_w : ‖w‖ ^ 2 = 1 - 2 * δ'.re + ‖δ'‖ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, norm_one, one_pow]
        have hre : inner ℝ (1 : ℂ) δ' = δ'.re := by simp [Complex.inner]
        rw [hre]
      have hre_w : w.re = 1 - δ'.re := by simp [w]
      have h3 : ‖δ'‖ ^ 2 + 2 * δ'.re = 3 := by linarith
      have h4 : δ'.re ≤ ‖δ'‖ := Complex.re_le_norm δ'
      nlinarith
    · rw [hv1] at huv_prod
      simp only [add_neg_cancel, mul_zero] at huv_prod
      rw [← huv_prod] at hw_re
      simp at hw_re
  have huv_sq_ne : u ^ 2 ≠ v ^ 2 := by
    intro h
    have hdiv : Complex.exp (((2 * ψ : ℝ) : ℂ) * Complex.I) ^ 2 = 1 := by
      have h1 : u = v * Complex.exp (((2 * ψ : ℝ) : ℂ) * Complex.I) := by
        dsimp only [u, v]
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, mul_pow] at h
      have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.exp_ne_zero _)
      have h2 : v ^ 2 * 1 = v ^ 2 * Complex.exp (((2 * ψ : ℝ) : ℂ) * Complex.I) ^ 2 := by
        simpa using h.symm
      exact (mul_left_cancel₀ hv2 h2).symm
    rcases sq_eq_one_iff.1 hdiv with h1 | h1
    · have hsin : Real.sin (2 * ψ) = 0 := by
        have h := congrArg Complex.im h1
        rw [Complex.exp_ofReal_mul_I_im] at h
        simpa using h
      have hcos : Real.cos (2 * ψ) = 1 := by
        have h := congrArg Complex.re h1
        rw [Complex.exp_ofReal_mul_I_re] at h
        simpa using h
      have hsin_pos : 0 < Real.sin (2 * ψ) ∨ Real.cos (2 * ψ) < 1 := by
        rcases le_or_gt (2 * ψ) π with hle | hgt
        · left; exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by
            by_contra hge
            have hpi : 2 * ψ = π := le_antisymm hle (not_lt.1 hge)
            rw [hpi, Real.cos_pi] at hcos
            norm_num at hcos)
        · right
          have hsin_pos : 0 < Real.sin (2 * π - 2 * ψ) :=
            Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
          have hcos_eq : Real.cos (2 * ψ) = Real.cos (2 * π - 2 * ψ) := by
            rw [Real.cos_two_pi_sub]
          rw [hcos_eq]
          nlinarith [Real.sin_sq_add_cos_sq (2 * π - 2 * ψ)]
      rcases hsin_pos with hsp | hcl <;> linarith
    · have hcos : Real.cos (2 * ψ) = -1 := by
        have h := congrArg Complex.re h1
        rw [Complex.exp_ofReal_mul_I_re] at h
        simpa using h
      have hcos0 : Real.cos ψ = 0 := by
        have h2 : Real.cos (2 * ψ) = 2 * Real.cos ψ ^ 2 - 1 := Real.cos_two_mul ψ
        nlinarith
      rw [hcosψ] at hcos0
      have hnorm2 : ‖w‖ ^ 2 = 2 * w.re := by
        dsimp only [c] at hcos0
        have h1 : ‖w‖ / 2 = w.re / ‖w‖ := by linarith
        field_simp [hw_pos.ne'] at h1
        linarith
      have hnorm_w : ‖w‖ ^ 2 = 1 - 2 * δ'.re + ‖δ'‖ ^ 2 := by
        dsimp only [w]
        rw [norm_sub_sq_real, norm_one, one_pow]
        have hre : inner ℝ (1 : ℂ) δ' = δ'.re := by simp [Complex.inner]
        rw [hre]
      have hre_w : w.re = 1 - δ'.re := by simp [w]
      have h3 : ‖δ'‖ ^ 2 = 1 := by linarith
      nlinarith [norm_nonneg δ', hδ'_lt]
  set t₁ : ℂ := t₀ * u
  set t₂ : ℂ := t₀ * v
  have ht₁ : ‖t₁‖ = 1 := by rw [norm_mul, ht₀, hu, mul_one]
  have ht₂ : ‖t₂‖ = 1 := by rw [norm_mul, ht₀, hv, mul_one]
  have h₀₁ : t₀ ^ 2 ≠ t₁ ^ 2 := fun h => hu_sq_ne (by
    have ht02 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mp (by rw [ht₀]; norm_num))
    exact (mul_left_cancel₀ ht02 (by simpa [t₁, mul_pow] using h)).symm)
  have h₁₂ : t₁ ^ 2 ≠ t₂ ^ 2 := fun h => huv_sq_ne (by
    have ht02 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mp (by rw [ht₀]; norm_num))
    exact mul_left_cancel₀ ht02 (by simpa [t₁, t₂, mul_pow] using h))
  have h₂₀ : t₂ ^ 2 ≠ t₀ ^ 2 := fun h => hv_sq_ne (by
    have ht02 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mp (by rw [ht₀]; norm_num))
    exact mul_left_cancel₀ ht02 (by simpa [t₂, mul_pow] using h))
  have hsum_t : -(t₀ * t₁ + t₁ * t₂ + t₂ * t₀) = δ := by
    have h1 : t₀ * t₁ + t₁ * t₂ + t₂ * t₀ = t₀ ^ 2 * ((1 + u) * (1 + v) - 1) := by
      dsimp only [t₁, t₂]; ring
    have ht02 : t₀ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mp (by rw [ht₀]; norm_num))
    calc -(t₀ * t₁ + t₁ * t₂ + t₂ * t₀)
        = -(t₀ ^ 2 * ((1 + u) * (1 + v) - 1)) := by rw [h1]
      _ = -(t₀ ^ 2 * (w - 1)) := by rw [huv_prod]
      _ = t₀ ^ 2 * (δ / t₀ ^ 2) := by dsimp only [w, δ']; ring
      _ = δ := mul_div_cancel₀ δ ht02
  have hunit_tan : ∀ (s₀ s₁ s₂ : ℂ), ‖s₀‖ = 1 → ‖s₁‖ = 1 → ‖s₂‖ = 1 →
      s₀ ^ 2 ≠ s₁ ^ 2 → -(s₀ * s₁ + s₁ * s₂ + s₂ * s₀) = δ →
      Sphere.IsTangent ⟨δ, ρ⟩ line[ℝ, s₀ ^ 2, s₁ ^ 2] := by
    intro s₀ s₁ s₂ hs₀ hs₁ hs₂ hs₀₁ hsum
    have hmul : ∀ z : ℂ, ‖z‖ = 1 → z * conj z = 1 := fun z hz => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow, Complex.ofReal_one]
    have hm₀ := hmul s₀ hs₀
    have hm₁ := hmul s₁ hs₁
    have hm₂ := hmul s₂ hs₂
    have hδ_re_sum : ‖δ‖ ^ 2 = 3 + 2 * ((s₀ * conj s₁).re + (s₁ * conj s₂).re + (s₂ * conj s₀).re) := by
      have hsq : (-(s₀ * s₁ + s₁ * s₂ + s₂ * s₀) * conj (-(s₀ * s₁ + s₁ * s₂ + s₂ * s₀))).re =
          3 + 2 * ((s₀ * conj s₁).re + (s₁ * conj s₂).re + (s₂ * conj s₀).re) := by
        have hid : -(s₀ * s₁ + s₁ * s₂ + s₂ * s₀) * conj (-(s₀ * s₁ + s₁ * s₂ + s₂ * s₀)) =
            s₀ * conj s₀ * (s₁ * conj s₁) + s₁ * conj s₁ * (s₂ * conj s₂) +
            s₂ * conj s₂ * (s₀ * conj s₀) + (s₁ * conj s₁) * (s₀ * conj s₂ + conj s₀ * s₂) +
            (s₂ * conj s₂) * (s₁ * conj s₀ + conj s₁ * s₀) +
            (s₀ * conj s₀) * (s₂ * conj s₁ + conj s₂ * s₁) := by
          simp only [map_neg, map_add, map_mul]; ring
        rw [hid, hm₀, hm₁, hm₂]
        simp only [one_mul, Complex.add_re, Complex.one_re]
        have hc1 : (conj s₀ * s₂).re = (s₀ * conj s₂).re := by
          rw [← Complex.conj_re (conj s₀ * s₂), map_mul]; simp
        have hc2 : (conj s₁ * s₀).re = (s₁ * conj s₀).re := by
          rw [← Complex.conj_re (conj s₁ * s₀), map_mul]; simp [mul_comm]
        have hc3 : (conj s₂ * s₁).re = (s₂ * conj s₁).re := by
          rw [← Complex.conj_re (conj s₂ * s₁), map_mul]; simp [mul_comm]
        have hc4 : (s₀ * conj s₂).re = (s₂ * conj s₀).re := by
          rw [← Complex.conj_re (s₀ * conj s₂), map_mul]; simp [mul_comm]
        have hc5 : (s₁ * conj s₀).re = (s₀ * conj s₁).re := by
          rw [← Complex.conj_re (s₁ * conj s₀), map_mul]; simp [mul_comm]
        have hc6 : (s₂ * conj s₁).re = (s₁ * conj s₂).re := by
          rw [← Complex.conj_re (s₂ * conj s₁), map_mul]; simp [mul_comm]
        linarith
      rw [← hsum, ← Complex.normSq_eq_norm_sq, show Complex.normSq (-(s₀ * s₁ + s₁ * s₂ + s₂ * s₀)) =
          (-(s₀ * s₁ + s₁ * s₂ + s₂ * s₀) * conj (-(s₀ * s₁ + s₁ * s₂ + s₂ * s₀))).re from by
        rw [Complex.mul_conj, Complex.ofReal_re]]
      exact hsq
    rw [isTangent_unit_chord_iff hρ_pos.le hs₀ hs₁ hs₀₁]
    have h1 : (s₀ ^ 2 - δ) * conj (s₀ * s₁) =
        (s₀ * conj s₀) * (s₀ * conj s₁) + (s₀ * conj s₀) * (s₁ * conj s₁) +
        (s₁ * conj s₁) * (s₂ * conj s₀) + (s₀ * conj s₀) * (s₂ * conj s₁) := by
      rw [← hsum]; simp only [map_mul]; ring
    have h2 : ((s₀ ^ 2 - δ) * conj (s₀ * s₁)).re = -ρ := by
      simp only [h1, hm₀, hm₁, one_mul, Complex.add_re, Complex.one_re]
      have hc : (s₂ * conj s₁).re = (s₁ * conj s₂).re := by
        rw [← Complex.conj_re (s₂ * conj s₁), map_mul]; simp [mul_comm]
      linarith
    rw [h2, abs_neg, abs_of_pos hρ_pos]
  have htan₀₁ : Sphere.IsTangent ⟨δ, ρ⟩ line[ℝ, t₀ ^ 2, t₁ ^ 2] :=
    hunit_tan t₀ t₁ t₂ ht₀ ht₁ ht₂ h₀₁ hsum_t
  have htan₁₂ : Sphere.IsTangent ⟨δ, ρ⟩ line[ℝ, t₁ ^ 2, t₂ ^ 2] :=
    hunit_tan t₁ t₂ t₀ ht₁ ht₂ ht₀ h₁₂ (by linear_combination hsum_t)
  have htan₂₀ : Sphere.IsTangent ⟨δ, ρ⟩ line[ℝ, t₂ ^ 2, t₀ ^ 2] :=
    hunit_tan t₂ t₀ t₁ ht₂ ht₀ ht₁ h₂₀ (by linear_combination hsum_t)
  refine ⟨O + R * t₁ ^ 2, O + R * t₂ ^ 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, ht₁, one_pow,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, ht₂, one_pow,
      mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  · intro h
    apply h₀₁
    rw [ht₀_sq]
    have : (P₀ - O) / R = t₁ ^ 2 := by
      have : O + R * z₀ = O + R * t₁ ^ 2 := by
        dsimp only [z₀]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; simp [h]
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel this)
    exact this
  · intro h
    apply h₁₂
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel h)
  · intro h
    apply h₂₀
    rw [ht₀_sq]
    have : O + R * t₂ ^ 2 = O + R * z₀ := by
      dsimp only [z₀]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; simp [h]
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') (add_left_cancel this)
  · have hP₀_eq : P₀ = O + R * t₀ ^ 2 := by
      rw [ht₀_sq]; dsimp only [z₀]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; ring
    have hI_eq : I = O + R * δ := by
      dsimp only [δ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; ring
    have hr_eq : r = R * ρ := by dsimp only [ρ]; field_simp
    rw [hP₀_eq, hI_eq, hr_eq]
    exact isTangent_scale_add hR hρ_pos.le h₀₁ htan₀₁
  · have hI_eq : I = O + R * δ := by
      dsimp only [δ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; ring
    have hr_eq : r = R * ρ := by dsimp only [ρ]; field_simp
    rw [hI_eq, hr_eq]
    exact isTangent_scale_add hR hρ_pos.le h₁₂ htan₁₂
  · have hP₀_eq : P₀ = O + R * t₀ ^ 2 := by
      rw [ht₀_sq]; dsimp only [z₀]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; ring
    have hI_eq : I = O + R * δ := by
      dsimp only [δ]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hR.ne')]; ring
    have hr_eq : r = R * ρ := by dsimp only [ρ]; field_simp
    rw [hP₀_eq, hI_eq, hr_eq]
    exact isTangent_scale_add hR hρ_pos.le h₂₀ htan₂₀

/-! ### Part 4: Poncelet's Bicentric Quadrilateral Theorem (n = 4) and Fuss's Formula -/

/-- The Möbius involution on the unit circle centered at the Poncelet limitation point
`2 d / (1 + d ^ 2)` on the real axis. -/
noncomputable def mobiusInv (d : ℝ) (z : ℂ) : ℂ :=
  ((2 * d / (1 + d ^ 2) : ℝ) - z) / (1 - (2 * d / (1 + d ^ 2) : ℝ) * z)

private lemma mobius_tangency_id (d x₀ y₀ x₁ y₁ : ℝ)
    (h₀ : x₀ ^ 2 + y₀ ^ 2 = 1) (h₁ : x₁ ^ 2 + y₁ ^ 2 = 1) :
    let z : ℂ := ⟨x₀, y₀⟩
    let w : ℂ := ⟨x₁, y₁⟩
    let lam : ℝ := 2 * d / (1 + d ^ 2)
    (1 + d ^ 2) ^ 2 * (((z - d) * conj (w - z) * (1 - lam * w)).im ^ 2 -
      ((1 + d ^ 2) / 2) * ‖w - z‖ ^ 2 * ‖1 - lam * z‖ ^ 2 * ‖1 - lam * w‖ ^ 2) =
    (1 - d ^ 2) ^ 2 * (((d - z) * conj (w - z)).im ^ 2 -
      ((1 - d ^ 2) ^ 2 / (2 * (1 + d ^ 2))) * ‖w - z‖ ^ 2) := by
  intro z w lam
  have hd : 1 + d ^ 2 ≠ 0 := by positivity
  simp only [z, w, lam, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  field_simp
  grind

private lemma one_sub_lam_mul_ne_zero {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (1 : ℂ) - ((2 * d / (1 + d ^ 2) : ℝ) : ℂ) * z ≠ 0 := by
  have hlam_lt : |2 * d / (1 + d ^ 2)| < 1 := by
    rw [abs_of_nonneg (by positivity), div_lt_one (by positivity)]
    nlinarith
  intro h
  have h1 : ((2 * d / (1 + d ^ 2) : ℝ) : ℂ) * z = 1 := sub_eq_zero.mp h |>.symm
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hz, mul_one, norm_one] at h2
  linarith

private lemma mobiusInv_norm {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {z : ℂ} (hz : ‖z‖ = 1) : ‖mobiusInv d z‖ = 1 := by
  have hden := one_sub_lam_mul_ne_zero hd0 hd1 hz
  have hz_conj : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hnormSq : Complex.normSq (mobiusInv d z) = 1 := by
    rw [mobiusInv, map_div₀]
    set lam : ℝ := 2 * d / (1 + d ^ 2)
    have hnum : Complex.normSq ((lam : ℂ) - z) = Complex.normSq (1 - (lam : ℂ) * z) := by
      rw [Complex.normSq_apply, Complex.normSq_apply]
      have hz2 : z.re ^ 2 + z.im ^ 2 = 1 := by
        simpa [Complex.normSq_apply, sq] using congrArg Complex.re hz_conj
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
      calc (lam - z.re) * (lam - z.re) + (0 - z.im) * (0 - z.im)
          = lam ^ 2 - 2 * lam * z.re + (z.re ^ 2 + z.im ^ 2) := by ring
        _ = lam ^ 2 - 2 * lam * z.re + 1 := by rw [hz2]
        _ = 1 - 2 * lam * z.re + lam ^ 2 * 1 := by ring
        _ = 1 - 2 * lam * z.re + lam ^ 2 * (z.re ^ 2 + z.im ^ 2) := by rw [hz2]
        _ = (1 - (lam * z.re - 0 * z.im)) * (1 - (lam * z.re - 0 * z.im)) +
              (0 - (lam * z.im + 0 * z.re)) * (0 - (lam * z.im + 0 * z.re)) := by ring
    rw [hnum, div_self]
    exact (Complex.normSq_pos.mpr hden).ne'
  have hsq : ‖mobiusInv d z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    exact hnormSq
  nlinarith [norm_nonneg (mobiusInv d z)]

private lemma mobiusInv_ne {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w) :
    mobiusInv d z ≠ mobiusInv d w := by
  have hdz := one_sub_lam_mul_ne_zero hd0 hd1 hz
  have hdw := one_sub_lam_mul_ne_zero hd0 hd1 hw
  have hlam2 : (2 * d / (1 + d ^ 2)) ^ 2 < 1 := by
    have h1 : 0 ≤ 2 * d / (1 + d ^ 2) := by positivity
    have h2 : 2 * d / (1 + d ^ 2) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    nlinarith
  intro h
  dsimp only [mobiusInv] at h
  rw [div_eq_div_iff hdz hdw] at h
  have h3 : ((1 - ((2 * d / (1 + d ^ 2) : ℝ) : ℂ) ^ 2) * (w - z)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · have h5 : (1 : ℂ) - ((2 * d / (1 + d ^ 2) : ℝ) : ℂ) ^ 2 =
        (((1 - (2 * d / (1 + d ^ 2)) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
    rw [h5, Complex.ofReal_eq_zero] at h4
    linarith
  · exact hne (sub_eq_zero.mp h4).symm

private lemma isTangent_mobiusInv {d ρ : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hρ : 0 ≤ ρ)
    (hFuss : (1 - d ^ 2) ^ 2 = 2 * ρ ^ 2 * (1 + d ^ 2))
    {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hne : z ≠ w)
    (htan : Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z, w]) :
    Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, mobiusInv d z, mobiusInv d w] := by
  have hne' := mobiusInv_ne hd0 hd1 hz hw hne
  rw [isTangent_chord_iff hρ hne']
  rw [isTangent_chord_iff hρ hne] at htan
  set lam : ℝ := 2 * d / (1 + d ^ 2)
  have hdz := one_sub_lam_mul_ne_zero hd0 hd1 hz
  have hdw := one_sub_lam_mul_ne_zero hd0 hd1 hw
  have h1d : 1 - d ^ 2 ≠ 0 := by nlinarith
  have h1d2 : (1 + d ^ 2) ≠ 0 := by positivity
  have hρ2 : ρ ^ 2 = (1 - d ^ 2) ^ 2 / (2 * (1 + d ^ 2)) := by
    field_simp; linarith
  have h1lam2 : (1 - lam ^ 2 : ℝ) = (1 - d ^ 2) ^ 2 / (1 + d ^ 2) ^ 2 := by
    dsimp only [lam]; field_simp; ring
  have hdiff : mobiusInv d w - mobiusInv d z =
      (((1 - d ^ 2) ^ 2 / (1 + d ^ 2) ^ 2 : ℝ) : ℂ) * (z - w) /
        ((1 - (lam : ℂ) * z) * (1 - (lam : ℂ) * w)) := by
    have hc : (1 + (d : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1d2
    rw [← h1lam2]
    dsimp only [mobiusInv, lam]
    rw [div_sub_div _ _ hdw hdz]
    push_cast
    field_simp
    ring
  have hd_sub : (d : ℂ) - mobiusInv d z =
      (((1 - d ^ 2) / (1 + d ^ 2) : ℝ) : ℂ) * (z - d) / (1 - (lam : ℂ) * z) := by
    have hc : (1 + (d : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1d2
    dsimp only [mobiusInv, lam]
    rw [sub_div' hdz]
    push_cast
    field_simp
    ring
  have hnum : (d - mobiusInv d z) * conj (mobiusInv d w - mobiusInv d z) =
      ((((1 - d ^ 2) ^ 3 / (1 + d ^ 2) ^ 3 : ℝ) /
          (‖1 - (lam : ℂ) * z‖ ^ 2 * ‖1 - (lam : ℂ) * w‖ ^ 2) : ℝ) : ℂ) *
        (-((z - d) * conj (w - z) * (1 - (lam : ℂ) * w))) := by
    have hc : (1 + (d : ℂ) ^ 2) ≠ 0 := by exact_mod_cast h1d2
    rw [hd_sub, hdiff]
    simp only [map_div₀, map_mul, Complex.conj_ofReal]
    have hzw : conj (z - w) = -conj (w - z) := by rw [← neg_sub w z, map_neg]
    rw [hzw]
    have hnz : (1 - (lam : ℂ) * z) * conj (1 - (lam : ℂ) * z) =
        ((‖1 - (lam : ℂ) * z‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hnw : (1 - (lam : ℂ) * w) * conj (1 - (lam : ℂ) * w) =
        ((‖1 - (lam : ℂ) * w‖ : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hcnw : conj (1 - (lam : ℂ) * w) ≠ 0 := (map_ne_zero _).mpr hdw
    have hcnz : conj (1 - (lam : ℂ) * z) ≠ 0 := (map_ne_zero _).mpr hdz
    have h1 : ((((1 - d ^ 2) / (1 + d ^ 2) : ℝ) : ℂ) * (z - d) / (1 - (lam : ℂ) * z)) *
        ((((1 - d ^ 2) ^ 2 / (1 + d ^ 2) ^ 2 : ℝ) : ℂ) * (-conj (w - z)) /
          (conj (1 - (lam : ℂ) * z) * conj (1 - (lam : ℂ) * w))) =
        ((((1 - d ^ 2) ^ 3 / (1 + d ^ 2) ^ 3 : ℝ) : ℂ) /
            ((1 - (lam : ℂ) * z) * conj (1 - (lam : ℂ) * z) *
              ((1 - (lam : ℂ) * w) * conj (1 - (lam : ℂ) * w)))) *
          (-((z - d) * conj (w - z) * (1 - (lam : ℂ) * w))) := by
      rw [div_mul_div_comm, div_mul_eq_mul_div]
      rw [div_eq_div_iff (mul_ne_zero hdz (mul_ne_zero hcnz hcnw))
        (mul_ne_zero (mul_ne_zero hdz hcnz) (mul_ne_zero hdw hcnw))]
      set cw := conj (w - z)
      set cz := conj (1 - (lam : ℂ) * z)
      set cww := conj (1 - (lam : ℂ) * w)
      dsimp only [lam]
      push_cast
      field_simp
    rw [h1, hnz, hnw]
    push_cast
    rfl
  have him : ((d - mobiusInv d z) * conj (mobiusInv d w - mobiusInv d z)).im =
      -((1 - d ^ 2) ^ 3 / (1 + d ^ 2) ^ 3 /
        (‖1 - (lam : ℂ) * z‖ ^ 2 * ‖1 - (lam : ℂ) * w‖ ^ 2)) *
        ((z - d) * conj (w - z) * (1 - (lam : ℂ) * w)).im := by
    rw [hnum, Complex.im_ofReal_mul]
    simp only [Complex.neg_im]
    ring
  have hnorm_diff : ‖mobiusInv d w - mobiusInv d z‖ ^ 2 =
      ((1 - d ^ 2) ^ 4 / (1 + d ^ 2) ^ 4) * ‖w - z‖ ^ 2 /
        (‖1 - (lam : ℂ) * z‖ ^ 2 * ‖1 - (lam : ℂ) * w‖ ^ 2) := by
    rw [hdiff, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), norm_sub_rev z w]
    field_simp
  have hid := mobius_tangency_id d z.re z.im w.re w.im
    (by simpa [Complex.normSq_apply, sq] using (by rw [Complex.normSq_eq_norm_sq, hz]; norm_num : Complex.normSq z = 1))
    (by simpa [Complex.normSq_apply, sq] using (by rw [Complex.normSq_eq_norm_sq, hw]; norm_num : Complex.normSq w = 1))
  have hid' : (1 + d ^ 2) ^ 2 * (((z - d) * conj (w - z) * (1 - (lam : ℂ) * w)).im ^ 2 -
      ((1 + d ^ 2) / 2) * ‖w - z‖ ^ 2 * ‖1 - (lam : ℂ) * z‖ ^ 2 * ‖1 - (lam : ℂ) * w‖ ^ 2) = 0 := by
    have hz_eq : (⟨z.re, z.im⟩ : ℂ) = z := Complex.eta z
    have hw_eq : (⟨w.re, w.im⟩ : ℂ) = w := Complex.eta w
    dsimp only at hid
    rw [hz_eq, hw_eq] at hid
    have h0 : ((d - z) * conj (w - z)).im ^ 2 - (1 - d ^ 2) ^ 2 / (2 * (1 + d ^ 2)) * ‖w - z‖ ^ 2 = 0 := by
      rw [← hρ2]; linarith
    rw [h0, mul_zero] at hid
    exact hid
  have hid'' : ((z - d) * conj (w - z) * (1 - (lam : ℂ) * w)).im ^ 2 =
      ((1 + d ^ 2) / 2) * ‖w - z‖ ^ 2 * ‖1 - (lam : ℂ) * z‖ ^ 2 * ‖1 - (lam : ℂ) * w‖ ^ 2 := by
    have hpos : (1 + d ^ 2) ^ 2 ≠ 0 := by positivity
    linarith [mul_eq_zero.mp hid' |>.resolve_left hpos]
  rw [him, mul_pow, hid'', hnorm_diff, hρ2]
  have hnz_pos : ‖1 - (lam : ℂ) * z‖ ≠ 0 := norm_ne_zero_iff.mpr hdz
  have hnw_pos : ‖1 - (lam : ℂ) * w‖ ≠ 0 := norm_ne_zero_iff.mpr hdw
  field_simp

private lemma poly1 (d z₀ p1 p2 q1 q2 n2 n2c D k ka' PDk QD0 : ℂ)
    (hp1 : p1 = 1 - d * z₀) (hp2 : p2 = z₀ - d)
    (hq1 : q1 = 1 + d ^ 2 - 2 * d * z₀) (hq2 : q2 = (1 + d ^ 2) * z₀ - 2 * d)
    (hn2 : n2 = 2 * d - (1 + d ^ 2) * z₀) (hn2c : n2c = 2 * d * z₀ - (1 + d ^ 2))
    (hD : D = p1 ^ 2 * p2 ^ 2 * q1 * q2) (hk : k = 2 * (1 + d ^ 2))
    (hka' : ka' = k * (p1 * p2) - 2 * (1 - d ^ 2) ^ 2 * z₀)
    (hPDk : PDk = d * (n2c * q1 - n2 * q2) * p1 ^ 2 * p2 ^ 2 * k -
        d * (-ka' * p1 ^ 2 + ka' * p2 ^ 2) * q1 * q2 -
        (-ka' * n2c * p2 ^ 2 * q1 + ka' * n2 * p1 ^ 2 * q2))
    (hQD0 : QD0 = -d * (z₀ * p1 ^ 2 + z₀ * p2 ^ 2) * q1 * q2 -
        (-z₀ * n2c * p2 ^ 2 * q1 - z₀ * n2 * p1 ^ 2 * q2)) :
    PDk * QD0 = -2 * (1 - d ^ 2) ^ 2 * (-(-z₀ * n2c * p2 ^ 2 * q1 + z₀ * n2 * p1 ^ 2 * q2)) * D := by
  subst hp1 hp2 hq1 hq2 hn2 hn2c hk hD hka' hPDk hQD0
  ring

private lemma alg_h1 (P Q s D : ℂ) :
    (P ^ 2 + Q ^ 2 * s ^ 2) * D ^ 2 =
      -((2 * Complex.I * P * D) ^ 2) / 4 + (Q * D) ^ 2 * s ^ 2 := by
  have hi2 : (2 * Complex.I * P * D) ^ 2 = -4 * P ^ 2 * D ^ 2 := by
    calc (2 * Complex.I * P * D) ^ 2 = 4 * (Complex.I ^ 2) * P ^ 2 * D ^ 2 := by ring
      _ = 4 * (-1) * P ^ 2 * D ^ 2 := by rw [Complex.I_sq]
      _ = -4 * P ^ 2 * D ^ 2 := by ring
  rw [hi2]
  ring

private lemma poly2 (d z₀ : ℂ) :
    let p1 := 1 - d * z₀
    let p2 := z₀ - d
    let q1 := 1 + d ^ 2 - 2 * d * z₀
    let q2 := (1 + d ^ 2) * z₀ - 2 * d
    let n2 := 2 * d - (1 + d ^ 2) * z₀
    let n2c := 2 * d * z₀ - (1 + d ^ 2)
    let D := p1 ^ 2 * p2 ^ 2 * q1 * q2
    let k := 2 * (1 + d ^ 2)
    let ka' := k * (p1 * p2) - 2 * (1 - d ^ 2) ^ 2 * z₀
    let kzs2 := k * (p1 * p2) - (1 - d ^ 2) ^ 2 * z₀
    let kr2 := (1 - d ^ 2) ^ 2
    let PDk := d * (n2c * q1 - n2 * q2) * p1 ^ 2 * p2 ^ 2 * k -
        d * (-ka' * p1 ^ 2 + ka' * p2 ^ 2) * q1 * q2 -
        (-ka' * n2c * p2 ^ 2 * q1 + ka' * n2 * p1 ^ 2 * q2)
    let QD0 := -d * (z₀ * p1 ^ 2 + z₀ * p2 ^ 2) * q1 * q2 -
        (-z₀ * n2c * p2 ^ 2 * q1 - z₀ * n2 * p1 ^ 2 * q2)
    (-PDk ^ 2) * z₀ + 4 * QD0 ^ 2 * kr2 * kzs2 =
      4 * z₀ * kr2 * (2 * D * k - (-ka' * n2c * p2 ^ 2 * q1 - ka' * n2 * p1 ^ 2 * q2)) * D := by
  dsimp only
  ring

private lemma step_to_inv_complex' (d ρ z₀ s : ℂ) (hz₀ : z₀ ≠ 0)
    (hFuss : (1 - d ^ 2) ^ 2 = 2 * ρ ^ 2 * (1 + d ^ 2))
    (hs : s ^ 2 = (d - z₀) * (d - z₀⁻¹) - ρ ^ 2)
    (hd1 : 1 - d * z₀ ≠ 0) (hd2 : z₀ - d ≠ 0) (hd3 : 1 + d ^ 2 ≠ 0)
    (hlam1 : (1 + d ^ 2) - 2 * d * z₀ ≠ 0)
    (hlam2 : (1 + d ^ 2) * z₀ - 2 * d ≠ 0) :
    let a : ℂ := ((1 - d * z₀) * (z₀ - d) - 2 * ρ ^ 2 * z₀) / z₀
    let b : ℂ := 2 * Complex.I * ρ
    let z₁ : ℂ := -z₀ * (a + b * s) / (1 - d * z₀) ^ 2
    let z₁c : ℂ := -z₀ * (a - b * s) / (z₀ - d) ^ 2
    let z₂ : ℂ := (2 * d - (1 + d ^ 2) * z₀) / ((1 + d ^ 2) - 2 * d * z₀)
    let z₂c : ℂ := (2 * d * z₀ - (1 + d ^ 2)) / ((1 + d ^ 2) * z₀ - 2 * d)
    let A : ℂ := (d - z₁) * (z₂c - z₁c)
    let Ac : ℂ := (d - z₁c) * (z₂ - z₁)
    ((A - Ac) / (2 * Complex.I)) ^ 2 = ρ ^ 2 * (z₂ - z₁) * (z₂c - z₁c) := by
  intro a b z₁ z₁c z₂ z₂c A Ac
  have hLsq : (d - z₀) * (d - z₀⁻¹) = (1 - d * z₀) * (z₀ - d) / z₀ := by field_simp; ring
  have hs' : s ^ 2 = (1 - d * z₀) * (z₀ - d) / z₀ - ρ ^ 2 := by rw [← hLsq]; exact hs
  have hz₁c : z₁ * z₁c = 1 := by
    dsimp only [z₁, z₁c]
    have hprod : (a + b * s) * (a - b * s) = ((1 - d * z₀) * (z₀ - d) / z₀) ^ 2 := by
      dsimp only [a, b]
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      calc (((1 - d * z₀) * (z₀ - d) - 2 * ρ ^ 2 * z₀) / z₀ + 2 * Complex.I * ρ * s) *
            (((1 - d * z₀) * (z₀ - d) - 2 * ρ ^ 2 * z₀) / z₀ - 2 * Complex.I * ρ * s)
          = (((1 - d * z₀) * (z₀ - d) / z₀ - 2 * ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * s ^ 2) := by
            field_simp; linear_combination -4 * ρ ^ 2 * s ^ 2 * z₀ ^ 2 * hi
        _ = ((1 - d * z₀) * (z₀ - d) / z₀) ^ 2 := by rw [hs']; ring
    rw [div_mul_div_comm, mul_mul_mul_comm (-z₀) (a + b * s) (-z₀) (a - b * s), neg_mul_neg,
      ← sq, hprod, ← mul_pow]
    have h1 : z₀ * ((1 - d * z₀) * (z₀ - d) / z₀) = (1 - d * z₀) * (z₀ - d) := by field_simp
    rw [h1, mul_pow, div_self (mul_ne_zero (pow_ne_zero 2 hd1) (pow_ne_zero 2 hd2))]
  have hz₂c : z₂ * z₂c = 1 := by
    dsimp only [z₂, z₂c]; field_simp; ring
  have hAAc : A - Ac = d * (z₂c - z₂) - d * (z₁c - z₁) - (z₁ * z₂c - z₁c * z₂) := by
    dsimp only [A, Ac]; ring
  have hnorm : (z₂ - z₁) * (z₂c - z₁c) = 2 - (z₁ * z₂c + z₁c * z₂) := by
    linear_combination hz₁c + hz₂c
  rw [hAAc, mul_assoc (ρ ^ 2), hnorm]
  set a' : ℂ := (1 - d * z₀) * (z₀ - d) - 2 * ρ ^ 2 * z₀
  have ha' : z₀ * a = a' := by dsimp only [a, a']; field_simp
  set p1 := 1 - d * z₀
  set p2 := z₀ - d
  set q1 := (1 + d ^ 2) - 2 * d * z₀
  set q2 := (1 + d ^ 2) * z₀ - 2 * d
  set n2 := 2 * d - (1 + d ^ 2) * z₀
  set n2c := 2 * d * z₀ - (1 + d ^ 2)
  set D : ℂ := p1 ^ 2 * p2 ^ 2 * q1 * q2
  have hp1 : p1 ≠ 0 := hd1
  have hp2 : p2 ≠ 0 := hd2
  have hq1 : q1 ≠ 0 := hlam1
  have hq2 : q2 ≠ 0 := hlam2
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hp1) (pow_ne_zero 2 hp2)) hq1) hq2
  set N₁ : ℂ := -a' / p1 ^ 2
  set N₁c : ℂ := -a' / p2 ^ 2
  set M₁ : ℂ := -z₀ * b / p1 ^ 2
  set M₁c : ℂ := z₀ * b / p2 ^ 2
  have hz₁_eq : z₁ = N₁ + M₁ * s := by dsimp only [z₁, N₁, M₁, p1]; rw [← ha']; ring
  have hz₁c_eq : z₁c = N₁c + M₁c * s := by dsimp only [z₁c, N₁c, M₁c, p2]; rw [← ha']; ring
  rw [hz₁_eq, hz₁c_eq]
  set P : ℂ := (d * (z₂c - z₂) - d * (N₁c - N₁) - (N₁ * z₂c - N₁c * z₂)) / (2 * Complex.I)
  set Q : ℂ := (-d * (M₁c - M₁) - (M₁ * z₂c - M₁c * z₂)) / (2 * Complex.I)
  set R₀ : ℂ := ρ ^ 2 * (2 - (N₁ * z₂c + N₁c * z₂))
  set R₁ : ℂ := ρ ^ 2 * (-(M₁ * z₂c + M₁c * z₂))
  have hL : (d * (z₂c - z₂) - d * (N₁c + M₁c * s - (N₁ + M₁ * s)) -
      ((N₁ + M₁ * s) * z₂c - (N₁c + M₁c * s) * z₂)) / (2 * Complex.I) = P + Q * s := by
    dsimp only [P, Q]; ring
  have hR : ρ ^ 2 * (2 - ((N₁ + M₁ * s) * z₂c + (N₁c + M₁c * s) * z₂)) = R₀ + R₁ * s := by
    dsimp only [R₀, R₁]; ring
  rw [hL, hR]
  have hz₂_eq : z₂ = n2 / q1 := rfl
  have hz₂c_eq : z₂c = n2c / q2 := rfl
  set PD : ℂ := d * (n2c * q1 - n2 * q2) * p1 ^ 2 * p2 ^ 2 -
      d * (-a' * p1 ^ 2 + a' * p2 ^ 2) * q1 * q2 -
      (-a' * n2c * p2 ^ 2 * q1 + a' * n2 * p1 ^ 2 * q2)
  have hPD : 2 * Complex.I * P * D = PD := by
    dsimp only [P, D, N₁, N₁c, PD]; rw [hz₂_eq, hz₂c_eq]; field_simp; ring
  set QD : ℂ := (-d * (z₀ * p1 ^ 2 + z₀ * p2 ^ 2) * q1 * q2 -
      (-z₀ * n2c * p2 ^ 2 * q1 - z₀ * n2 * p1 ^ 2 * q2)) * ρ
  have hQD : Q * D = QD := by
    dsimp only [Q, D, M₁, M₁c, QD, b]; rw [hz₂_eq, hz₂c_eq]; field_simp; ring
  set R₁D : ℂ := ρ ^ 2 * (-(-z₀ * n2c * p2 ^ 2 * q1 + z₀ * n2 * p1 ^ 2 * q2)) * D * (2 * Complex.I * ρ)
  have hR₁D : R₁ * D ^ 2 = R₁D := by
    dsimp only [R₁, D, M₁, M₁c, R₁D, b]; rw [hz₂_eq, hz₂c_eq]; field_simp
  set R₀D : ℂ := ρ ^ 2 * (2 * D - (-a' * n2c * p2 ^ 2 * q1 - a' * n2 * p1 ^ 2 * q2)) * D
  have hR₀D : R₀ * D ^ 2 = R₀D := by
    dsimp only [R₀, D, N₁, N₁c, R₀D]; rw [hz₂_eq, hz₂c_eq]; field_simp; ring
  set k : ℂ := 2 * (1 + d ^ 2)
  have hk : k ≠ 0 := mul_ne_zero two_ne_zero hd3
  have hkρ2 : k * ρ ^ 2 = (1 - d ^ 2) ^ 2 := by dsimp only [k]; linear_combination -hFuss
  have ha'_k : k * a' = k * (p1 * p2) - 2 * (1 - d ^ 2) ^ 2 * z₀ := by
    dsimp only [a', p1, p2]
    linear_combination -2 * z₀ * hkρ2
  have hs_k : k * z₀ * s ^ 2 = k * (p1 * p2) - (1 - d ^ 2) ^ 2 * z₀ := by
    have h1 : z₀ * s ^ 2 = p1 * p2 - ρ ^ 2 * z₀ := by
      rw [hs']; field_simp
    linear_combination k * h1 - z₀ * hkρ2
  set PDk : ℂ := d * (n2c * q1 - n2 * q2) * p1 ^ 2 * p2 ^ 2 * k -
      d * (-(k * a') * p1 ^ 2 + (k * a') * p2 ^ 2) * q1 * q2 -
      (-(k * a') * n2c * p2 ^ 2 * q1 + (k * a') * n2 * p1 ^ 2 * q2)
  have hPDk : k * PD = PDk := by dsimp only [PD, PDk]; ring
  set QD0 : ℂ := -d * (z₀ * p1 ^ 2 + z₀ * p2 ^ 2) * q1 * q2 -
      (-z₀ * n2c * p2 ^ 2 * q1 - z₀ * n2 * p1 ^ 2 * q2)
  have hQD0 : QD = QD0 * ρ := rfl
  have hPQ : 2 * P * Q = R₁ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hD)
    have h1 : 2 * P * Q * D ^ 2 = (2 * Complex.I * P * D) * (Q * D) / Complex.I := by
      field_simp
    rw [h1, hPD, hQD, hR₁D]
    apply mul_right_cancel₀ Complex.I_ne_zero
    rw [div_mul_cancel₀ _ Complex.I_ne_zero]
    apply mul_left_cancel₀ hk
    have hL1 : k * (PD * QD) = PDk * QD0 * ρ := by rw [← hPDk, hQD0]; ring
    have hR1 : k * (R₁D * Complex.I) =
        (-2 * (1 - d ^ 2) ^ 2 * (-(-z₀ * n2c * p2 ^ 2 * q1 + z₀ * n2 * p1 ^ 2 * q2)) * D) * ρ := by
      dsimp only [R₁D]
      have hi : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
      calc k * (ρ ^ 2 * (-(-z₀ * n2c * p2 ^ 2 * q1 + z₀ * n2 * p1 ^ 2 * q2)) * D * (2 * Complex.I * ρ) * Complex.I)
          = (k * ρ ^ 2) * (2 * (Complex.I * Complex.I)) * (-(-z₀ * n2c * p2 ^ 2 * q1 + z₀ * n2 * p1 ^ 2 * q2)) * D * ρ := by ring
        _ = _ := by rw [hkρ2, hi]; ring
    rw [hL1, hR1]
    refine congrArg (· * ρ) ?_
    exact poly1 d z₀ p1 p2 q1 q2 n2 n2c D k (k * a') PDk QD0 rfl rfl rfl rfl rfl rfl rfl rfl ha'_k rfl rfl
  have hP2Q2 : P ^ 2 + Q ^ 2 * s ^ 2 = R₀ := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hD)
    have h1 : (P ^ 2 + Q ^ 2 * s ^ 2) * D ^ 2 =
        -((2 * Complex.I * P * D) ^ 2) / 4 + (Q * D) ^ 2 * s ^ 2 := alg_h1 P Q s D
    rw [h1, hPD, hQD, hR₀D]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) hz₀))
    have hL2 : k ^ 2 * (4 * z₀) * (-(PD ^ 2) / 4 + QD ^ 2 * s ^ 2) =
        (-PDk ^ 2) * z₀ + 4 * QD0 ^ 2 * (k * ρ ^ 2) * (k * z₀ * s ^ 2) := by
      rw [← hPDk, hQD0]; field_simp
    have hR2 : k ^ 2 * (4 * z₀) * R₀D =
        4 * z₀ * (k * ρ ^ 2) * (2 * D * k - (-(k * a') * n2c * p2 ^ 2 * q1 - (k * a') * n2 * p1 ^ 2 * q2)) * D := by
      dsimp only [R₀D]; ring
    rw [hL2, hR2, hkρ2, hs_k]
    dsimp only [PDk]
    rw [ha'_k]
    exact poly2 d z₀
  linear_combination hP2Q2 + s * hPQ

/-- One Poncelet tangent step from a unit circle point `z₀` around the circle `⟨(d : ℂ), ρ⟩`. -/
noncomputable def ponceletStep (d ρ : ℝ) (z₀ : ℂ) : ℂ :=
  let L : ℝ := ‖(d : ℂ) - z₀‖
  let s : ℝ := Real.sqrt (L ^ 2 - ρ ^ 2)
  let u : ℂ := ((s + ρ * Complex.I : ℂ) / (L ^ 2 : ℂ)) * ((d : ℂ) - z₀)
  z₀ - (2 * inner ℝ z₀ u : ℝ) • u

private lemma rho_lt_one_sub_of_fuss {d ρ : ℝ} (_hd0 : 0 ≤ d) (hd1 : d < 1) (hρ : 0 < ρ)
    (hFuss : (1 - d ^ 2) ^ 2 = 2 * ρ ^ 2 * (1 + d ^ 2)) : ρ < 1 - d := by
  have h1 : (1 + d) ^ 2 < 2 * (1 + d ^ 2) := by nlinarith
  have h2 : (1 - d ^ 2) ^ 2 = (1 - d) ^ 2 * (1 + d) ^ 2 := by ring
  have h3 : ρ ^ 2 < (1 - d) ^ 2 := by nlinarith
  nlinarith

private lemma ponceletStep_props {d ρ : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1) (hρ : 0 < ρ)
    (hFuss : (1 - d ^ 2) ^ 2 = 2 * ρ ^ 2 * (1 + d ^ 2)) {z₀ : ℂ} (hz₀ : ‖z₀‖ = 1) :
    let z₁ := ponceletStep d ρ z₀
    let z₂ := mobiusInv d z₀
    ‖z₁‖ = 1 ∧ z₁ ≠ z₀ ∧ z₁ ≠ z₂ ∧
      Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z₀, z₁] ∧
      Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z₁, z₂] := by
  intro z₁ z₂
  have hρ_lt : ρ < 1 - d := rho_lt_one_sub_of_fuss hd0 hd1 hρ hFuss
  set L : ℝ := ‖(d : ℂ) - z₀‖
  have hL_ge : 1 - d ≤ L := by
    have htri := norm_sub_norm_le z₀ (d : ℂ)
    rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0, norm_sub_rev] at htri
    exact htri
  have hL_pos : 0 < L := lt_of_lt_of_le (sub_pos.mpr hd1) hL_ge
  have hρL : ρ < L := lt_of_lt_of_le hρ_lt hL_ge
  set s : ℝ := Real.sqrt (L ^ 2 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_sq : s ^ 2 = L ^ 2 - ρ ^ 2 := Real.sq_sqrt (by nlinarith)
  set u : ℂ := ((s + ρ * Complex.I : ℂ) / (L ^ 2 : ℂ)) * ((d : ℂ) - z₀)
  have hz₁_def : z₁ = z₀ - (2 * inner ℝ z₀ u : ℝ) • u := rfl
  have hu_norm : ‖u‖ = 1 := by
    have hnum : ‖(s + ρ * Complex.I : ℂ)‖ ^ 2 = L ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      nlinarith
    have hnum1 : ‖(s + ρ * Complex.I : ℂ)‖ = L := by nlinarith [norm_nonneg (s + ρ * Complex.I : ℂ)]
    dsimp only [u]
    rw [norm_mul, norm_div, hnum1, Complex.norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hL_pos, show ‖(d : ℂ) - z₀‖ = L from rfl]
    field_simp
  have hdz_conj : ((d : ℂ) - z₀) * conj u = (s - ρ * Complex.I : ℂ) := by
    have hL2 : ((d : ℂ) - z₀) * conj ((d : ℂ) - z₀) = ((L : ℂ) ^ 2) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    dsimp only [u]
    simp only [map_mul, map_div₀, map_pow, Complex.conj_ofReal]
    have hconj_num : conj ((s : ℂ) + (ρ : ℂ) * Complex.I) = (s : ℂ) - (ρ : ℂ) * Complex.I := by
      simp [map_add, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
    calc ((d : ℂ) - z₀) * (conj ((s : ℂ) + (ρ : ℂ) * Complex.I) /
            (L : ℂ) ^ 2 * conj ((d : ℂ) - z₀))
        = (((d : ℂ) - z₀) * conj ((d : ℂ) - z₀)) *
            (conj ((s : ℂ) + (ρ : ℂ) * Complex.I) / ((L : ℂ) ^ 2)) := by ring
      _ = ((L : ℂ) ^ 2) * (((s : ℂ) - (ρ : ℂ) * Complex.I) / ((L : ℂ) ^ 2)) := by
          rw [hL2, hconj_num]
      _ = (s : ℂ) - (ρ : ℂ) * Complex.I := by field_simp
  have hnorm₁ : ‖z₁‖ = 1 := by
    have hsq : ‖z₁‖ ^ 2 = 1 := by
      rw [hz₁_def, norm_sub_sq_real]
      simp only [inner_smul_right, norm_smul, Real.norm_eq_abs, hu_norm, hz₀, mul_one, one_pow]
      ring_nf
      rw [sq_abs]
      ring
    nlinarith [norm_nonneg z₁]
  have hne₁ : z₁ ≠ z₀ := by
    intro h
    have h0 : (2 * inner ℝ z₀ u : ℝ) • u = 0 := by
      have : z₀ - (2 * inner ℝ z₀ u : ℝ) • u = z₀ := h
      exact sub_eq_zero.mp (by linear_combination -this)
    rcases smul_eq_zero.mp h0 with h2 | hu0
    · have hin : inner ℝ z₀ u = 0 := by linarith
      have hre : (z₀ * conj u).re = 0 := by
        have h1 : inner ℝ z₀ u = (z₀ * conj u).re := by
          simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
        linarith
      have hnorm_prod : ‖z₀ * conj u‖ = 1 := by
        rw [norm_mul, hz₀, Complex.norm_conj, hu_norm, mul_one]
      have him_abs : |(z₀ * conj u).im| = 1 := by
        have hsq : (z₀ * conj u).re ^ 2 + (z₀ * conj u).im ^ 2 = 1 := by
          simpa [Complex.normSq_apply, sq] using
            (by rw [Complex.normSq_eq_norm_sq, hnorm_prod]; norm_num : Complex.normSq (z₀ * conj u) = 1)
        rw [hre, zero_pow two_ne_zero, zero_add] at hsq
        rw [← sq_abs ((z₀ * conj u).im)] at hsq
        nlinarith [abs_nonneg (z₀ * conj u).im]
      have him_eq : (z₀ * conj u).im = d * (conj u).im + ρ := by
        have hsub : z₀ * conj u = (d : ℂ) * conj u - ((d : ℂ) - z₀) * conj u := by ring
        rw [hsub, hdz_conj]
        simp [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_im]
      have hcu_le : |(conj u).im| ≤ 1 := by
        calc |(conj u).im| ≤ ‖conj u‖ := Complex.abs_im_le_norm _
          _ = 1 := by rw [Complex.norm_conj, hu_norm]
      have hle : |(z₀ * conj u).im| ≤ d + ρ := by
        rw [him_eq]
        calc |d * (conj u).im + ρ| ≤ |d * (conj u).im| + |ρ| := abs_add_le _ _
          _ = d * |(conj u).im| + ρ := by
            rw [abs_mul, abs_of_nonneg hd0, abs_of_pos hρ]
          _ ≤ d * 1 + ρ := by gcongr
          _ = d + ρ := by ring
      linarith
    · have : ‖u‖ = 0 := by rw [hu0, norm_zero]
      linarith
  have htan₁ : Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z₀, z₁] := by
    rw [isTangent_chord_iff hρ.le hne₁.symm]
    have hdiff : z₁ - z₀ = (-2 * inner ℝ z₀ u : ℝ) • u := by
      rw [hz₁_def, sub_sub_cancel_left, ← neg_smul]
      congr 1; ring
    rw [hdiff, Complex.real_smul, map_mul, Complex.conj_ofReal, ← mul_assoc,
      mul_comm ((d : ℂ) - z₀), mul_assoc, Complex.im_ofReal_mul, hdz_conj]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_zero, mul_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one, mul_pow, sq_abs]
    ring
  have hz₀_ne : z₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₀]; norm_num)
  have hz₀_conj : conj z₀ = z₀⁻¹ := by
    apply mul_left_cancel₀ hz₀_ne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₀, mul_inv_cancel₀ hz₀_ne]
    norm_num
  have hlam1 : (1 + (d : ℂ) ^ 2) - 2 * (d : ℂ) * z₀ ≠ 0 := by
    have h := one_sub_lam_mul_ne_zero hd0 hd1 hz₀
    have hc : (1 + (d : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : 1 + d ^ 2 ≠ 0)
    intro h0; apply h
    calc (1 : ℂ) - ((2 * d / (1 + d ^ 2) : ℝ) : ℂ) * z₀
        = ((1 + (d : ℂ) ^ 2) - 2 * (d : ℂ) * z₀) / (1 + (d : ℂ) ^ 2) := by
          push_cast; field_simp
      _ = 0 := by rw [h0, zero_div]
  have hlam2 : (1 + (d : ℂ) ^ 2) * z₀ - 2 * (d : ℂ) ≠ 0 := by
    intro h0
    have h1 : (((1 + d ^ 2 : ℝ) : ℂ) * z₀) = ((2 * d : ℝ) : ℂ) := by
      push_cast; exact sub_eq_zero.mp h0
    have h2 := congrArg norm h1
    rw [norm_mul, hz₀, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h2
    nlinarith
  have hd1' : 1 - (d : ℂ) * z₀ ≠ 0 := by
    intro h0
    have h1 : (d : ℂ) * z₀ = 1 := sub_eq_zero.mp h0 |>.symm
    have h2 := congrArg norm h1
    rw [norm_mul, hz₀, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0,
      norm_one] at h2
    linarith
  have hd2' : z₀ - (d : ℂ) ≠ 0 := by
    intro h0
    have h1 : z₀ = (d : ℂ) := sub_eq_zero.mp h0
    have h2 := congrArg norm h1
    rw [hz₀, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hd0] at h2
    linarith
  have hd3' : 1 + (d : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (by positivity : 1 + d ^ 2 ≠ 0)
  have hFuss_c : (1 - (d : ℂ) ^ 2) ^ 2 = 2 * (ρ : ℂ) ^ 2 * (1 + (d : ℂ) ^ 2) := by
    exact_mod_cast hFuss
  have hs_c : (s : ℂ) ^ 2 = ((d : ℂ) - z₀) * ((d : ℂ) - z₀⁻¹) - (ρ : ℂ) ^ 2 := by
    have hL2_c : ((L : ℂ) ^ 2) = ((d : ℂ) - z₀) * ((d : ℂ) - z₀⁻¹) := by
      have h1 : ((L : ℂ) ^ 2) = ((d : ℂ) - z₀) * conj ((d : ℂ) - z₀) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
      rw [h1, map_sub, Complex.conj_ofReal, hz₀_conj]
    rw [← hL2_c]
    exact_mod_cast hs_sq
  have hz₁_eq : z₁ = -z₀ * ((((1 - (d : ℂ) * z₀) * (z₀ - d) - 2 * (ρ : ℂ) ^ 2 * z₀) / z₀) +
      (2 * Complex.I * ρ) * s) / (1 - (d : ℂ) * z₀) ^ 2 := by
    have h2in : ((2 * inner ℝ z₀ u : ℝ) : ℂ) = z₀ * conj u + conj z₀ * u := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
    have hzu : z₀ * conj u * u = z₀ := by
      have h1 : ((d : ℂ) - z₀) * conj u * u = ((d : ℂ) - z₀) := by
        have hL2_c : ((L : ℂ) ^ 2) = ((s : ℂ) ^ 2 + (ρ : ℂ) ^ 2) := by
          exact_mod_cast (by linarith : L ^ 2 = s ^ 2 + ρ ^ 2)
        rw [hdz_conj]
        dsimp only [u]
        have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
        calc ((s : ℂ) - ρ * Complex.I) * (((s : ℂ) + ρ * Complex.I) / (L : ℂ) ^ 2 * ((d : ℂ) - z₀))
            = (((s : ℂ) ^ 2 + (ρ : ℂ) ^ 2) / (L : ℂ) ^ 2) * ((d : ℂ) - z₀) := by
              have hi : Complex.I ^ 2 = -1 := Complex.I_sq
              field_simp; linear_combination -((d : ℂ) - z₀) * ρ ^ 2 * hi
          _ = ((d : ℂ) - z₀) := by rw [← hL2_c, div_self (pow_ne_zero 2 hL_ne), one_mul]
      have hu_norm_c : u * conj u = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
      calc z₀ * conj u * u = z₀ * (u * conj u) := by ring
        _ = z₀ * 1 := by rw [hu_norm_c]
        _ = z₀ := mul_one z₀
    have hz₁_u : z₁ = -z₀⁻¹ * u ^ 2 := by
      rw [hz₁_def, Complex.real_smul, h2in, hz₀_conj]
      linear_combination -hzu
    rw [hz₁_u]
    dsimp only [u]
    have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
    have hL2_c : ((L : ℂ) ^ 2) = ((1 - (d : ℂ) * z₀) * (z₀ - d) / z₀) := by
      have h1 : ((L : ℂ) ^ 2) = ((d : ℂ) - z₀) * ((d : ℂ) - z₀⁻¹) := by
        have h2 : ((L : ℂ) ^ 2) = ((d : ℂ) - z₀) * conj ((d : ℂ) - z₀) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [h2, map_sub, Complex.conj_ofReal, hz₀_conj]
      rw [h1]; field_simp; ring
    rw [hL2_c]
    have hs2 : ((s : ℂ) + ρ * Complex.I) ^ 2 =
        (s : ℂ) ^ 2 - (ρ : ℂ) ^ 2 + 2 * Complex.I * ρ * s := by
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      calc ((s : ℂ) + ρ * Complex.I) ^ 2
          = (s : ℂ) ^ 2 + 2 * (s : ℂ) * (ρ * Complex.I) + (ρ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
        _ = _ := by rw [hi]; ring
    rw [mul_pow, div_pow, hs2, hs_c]
    field_simp
    ring
  have hz₂_eq : z₂ = (2 * (d : ℂ) - (1 + (d : ℂ) ^ 2) * z₀) / ((1 + (d : ℂ) ^ 2) - 2 * (d : ℂ) * z₀) := by
    dsimp only [z₂, mobiusInv]
    push_cast
    field_simp
  have hstep := step_to_inv_complex' d ρ z₀ s hz₀_ne hFuss_c hs_c hd1' hd2' hd3' hlam1 hlam2
  dsimp only at hstep
  have hz₁c_norm : ‖z₁‖ = 1 := hnorm₁
  have hz₁_conj : conj z₁ = z₁⁻¹ := by
    have hz₁_ne : z₁ ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm₁]; norm_num)
    apply mul_left_cancel₀ hz₁_ne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm₁, mul_inv_cancel₀ hz₁_ne]
    norm_num
  have hz₁_inv : z₁⁻¹ = -z₀ * ((((1 - (d : ℂ) * z₀) * (z₀ - d) - 2 * (ρ : ℂ) ^ 2 * z₀) / z₀) -
      (2 * Complex.I * ρ) * s) / (z₀ - d) ^ 2 := by
    rw [hz₁_eq]
    have hprod : ((((1 - (d : ℂ) * z₀) * (z₀ - d) - 2 * (ρ : ℂ) ^ 2 * z₀) / z₀) + 2 * Complex.I * ρ * s) *
        ((((1 - (d : ℂ) * z₀) * (z₀ - d) - 2 * (ρ : ℂ) ^ 2 * z₀) / z₀) - 2 * Complex.I * ρ * s) =
        ((1 - (d : ℂ) * z₀) * (z₀ - d) / z₀) ^ 2 := by
      have hi : Complex.I ^ 2 = -1 := Complex.I_sq
      calc _ = (((1 - (d : ℂ) * z₀) * (z₀ - d) / z₀ - 2 * ρ ^ 2) ^ 2 + 4 * ρ ^ 2 * s ^ 2) := by
            field_simp; linear_combination -4 * (ρ : ℂ) ^ 2 * (s : ℂ) ^ 2 * z₀ ^ 2 * hi
        _ = _ := by rw [hs_c]; field_simp; ring
    apply mul_left_cancel₀ (show (-z₀ * ((((1 - (d : ℂ) * z₀) * (z₀ - d) - 2 * (ρ : ℂ) ^ 2 * z₀) / z₀) +
        2 * Complex.I * ρ * s) / (1 - (d : ℂ) * z₀) ^ 2) ≠ 0 from by rw [← hz₁_eq]; exact norm_ne_zero_iff.mp (by rw [hnorm₁]; norm_num))
    rw [mul_inv_cancel₀ (by rw [← hz₁_eq]; exact norm_ne_zero_iff.mp (by rw [hnorm₁]; norm_num))]
    rw [div_mul_div_comm, mul_mul_mul_comm, neg_mul_neg, ← sq, hprod, ← mul_pow]
    have h1 : z₀ * ((1 - (d : ℂ) * z₀) * (z₀ - d) / z₀) = (1 - (d : ℂ) * z₀) * (z₀ - d) := by field_simp
    rw [h1, mul_pow, div_self (mul_ne_zero (pow_ne_zero 2 hd1') (pow_ne_zero 2 hd2'))]
  have hz₂_norm : ‖z₂‖ = 1 := mobiusInv_norm hd0 hd1 hz₀
  have hz₂_ne : z₂ ≠ 0 := norm_ne_zero_iff.mp (by rw [hz₂_norm]; norm_num)
  have hz₂_conj : conj z₂ = z₂⁻¹ := by
    apply mul_left_cancel₀ hz₂_ne
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz₂_norm, mul_inv_cancel₀ hz₂_ne]
    norm_num
  have hz₂_inv : z₂⁻¹ = (2 * (d : ℂ) * z₀ - (1 + (d : ℂ) ^ 2)) / ((1 + (d : ℂ) ^ 2) * z₀ - 2 * (d : ℂ)) := by
    rw [hz₂_eq]
    have hnum_ne : 2 * (d : ℂ) - (1 + (d : ℂ) ^ 2) * z₀ ≠ 0 := by
      intro h0
      have h1 : (1 + (d : ℂ) ^ 2) * z₀ = 2 * (d : ℂ) := (sub_eq_zero.mp h0).symm
      exact hlam2 (sub_eq_zero.mpr h1)
    field_simp
    ring
  have hne₁₂ : z₁ ≠ z₂ := by
    intro h12
    have h20 : z₂ ≠ z₀ := by rw [← h12]; exact hne₁
    have htan₂₀ : ((d - z₀) * conj (z₂ - z₀)).im ^ 2 = ρ ^ 2 * ‖z₂ - z₀‖ ^ 2 := by
      rw [← h12]
      exact (isTangent_chord_iff hρ.le hne₁.symm).mp htan₁
    set lam : ℝ := 2 * d / (1 + d ^ 2)
    have hcol : ((z₀ - (lam : ℂ)) * conj (z₂ - z₀)).im = 0 := by
      have hlam_eq : (z₂ - (lam : ℂ)) * conj (z₀ - (lam : ℂ)) =
          ((-(1 - lam ^ 2) : ℝ) : ℂ) := by
        dsimp only [z₂, mobiusInv, lam]
        rw [map_sub, Complex.conj_ofReal, hz₀_conj]
        have hdz := one_sub_lam_mul_ne_zero hd0 hd1 hz₀
        push_cast; field_simp; ring
      have hprod : (z₀ - (lam : ℂ)) * conj (z₂ - z₀) =
          ((-(1 - lam ^ 2) - ‖z₀ - (lam : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : z₂ - z₀ = (z₂ - (lam : ℂ)) - (z₀ - (lam : ℂ)) := by ring
        have h3 : (z₀ - (lam : ℂ)) * conj (z₀ - (lam : ℂ)) =
            ((‖z₀ - (lam : ℂ)‖ : ℂ) ^ 2) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
        rw [h1, map_sub, mul_sub, h3]
        have h2 : (z₀ - (lam : ℂ)) * conj (z₂ - (lam : ℂ)) =
            conj ((z₂ - (lam : ℂ)) * conj (z₀ - (lam : ℂ))) := by
          rw [map_mul, Complex.conj_conj, mul_comm]
        rw [h2, hlam_eq, Complex.conj_ofReal]
        push_cast
        ring
      rw [hprod, Complex.ofReal_im]
    have him_eq : ((d - z₀) * conj (z₂ - z₀)).im = ((d - lam : ℝ) * conj (z₂ - z₀)).im := by
      have h1 : (d : ℂ) - z₀ = ((d - lam : ℝ) : ℂ) - (z₀ - (lam : ℂ)) := by push_cast; ring
      rw [h1, sub_mul, Complex.sub_im, hcol, sub_zero]
    have hle : ρ * ‖z₂ - z₀‖ ≤ |d - lam| * ‖z₂ - z₀‖ := by
      have h1 : |((d - z₀) * conj (z₂ - z₀)).im| = ρ * ‖z₂ - z₀‖ := by
        have := congrArg Real.sqrt htan₂₀
        rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le,
          Real.sqrt_sq (norm_nonneg _)] at this
        exact this
      rw [← h1, him_eq]
      calc |((d - lam : ℝ) * conj (z₂ - z₀)).im|
          = |(d - lam) * (conj (z₂ - z₀)).im| := by rw [Complex.im_ofReal_mul]
        _ = |d - lam| * |(conj (z₂ - z₀)).im| := abs_mul _ _
        _ ≤ |d - lam| * ‖conj (z₂ - z₀)‖ := by gcongr; exact Complex.abs_im_le_norm _
        _ = |d - lam| * ‖z₂ - z₀‖ := by rw [Complex.norm_conj]
    have hnorm_pos : 0 < ‖z₂ - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h20)
    have hρ_le : ρ ≤ |d - lam| := le_of_mul_le_mul_right hle hnorm_pos
    have hsq_lt : (d - lam) ^ 2 < ρ ^ 2 := by
      have hρ2 : ρ ^ 2 = (1 - d ^ 2) ^ 2 / (2 * (1 + d ^ 2)) := by field_simp; linarith
      have hd_lam : (d - lam) ^ 2 = d ^ 2 * (1 - d ^ 2) ^ 2 / (1 + d ^ 2) ^ 2 := by
        dsimp only [lam]; field_simp; ring
      rw [hρ2, hd_lam]
      have hnum_pos : 0 < (1 - d ^ 2) ^ 2 := pow_pos (by nlinarith) 2
      have hden_pos : 0 < 2 * (1 + d ^ 2) ^ 2 := by positivity
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hdiff_pos : 0 < (1 - d ^ 2) ^ 3 * (1 + d ^ 2) := by
        have : 0 < 1 - d ^ 2 := by nlinarith
        positivity
      have hident : (1 - d ^ 2) ^ 2 * (1 + d ^ 2) ^ 2 -
          d ^ 2 * (1 - d ^ 2) ^ 2 * (2 * (1 + d ^ 2)) = (1 - d ^ 2) ^ 3 * (1 + d ^ 2) := by ring
      linarith
    have hsq_le : ρ ^ 2 ≤ (d - lam) ^ 2 := by
      rw [← sq_abs (d - lam)]
      nlinarith [abs_nonneg (d - lam)]
    linarith
  have htan₂ : Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z₁, z₂] := by
    rw [isTangent_chord_iff hρ.le hne₁₂]
    have hA_eq : (((d : ℂ) - z₁) * conj (z₂ - z₁) -
        ((d : ℂ) - conj z₁) * (z₂ - z₁)) / (2 * Complex.I) =
        (((d : ℂ) - z₁) * conj (z₂ - z₁)).im := by
      have hconj_A : ((d : ℂ) - conj z₁) * (z₂ - z₁) =
          conj (((d : ℂ) - z₁) * conj (z₂ - z₁)) := by
        simp [map_mul, map_sub, Complex.conj_ofReal]
      rw [hconj_A, Complex.sub_conj]
      push_cast
      field_simp
    have hnorm_eq : (z₂ - z₁) * conj (z₂ - z₁) = ((‖z₂ - z₁‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← hz₁_eq, ← hz₁_inv, ← hz₂_eq, ← hz₂_inv, ← hz₁_conj, ← hz₂_conj] at hstep
    have hstep' : ((((d : ℂ) - z₁) * conj (z₂ - z₁) -
        ((d : ℂ) - conj z₁) * (z₂ - z₁)) / (2 * Complex.I)) ^ 2 =
        (ρ : ℂ) ^ 2 * ((z₂ - z₁) * conj (z₂ - z₁)) := by
      simpa only [map_sub, mul_assoc] using hstep
    rw [hA_eq, hnorm_eq] at hstep'
    exact_mod_cast hstep'
  exact ⟨hnorm₁, hne₁, hne₁₂, htan₁, htan₂⟩

private lemma mobiusInv_involutive {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 1)
    {z : ℂ} (hz : ‖z‖ = 1) : mobiusInv d (mobiusInv d z) = z := by
  have hdz := one_sub_lam_mul_ne_zero hd0 hd1 hz
  have hz' := mobiusInv_norm hd0 hd1 hz
  have hdz2 := one_sub_lam_mul_ne_zero hd0 hd1 hz'
  set lam : ℂ := ((2 * d / (1 + d ^ 2) : ℝ) : ℂ)
  have hdz' : 1 - lam * z ≠ 0 := hdz
  have hdz2' : 1 - lam * ((lam - z) / (1 - lam * z)) ≠ 0 := hdz2
  have hc : 1 - lam ^ 2 ≠ 0 := by
    have hlam2 : (2 * d / (1 + d ^ 2)) ^ 2 < 1 := by
      have h1 : 0 ≤ 2 * d / (1 + d ^ 2) := by positivity
      have h2 : 2 * d / (1 + d ^ 2) < 1 := by rw [div_lt_one (by positivity)]; nlinarith
      nlinarith
    have : (1 - (2 * d / (1 + d ^ 2)) ^ 2 : ℝ) ≠ 0 := by linarith
    dsimp only [lam]
    exact_mod_cast this
  change (lam - (lam - z) / (1 - lam * z)) / (1 - lam * ((lam - z) / (1 - lam * z))) = z
  field_simp
  have h_inv : (1 - lam ^ 2) * (1 - lam ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hc
  linear_combination z * h_inv

/-- **Poncelet's Closure Theorem for Bicentric Quadrilaterals (`n = 4`)**:
If two circles `Sphere O R` (`R > 0`) and `Sphere I r` (`r > 0`) with `‖I - O‖ < R`
satisfy Fuss's bicentric quadrilateral relation
`(R ^ 2 - ‖I - O‖ ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + ‖I - O‖ ^ 2)`,
then for *every* starting point `P₀` on `Sphere O R`, there exist `P₁, P₂, P₃` on `Sphere O R`
forming a nondegenerate 4-gon `(P₀, P₁, P₂, P₃)` whose four sides `P₀P₁`, `P₁P₂`, `P₂P₃`,
and `P₃P₀` are all tangent to `Sphere I r`. -/
theorem poncelet_quadrilateral {O I : ℂ} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hIO : ‖I - O‖ < R)
    (hFuss : (R ^ 2 - ‖I - O‖ ^ 2) ^ 2 = 2 * r ^ 2 * (R ^ 2 + ‖I - O‖ ^ 2)) :
    ∀ P₀ ∈ (⟨O, R⟩ : EuclideanGeometry.Sphere ℂ),
      ∃ P₁ P₂ P₃ : ℂ,
        P₁ ∈ (⟨O, R⟩ : EuclideanGeometry.Sphere ℂ) ∧
        P₂ ∈ (⟨O, R⟩ : EuclideanGeometry.Sphere ℂ) ∧
        P₃ ∈ (⟨O, R⟩ : EuclideanGeometry.Sphere ℂ) ∧
        P₀ ≠ P₁ ∧ P₁ ≠ P₂ ∧ P₂ ≠ P₃ ∧ P₃ ≠ P₀ ∧
        Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₀, P₁] ∧
        Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₁, P₂] ∧
        Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₂, P₃] ∧
        Sphere.IsTangent ⟨I, r⟩ line[ℝ, P₃, P₀] := by
  intro P₀ hP₀
  set d : ℝ := ‖I - O‖ / R
  set ρ : ℝ := r / R
  have hd0 : 0 ≤ d := div_nonneg (norm_nonneg _) hR.le
  have hd1 : d < 1 := (div_lt_one hR).mpr hIO
  have hρ : 0 < ρ := div_pos hr hR
  have hFuss_unit : (1 - d ^ 2) ^ 2 = 2 * ρ ^ 2 * (1 + d ^ 2) := by
    dsimp only [d, ρ]; field_simp; exact hFuss
  set e₀ : ℂ := if I = O then 1 else (I - O) / (‖I - O‖ : ℂ)
  have he₀ : ‖e₀‖ = 1 := by
    by_cases h : I = O
    · simp [e₀, h]
    · simp only [e₀, h, ↓reduceIte, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
  have hI_eq : I = O + ((R : ℂ) * e₀) * (d : ℂ) := by
    by_cases h : I = O
    · simp [d, e₀, h]
    · have hno : (‖I - O‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
      simp only [d, e₀, h, ↓reduceIte]
      push_cast; field_simp; ring
  have hRe₀_ne : (R : ℂ) * e₀ ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne') (norm_ne_zero_iff.mp (by rw [he₀]; norm_num))
  set z₀ : ℂ := (P₀ - O) / ((R : ℂ) * e₀)
  have hz₀ : ‖z₀‖ = 1 := by
    rw [mem_sphere, dist_eq_norm] at hP₀
    dsimp only [z₀]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, he₀, mul_one,
      hP₀, div_self hR.ne']
  obtain ⟨hz₁, hne₀₁, hne₁₂, htan₀₁, htan₁₂⟩ :=
    ponceletStep_props hd0 hd1 hρ hFuss_unit hz₀
  set z₁ := ponceletStep d ρ z₀
  set z₂ := mobiusInv d z₀
  set z₃ := mobiusInv d z₁
  have hz₂ : ‖z₂‖ = 1 := mobiusInv_norm hd0 hd1 hz₀
  have hz₃ : ‖z₃‖ = 1 := mobiusInv_norm hd0 hd1 hz₁
  have hne₂₃ : z₂ ≠ z₃ := mobiusInv_ne hd0 hd1 hz₀ hz₁ hne₀₁.symm
  have hinv₂ : mobiusInv d z₂ = z₀ := mobiusInv_involutive hd0 hd1 hz₀
  have hne₃₀ : z₃ ≠ z₀ := by
    rw [← hinv₂]
    exact mobiusInv_ne hd0 hd1 hz₁ hz₂ hne₁₂
  have htan₂₃ : Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z₂, z₃] :=
    isTangent_mobiusInv hd0 hd1 hρ.le hFuss_unit hz₀ hz₁ hne₀₁.symm htan₀₁
  have htan₃₀ : Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, z₃, z₀] := by
    rw [← hinv₂]
    exact isTangent_mobiusInv hd0 hd1 hρ.le hFuss_unit hz₁ hz₂ hne₁₂ htan₁₂
  have scale_tan : ∀ {a b : ℂ}, a ≠ b →
      Sphere.IsTangent ⟨(d : ℂ), ρ⟩ line[ℝ, a, b] →
      Sphere.IsTangent ⟨I, r⟩ line[ℝ, O + (R : ℂ) * e₀ * a, O + (R : ℂ) * e₀ * b] := by
    intro a b hab htab
    rw [isTangent_chord_iff hr.le (by intro h; apply hab; exact mul_left_cancel₀ hRe₀_ne (by linear_combination h))]
    rw [isTangent_chord_iff hρ.le hab] at htab
    have h1 : (I - (O + (R : ℂ) * e₀ * a)) * conj ((O + (R : ℂ) * e₀ * b) - (O + (R : ℂ) * e₀ * a)) =
        (((R ^ 2 : ℝ) : ℂ)) * (((d : ℂ) - a) * conj (b - a)) := by
      have hmul : ((R : ℂ) * e₀) * conj ((R : ℂ) * e₀) = (((R ^ 2 : ℝ) : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hR, he₀, mul_one]
      have hsub : (O + (R : ℂ) * e₀ * b) - (O + (R : ℂ) * e₀ * a) = (R : ℂ) * e₀ * (b - a) := by ring
      calc (I - (O + (R : ℂ) * e₀ * a)) * conj ((O + (R : ℂ) * e₀ * b) - (O + (R : ℂ) * e₀ * a))
          = ((R : ℂ) * e₀ * ((d : ℂ) - a)) * (conj ((R : ℂ) * e₀) * conj (b - a)) := by
            rw [hI_eq, hsub]; simp only [map_mul]; ring
        _ = (((R : ℂ) * e₀) * conj ((R : ℂ) * e₀)) * (((d : ℂ) - a) * conj (b - a)) := by ring
        _ = _ := by rw [hmul]
    rw [h1, Complex.im_ofReal_mul]
    have hnorm_ab : ‖(O + (R : ℂ) * e₀ * b) - (O + (R : ℂ) * e₀ * a)‖ ^ 2 = R ^ 2 * ‖b - a‖ ^ 2 := by
      have hsub : (O + (R : ℂ) * e₀ * b) - (O + (R : ℂ) * e₀ * a) = (R : ℂ) * e₀ * (b - a) := by ring
      rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, he₀, mul_one]
      ring
    rw [hnorm_ab, mul_pow, htab]
    have hr_eq : r = R * ρ := by dsimp only [ρ]; field_simp
    rw [hr_eq]; ring
  have hP₀_eq : P₀ = O + (R : ℂ) * e₀ * z₀ := by
    dsimp only [z₀]
    rw [mul_div_cancel₀ _ hRe₀_ne]
    ring
  refine ⟨O + (R : ℂ) * e₀ * z₁, O + (R : ℂ) * e₀ * z₂, O + (R : ℂ) * e₀ * z₃,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, he₀, hz₁, mul_one, mul_one]
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, he₀, hz₂, mul_one, mul_one]
  · rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, he₀, hz₃, mul_one, mul_one]
  · intro h; apply hne₀₁.symm; rw [hP₀_eq] at h; exact mul_left_cancel₀ hRe₀_ne (by linear_combination h)
  · intro h; apply hne₁₂; exact mul_left_cancel₀ hRe₀_ne (by linear_combination h)
  · intro h; apply hne₂₃; exact mul_left_cancel₀ hRe₀_ne (by linear_combination h)
  · intro h; apply hne₃₀; rw [hP₀_eq] at h; exact mul_left_cancel₀ hRe₀_ne (by linear_combination h)
  · rw [hP₀_eq]; exact scale_tan hne₀₁.symm htan₀₁
  · exact scale_tan hne₁₂ htan₁₂
  · exact scale_tan hne₂₃ htan₂₃
  · rw [hP₀_eq]; exact scale_tan hne₃₀ htan₃₀

end PonceletClosure
