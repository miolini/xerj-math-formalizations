module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Pitot's Theorem (and Steiner–Pitot Converse)

This file formalizes **Pitot's theorem** characterizing tangential quadrilaterals:

* `Pitot.pitot_theorem`: **Forward direction** in any real inner product space `E`:
  if a circle of center `I` and radius `r` is tangent to the four side segments
  `AB, BC, CD, DA` at `T₁ ∈ segment ℝ A B`, `T₂ ∈ segment ℝ B C`, `T₃ ∈ segment ℝ C D`,
  `T₄ ∈ segment ℝ D A` (`dist T_k I = r` and `T_k - I` orthogonal to the corresponding side),
  then `dist A B + dist C D = dist B C + dist D A`.
* `Pitot.signedArea2`: twice the signed area of a triangle in `EuclideanSpace ℝ (Fin 2)`.
* `Pitot.steiner_pitot_converse`: **Converse (Steiner–Pitot)** in `EuclideanSpace ℝ (Fin 2)`:
  if `A B C D` is a strictly convex (counterclockwise) quadrilateral with
  `dist A B + dist C D = dist B C + dist D A`, then there exist an incenter `I`, an inradius
  `r > 0`, and four tangency points `T₁ ∈ segment ℝ A B`, `T₂ ∈ segment ℝ B C`,
  `T₃ ∈ segment ℝ C D`, `T₄ ∈ segment ℝ D A` such that `dist T_k I = r` and `T_k - I` is
  orthogonal to each side.
* `Pitot.pitot_iff`: full iff characterization for strictly convex quadrilaterals in
  `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Pitot

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private lemma dist_add_dist_of_mem_segment {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X Y T : E} (hT : T ∈ segment ℝ X Y) :
    dist X T + dist T Y = dist X Y := by
  rw [segment_eq_image'] at hT
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hT
  have h1 : X - (X + t • (Y - X)) = -(t • (Y - X)) := by abel
  have h2 : (X + t • (Y - X)) - Y = -((1 - t) • (Y - X)) := by
    rw [sub_smul, one_smul]; abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2, norm_neg, norm_neg,
    norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg (sub_nonneg.mpr ht1),
    norm_sub_rev]
  ring

private lemma tangent_sq_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y I T : E} {r : ℝ} (hT : T ∈ segment ℝ X Y) (hdist : dist T I = r)
    (horth : inner ℝ (T - I) (Y - X) = 0) :
    dist X T ^ 2 + r ^ 2 = dist X I ^ 2 := by
  rw [segment_eq_image'] at hT
  obtain ⟨t, _, rfl⟩ := hT
  have hXT : X - (X + t • (Y - X)) = (-t) • (Y - X) := by rw [neg_smul]; abel
  have horth' : inner ℝ (X - (X + t • (Y - X))) ((X + t • (Y - X)) - I) = 0 := by
    rw [hXT, inner_smul_left, real_inner_comm, horth, mul_zero]
  have hadd : X - I = (X - (X + t • (Y - X))) + ((X + t • (Y - X)) - I) := by abel
  rw [dist_eq_norm, dist_eq_norm, ← hdist, dist_eq_norm, hadd, norm_add_sq_real, horth']
  ring

private lemma tangent_eq_of_shared_vertex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V X Y I T₁ T₂ : E} {r : ℝ}
    (hT₁ : T₁ ∈ segment ℝ V X) (hT₂ : T₂ ∈ segment ℝ V Y)
    (hd₁ : dist T₁ I = r) (hd₂ : dist T₂ I = r)
    (ho₁ : inner ℝ (T₁ - I) (X - V) = 0) (ho₂ : inner ℝ (T₂ - I) (Y - V) = 0) :
    dist V T₁ = dist V T₂ := by
  have h1 := tangent_sq_eq hT₁ hd₁ ho₁
  have h2 := tangent_sq_eq hT₂ hd₂ ho₂
  have hsq : dist V T₁ ^ 2 = dist V T₂ ^ 2 := by linarith
  nlinarith [dist_nonneg (x := V) (y := T₁), dist_nonneg (x := V) (y := T₂),
    sq_nonneg (dist V T₁ - dist V T₂)]

private def rot90 (v : P2) : P2 :=
  WithLp.toLp 2 ![-v 1, v 0]

private lemma rot90_zero (v : P2) : (rot90 v) 0 = -v 1 := rfl
private lemma rot90_one (v : P2) : (rot90 v) 1 = v 0 := rfl

private lemma inner_p2 (u v : P2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_p2 (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have := real_inner_self_eq_norm_sq u
  rw [inner_p2] at this
  linarith

private lemma inner_rot90_self (v : P2) : inner ℝ (rot90 v) v = 0 := by
  rw [inner_p2, rot90_zero, rot90_one]; ring

private lemma inner_self_rot90 (v : P2) : inner ℝ v (rot90 v) = 0 := by
  rw [real_inner_comm, inner_rot90_self]

private lemma inner_rot90_eq_det (u v : P2) :
    inner ℝ (rot90 u) v = u 0 * v 1 - u 1 * v 0 := by
  rw [inner_p2, rot90_zero, rot90_one]; ring

private lemma norm_rot90 (v : P2) : ‖rot90 v‖ = ‖v‖ := by
  have hsq : ‖rot90 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_p2, norm_sq_p2, rot90_zero, rot90_one]; ring
  nlinarith [norm_nonneg (rot90 v), norm_nonneg v, sq_nonneg (‖rot90 v‖ - ‖v‖)]

private lemma unit_decomp {e v : P2} (he : ‖e‖ = 1) :
    v = inner ℝ v e • e + inner ℝ (rot90 e) v • rot90 e := by
  have h1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
    have := norm_sq_p2 e; rw [he] at this; linarith
  ext i
  fin_cases i
  · change v 0 = inner ℝ v e * e 0 + inner ℝ (rot90 e) v * (rot90 e) 0
    rw [inner_p2, inner_rot90_eq_det, rot90_zero]
    linear_combination -v 0 * h1
  · change v 1 = inner ℝ v e * e 1 + inner ℝ (rot90 e) v * (rot90 e) 1
    rw [inner_p2, inner_rot90_eq_det, rot90_one]
    linear_combination -v 1 * h1

private lemma unit_inner_sq_add_det_sq {u v : P2} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    inner ℝ u v ^ 2 + inner ℝ (rot90 u) v ^ 2 = 1 := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by have := norm_sq_p2 u; rw [hu] at this; linarith
  have h2 : v 0 ^ 2 + v 1 ^ 2 = 1 := by have := norm_sq_p2 v; rw [hv] at this; linarith
  rw [inner_p2, inner_rot90_eq_det]
  have hid : (u 0 * v 0 + u 1 * v 1) ^ 2 + (u 0 * v 1 - u 1 * v 0) ^ 2 =
      (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
  rw [h1, h2, mul_one] at hid
  exact hid

private lemma norm_sq_rot90_add {e : P2} (he : ‖e‖ = 1) (r z : ℝ) :
    ‖r • rot90 e + z • e‖ ^ 2 = r ^ 2 + z ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_rot90, he, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    inner_smul_left, inner_smul_right, inner_rot90_self]
  ring

private lemma p2_eq_of_inner_basis {p₁ p₂ x y : P2}
    (hdet : p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 ≠ 0)
    (h1 : inner ℝ x p₁ = inner ℝ y p₁)
    (h2 : inner ℝ x p₂ = inner ℝ y p₂) : x = y := by
  rw [inner_p2, inner_p2] at h1 h2
  ext i
  fin_cases i
  · have : (x 0 - y 0) * (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) = 0 := by
      linear_combination p₂ 1 * h1 - p₁ 1 * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdet)
  · have : (x 1 - y 1) * (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) = 0 := by
      linear_combination -p₂ 0 * h1 + p₁ 0 * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hdet)

/-- If `p₁, p₂` are unit vectors with `det(p₂, p₁) > 0`, and `w` satisfies `⟨w, p₁⟩ = ⟨w, p₂⟩ = z`
and `⟨-rot90 p₁, w⟩ = r > 0`, then `z > 0`. -/
private lemma pos_of_equal_inner_unit {p₁ p₂ w : P2} {r z : ℝ}
    (hp₁ : ‖p₁‖ = 1) (hp₂ : ‖p₂‖ = 1)
    (hdet : 0 < p₂ 0 * p₁ 1 - p₂ 1 * p₁ 0)
    (hr : 0 < r)
    (h1 : inner ℝ w p₁ = z) (h2 : inner ℝ w p₂ = z)
    (hn : inner ℝ (-rot90 p₁) w = r ∨ inner ℝ (rot90 p₂) w = r) : 0 < z := by
  have hsq := unit_inner_sq_add_det_sq hp₁ hp₂
  have hdet_eq : inner ℝ (rot90 p₁) p₂ = -(p₂ 0 * p₁ 1 - p₂ 1 * p₁ 0) := by
    rw [inner_rot90_eq_det]; ring
  have hp12_pos : 0 < 1 + inner ℝ p₁ p₂ := by
    have hpos : 0 < inner ℝ (rot90 p₁) p₂ ^ 2 := by rw [hdet_eq, neg_sq]; positivity
    nlinarith
  have hw_eq : w = (z / (1 + inner ℝ p₁ p₂)) • (p₁ + p₂) := by
    apply p2_eq_of_inner_basis (by linarith : p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0 ≠ 0)
    · have hcomm : inner ℝ p₂ p₁ = inner ℝ p₁ p₂ := real_inner_comm p₁ p₂
      rw [h1, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hp₁, hcomm]
      simp only [one_pow, RCLike.conj_to_real]
      field_simp [hp12_pos.ne']
    · rw [h2, inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, hp₂]
      simp only [one_pow, RCLike.conj_to_real]
      field_simp [hp12_pos.ne']
      ring
  have hdiv : 0 < z / (1 + inner ℝ p₁ p₂) := by
    rcases hn with hn | hn
    · have hsum : inner ℝ (-rot90 p₁) (p₁ + p₂) = p₂ 0 * p₁ 1 - p₂ 1 * p₁ 0 := by
        rw [inner_add_right, inner_neg_left, inner_neg_left, inner_rot90_self, hdet_eq]
        ring
      rw [hw_eq, inner_smul_right, hsum] at hn
      exact pos_of_mul_pos_left (by linarith) hdet.le
    · have hsum : inner ℝ (rot90 p₂) (p₁ + p₂) = p₂ 0 * p₁ 1 - p₂ 1 * p₁ 0 := by
        rw [inner_add_right, inner_rot90_self, add_zero, inner_rot90_eq_det]
      rw [hw_eq, inner_smul_right, hsum] at hn
      exact pos_of_mul_pos_left (by linarith) hdet.le
  exact (div_pos_iff_of_pos_right hp12_pos).mp hdiv

/-- Intersection of the internal angle bisectors of `∠A` and `∠B`, giving `I`, `r > 0`,
`u > 0`, `v > 0` with `u + v = a` and feet `T₁, T₂, T₄` at distance `r` from `I`. -/
private lemma bisector_circle (A B eAB eBC eDA : P2) {a : ℝ}
    (ha : 0 < a) (hBA : B - A = a • eAB)
    (heAB : ‖eAB‖ = 1) (heBC : ‖eBC‖ = 1) (heDA : ‖eDA‖ = 1)
    (hs₁ : 0 < inner ℝ (rot90 eAB) (-eDA)) (hs₂ : 0 < inner ℝ (rot90 eAB) eBC) :
    ∃ (I : P2) (r u v : ℝ),
      0 < r ∧ 0 < u ∧ 0 < v ∧ u + v = a ∧
      (A + u • eAB) - I = (-r) • rot90 eAB ∧
      (B + v • eBC) - I = (-r) • rot90 eBC ∧
      (A + u • (-eDA)) - I = (-r) • rot90 eDA := by
  set c₁ := inner ℝ (-eDA) eAB
  set s₁ := inner ℝ (rot90 eAB) (-eDA)
  set c₂ := inner ℝ eBC eAB
  set s₂ := inner ℝ (rot90 eAB) eBC
  have hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    have := unit_inner_sq_add_det_sq heAB (by simp [heDA] : ‖-eDA‖ = 1)
    rwa [real_inner_comm] at this
  have hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    have := unit_inner_sq_add_det_sq heAB heBC
    rwa [real_inner_comm] at this
  have h1c₁ : 0 < 1 + c₁ := by nlinarith
  have h1c₂ : 0 < 1 - c₂ := by nlinarith
  set denom := (1 + c₁) * s₂ + (1 - c₂) * s₁
  have hdenom : 0 < denom := by positivity
  set t := a * s₂ / denom
  set s := a * s₁ / denom
  set r := t * s₁
  set u := t * (1 + c₁)
  set v := s * (1 - c₂)
  have hr : 0 < r := by positivity
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hr_eq : r = s * s₂ := by simp only [r, t, s]; ring
  have huv : u + v = a := by
    simp only [u, v, t, s]
    field_simp [hdenom.ne']
    dsimp [denom]; ring
  set I : P2 := A + u • eAB + r • rot90 eAB
  refine ⟨I, r, u, v, hr, hu, hv, huv, ?_, ?_, ?_⟩
  · simp [I, neg_smul]
  · -- `(B + v • eBC) - I = (-r) • rot90 eBC`
    have hIB : I - B = (-v) • eAB + r • rot90 eAB := by
      have : I - B = (u • eAB - (B - A)) + r • rot90 eAB := by simp [I]; abel
      rw [this, hBA, ← huv, add_smul]
      simp only [neg_smul]; abel
    have hde_eBC : eBC = c₂ • eAB + s₂ • rot90 eAB := unit_decomp heAB
    have hIB2 : I - B = s • (eBC - eAB) := by
      rw [hIB, hde_eBC, hr_eq]
      ext i
      simp only [v, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hsub : (B + v • eBC) - I = v • eBC - (I - B) := by abel
    rw [hsub, hIB2]
    have h1 : inner ℝ (v • eBC - s • (eBC - eAB)) eBC = 0 := by
      have hcomm : inner ℝ eAB eBC = c₂ := real_inner_comm eBC eAB
      rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_sub_left,
        real_inner_self_eq_norm_sq, heBC, hcomm]
      simp only [one_pow, RCLike.conj_to_real]
      dsimp [v]; ring
    have h2 : inner ℝ (rot90 eBC) (v • eBC - s • (eBC - eAB)) = -r := by
      have hn₂_eAB : inner ℝ (rot90 eBC) eAB = -s₂ := by
        simp only [s₂, inner_rot90_eq_det]; ring
      rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right,
        inner_rot90_self, hn₂_eAB, hr_eq]
      ring
    have hdecomp := unit_decomp (v := v • eBC - s • (eBC - eAB)) heBC
    rw [h1, h2, zero_smul, zero_add] at hdecomp
    exact hdecomp
  · -- `(A + u • (-eDA)) - I = (-r) • rot90 eDA`
    have hde_eDA : -eDA = c₁ • eAB + s₁ • rot90 eAB := unit_decomp heAB
    have hIA2 : I - A = t • (eAB + (-eDA)) := by
      have h1 : I - A = u • eAB + r • rot90 eAB := by dsimp [I]; abel
      rw [h1, hde_eDA]
      ext i
      simp only [u, r, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hsub : (A + u • (-eDA)) - I = u • (-eDA) - (I - A) := by abel
    rw [hsub, hIA2]
    have h1 : inner ℝ (u • (-eDA) - t • (eAB + (-eDA))) eDA = 0 := by
      have hc₁' : inner ℝ eAB eDA = -c₁ := by
        simp only [c₁, inner_neg_left, real_inner_comm]; ring
      rw [inner_sub_left, inner_smul_left, inner_neg_left, inner_smul_left, inner_add_left,
        inner_neg_left, real_inner_self_eq_norm_sq, heDA, hc₁']
      simp only [one_pow, RCLike.conj_to_real]
      dsimp [u]; ring
    have h2 : inner ℝ (rot90 eDA) (u • (-eDA) - t • (eAB + (-eDA))) = -r := by
      have hn₄_eAB : inner ℝ (rot90 eDA) eAB = s₁ := by
        simp only [s₁, inner_rot90_eq_det, PiLp.neg_apply]; ring
      rw [inner_sub_right, inner_smul_right, inner_neg_right, inner_smul_right, inner_add_right,
        inner_neg_right, inner_rot90_self, hn₄_eAB]
      dsimp [r]; ring
    have hdecomp := unit_decomp (v := u • (-eDA) - t • (eAB + (-eDA))) heDA
    rw [h1, h2, zero_smul, zero_add] at hdecomp
    exact hdecomp

public section

/-- Twice the signed area of the triangle `A B C` in `EuclideanSpace ℝ (Fin 2)`. -/
def signedArea2 (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)

/-- **Pitot's theorem (forward direction, arbitrary real inner product space)**:
If a circle of center `I` and radius `r` is tangent to the four side segments `AB, BC, CD, DA`
at points `T₁, T₂, T₃, T₄`, then `dist A B + dist C D = dist B C + dist D A`. -/
theorem pitot_theorem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D I T₁ T₂ T₃ T₄ : E) {r : ℝ}
    (hT₁ : T₁ ∈ segment ℝ A B) (hT₂ : T₂ ∈ segment ℝ B C)
    (hT₃ : T₃ ∈ segment ℝ C D) (hT₄ : T₄ ∈ segment ℝ D A)
    (hd₁ : dist T₁ I = r) (hd₂ : dist T₂ I = r) (hd₃ : dist T₃ I = r) (hd₄ : dist T₄ I = r)
    (ho₁ : inner ℝ (T₁ - I) (B - A) = 0) (ho₂ : inner ℝ (T₂ - I) (C - B) = 0)
    (ho₃ : inner ℝ (T₃ - I) (D - C) = 0) (ho₄ : inner ℝ (T₄ - I) (A - D) = 0) :
    dist A B + dist C D = dist B C + dist D A := by
  have hA : dist A T₁ = dist A T₄ :=
    tangent_eq_of_shared_vertex hT₁ (segment_symm ℝ D A ▸ hT₄) hd₁ hd₄ ho₁
      (by rw [← neg_sub A D, inner_neg_right, ho₄, neg_zero])
  have hB : dist B T₁ = dist B T₂ :=
    tangent_eq_of_shared_vertex (segment_symm ℝ A B ▸ hT₁) hT₂ hd₁ hd₂
      (by rw [← neg_sub B A, inner_neg_right, ho₁, neg_zero]) ho₂
  have hC : dist C T₂ = dist C T₃ :=
    tangent_eq_of_shared_vertex (segment_symm ℝ B C ▸ hT₂) hT₃ hd₂ hd₃
      (by rw [← neg_sub C B, inner_neg_right, ho₂, neg_zero]) ho₃
  have hD : dist D T₃ = dist D T₄ :=
    tangent_eq_of_shared_vertex (segment_symm ℝ C D ▸ hT₃) hT₄ hd₃ hd₄
      (by rw [← neg_sub D C, inner_neg_right, ho₃, neg_zero]) ho₄
  have hAB := dist_add_dist_of_mem_segment hT₁
  have hBC := dist_add_dist_of_mem_segment hT₂
  have hCD := dist_add_dist_of_mem_segment hT₃
  have hDA := dist_add_dist_of_mem_segment hT₄
  rw [dist_comm T₁ B] at hAB
  rw [dist_comm T₂ C] at hBC
  rw [dist_comm T₃ D] at hCD
  rw [dist_comm T₄ A] at hDA
  linarith

/-- **Steiner–Pitot converse theorem** in `EuclideanSpace ℝ (Fin 2)`:
If `A B C D` is a strictly convex counterclockwise quadrilateral
(`signedArea2 A B C > 0`, `signedArea2 B C D > 0`, `signedArea2 C D A > 0`,
`signedArea2 D A B > 0`) satisfying `dist A B + dist C D = dist B C + dist D A`, then there
exist an incenter `I`, an inradius `r > 0`, and four tangency points on the side segments
`AB, BC, CD, DA` forming an inscribed circle tangent to all four sides. -/
theorem steiner_pitot_converse (A B C D : EuclideanSpace ℝ (Fin 2))
    (hABC : 0 < signedArea2 A B C) (hBCD : 0 < signedArea2 B C D)
    (hCDA : 0 < signedArea2 C D A) (hDAB : 0 < signedArea2 D A B)
    (hpitot : dist A B + dist C D = dist B C + dist D A) :
    ∃ (I : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (T₁ T₂ T₃ T₄ : EuclideanSpace ℝ (Fin 2)),
      0 < r ∧
      T₁ ∈ segment ℝ A B ∧ T₂ ∈ segment ℝ B C ∧ T₃ ∈ segment ℝ C D ∧ T₄ ∈ segment ℝ D A ∧
      dist T₁ I = r ∧ dist T₂ I = r ∧ dist T₃ I = r ∧ dist T₄ I = r ∧
      inner ℝ (T₁ - I) (B - A) = 0 ∧ inner ℝ (T₂ - I) (C - B) = 0 ∧
      inner ℝ (T₃ - I) (D - C) = 0 ∧ inner ℝ (T₄ - I) (A - D) = 0 := by
  set a := dist A B; set b := dist B C; set c := dist C D; set d := dist D A
  have ha : 0 < a := lt_of_le_of_ne dist_nonneg fun h => by
    have hAB : A = B := dist_eq_zero.mp h.symm
    subst hAB; have : signedArea2 A A C = 0 := by unfold signedArea2; ring
    linarith
  have hb : 0 < b := lt_of_le_of_ne dist_nonneg fun h => by
    have hBC : B = C := dist_eq_zero.mp h.symm
    subst hBC; have : signedArea2 A B B = 0 := by unfold signedArea2; ring
    linarith
  have hc : 0 < c := lt_of_le_of_ne dist_nonneg fun h => by
    have hCD : C = D := dist_eq_zero.mp h.symm
    subst hCD; have : signedArea2 B C C = 0 := by unfold signedArea2; ring
    linarith
  have hd : 0 < d := lt_of_le_of_ne dist_nonneg fun h => by
    have hDA : D = A := dist_eq_zero.mp h.symm
    subst hDA; have : signedArea2 D D B = 0 := by unfold signedArea2; ring
    linarith
  set eAB : P2 := a⁻¹ • (B - A)
  set eBC : P2 := b⁻¹ • (C - B)
  set eCD : P2 := c⁻¹ • (D - C)
  set eDA : P2 := d⁻¹ • (A - D)
  have heAB : ‖eAB‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ ha.ne']
  have heBC : ‖eBC‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hb.ne']
  have heCD : ‖eCD‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hc.ne']
  have heDA : ‖eDA‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd.le), ← dist_eq_norm, dist_comm,
      inv_mul_cancel₀ hd.ne']
  have hBA : B - A = a • eAB := by simp [eAB, smul_smul, ha.ne']
  have hCB : C - B = b • eBC := by simp [eBC, smul_smul, hb.ne']
  have hDC : D - C = c • eCD := by simp [eCD, smul_smul, hc.ne']
  have hAD : A - D = d • eDA := by simp [eDA, smul_smul, hd.ne']
  have hs₁ : 0 < inner ℝ (rot90 eAB) (-eDA) := by
    have : inner ℝ (rot90 eAB) (-eDA) = signedArea2 D A B / (d * a) := by
      rw [inner_rot90_eq_det]
      simp only [eAB, eDA, signedArea2, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul]
      field_simp [ha.ne', hd.ne']; ring
    rw [this]; positivity
  have hs₂ : 0 < inner ℝ (rot90 eAB) eBC := by
    have : inner ℝ (rot90 eAB) eBC = signedArea2 A B C / (a * b) := by
      rw [inner_rot90_eq_det]
      simp only [eAB, eBC, signedArea2, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [ha.ne', hb.ne']; ring
    rw [this]; positivity
  obtain ⟨I, r, u, v, hr, hu, hv, huv, hT₁I, hT₂I, hT₄I⟩ :=
    bisector_circle A B eAB eBC eDA ha hBA heAB heBC heDA hs₁ hs₂
  set z := b - v
  set w := d - u
  have hzw : z + w = c := by linarith
  have hIC : I - C = r • rot90 eBC + (-z) • eBC := by
    have h1 : I - (B + v • eBC) = r • rot90 eBC := by
      have := congrArg Neg.neg hT₂I; simpa using this
    have h2 : (B + v • eBC) - C = (-z) • eBC := by
      have : (B + v • eBC) - C = v • eBC - (C - B) := by abel
      rw [this, hCB, ← sub_smul]; congr 1; linarith
    calc I - C = (I - (B + v • eBC)) + ((B + v • eBC) - C) := by abel
      _ = r • rot90 eBC + (-z) • eBC := by rw [h1, h2]
  have hID : I - D = r • rot90 eDA + w • eDA := by
    have h1 : I - (A + u • (-eDA)) = r • rot90 eDA := by
      have := congrArg Neg.neg hT₄I; simpa using this
    have h2 : (A + u • (-eDA)) - D = w • eDA := by
      have : (A + u • (-eDA)) - D = (A - D) - u • eDA := by rw [smul_neg]; abel
      rw [this, hAD, ← sub_smul]
    calc I - D = (I - (A + u • (-eDA))) + ((A + u • (-eDA)) - D) := by abel
      _ = r • rot90 eDA + w • eDA := by rw [h1, h2]
  have hIC_sq : ‖I - C‖ ^ 2 = r ^ 2 + z ^ 2 := by
    rw [hIC, norm_sq_rot90_add heBC]; ring
  have hID_sq : ‖I - D‖ ^ 2 = r ^ 2 + w ^ 2 := by
    rw [hID, norm_sq_rot90_add heDA]
  have hIC_eBC : inner ℝ (I - C) (-eBC) = z := by
    rw [hIC, inner_add_left, inner_smul_left, inner_smul_left, inner_neg_right, inner_neg_right,
      inner_rot90_self, real_inner_self_eq_norm_sq, heBC]
    simp
  have hIC_eCD : inner ℝ (I - C) eCD = z := by
    have hsub : I - D = (I - C) - c • eCD := by rw [← hDC]; abel
    have hnorm := norm_sub_sq_real (I - C) (c • eCD)
    rw [← hsub, hIC_sq, hID_sq, norm_smul, Real.norm_of_nonneg hc.le, heCD,
      inner_smul_right] at hnorm
    have : 2 * c * inner ℝ (I - C) eCD = 2 * c * z := by nlinarith [hzw]
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc.ne') this
  have hID_eDA : inner ℝ (I - D) eDA = w := by
    rw [hID, inner_add_left, inner_smul_left, inner_smul_left,
      inner_rot90_self, real_inner_self_eq_norm_sq, heDA]
    simp
  have hID_eCD : inner ℝ (I - D) (-eCD) = w := by
    have hsub : I - C = (I - D) + c • eCD := by rw [← hDC]; abel
    have hnorm := norm_add_sq_real (I - D) (c • eCD)
    rw [← hsub, hIC_sq, hID_sq, norm_smul, Real.norm_of_nonneg hc.le, heCD,
      inner_smul_right] at hnorm
    rw [inner_neg_right]
    have : 2 * c * (-inner ℝ (I - D) eCD) = 2 * c * w := by nlinarith [hzw]
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hc.ne') this
  have hz_pos : 0 < z := by
    have hdet : 0 < eCD 0 * (-eBC) 1 - eCD 1 * (-eBC) 0 := by
      have : eCD 0 * (-eBC) 1 - eCD 1 * (-eBC) 0 = signedArea2 B C D / (b * c) := by
        simp only [eBC, eCD, signedArea2, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hb.ne', hc.ne']; ring
      rw [this]; positivity
    have hn : inner ℝ (-rot90 (-eBC)) (I - C) = r := by
      have hrot : -rot90 (-eBC) = rot90 eBC := by
        ext i; fin_cases i <;> simp [rot90]
      rw [hrot, hIC, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_rot90, heBC, inner_rot90_self]
      simp
    exact pos_of_equal_inner_unit (by simp [heBC]) heCD hdet hr hIC_eBC hIC_eCD (Or.inl hn)
  have hw_pos : 0 < w := by
    have hdet : 0 < eDA 0 * (-eCD) 1 - eDA 1 * (-eCD) 0 := by
      have : eDA 0 * (-eCD) 1 - eDA 1 * (-eCD) 0 = signedArea2 C D A / (c * d) := by
        simp only [eCD, eDA, signedArea2, PiLp.neg_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hc.ne', hd.ne']; ring
      rw [this]; positivity
    have hn : inner ℝ (rot90 eDA) (I - D) = r := by
      rw [hID, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_rot90, heDA, inner_rot90_self]
      simp
    exact pos_of_equal_inner_unit (by simp [heCD]) heDA hdet hr hID_eCD hID_eDA (Or.inr hn)
  set T₁ : P2 := A + u • eAB
  set T₂ : P2 := B + v • eBC
  set T₃ : P2 := C + z • eCD
  set T₄ : P2 := A + u • (-eDA)
  refine ⟨I, r, T₁, T₂, T₃, T₄, hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [segment_eq_image']
    refine ⟨u / a, ⟨by positivity, (div_le_one ha).mpr (by linarith)⟩, ?_⟩
    simp [T₁, eAB, div_eq_mul_inv, mul_smul]
  · rw [segment_eq_image']
    refine ⟨v / b, ⟨by positivity, (div_le_one hb).mpr (by linarith)⟩, ?_⟩
    simp [T₂, eBC, div_eq_mul_inv, mul_smul]
  · rw [segment_eq_image']
    refine ⟨z / c, ⟨by positivity, (div_le_one hc).mpr (by linarith)⟩, ?_⟩
    simp [T₃, eCD, div_eq_mul_inv, mul_smul]
  · rw [segment_symm, segment_eq_image']
    refine ⟨u / d, ⟨by positivity, (div_le_one hd).mpr (by linarith)⟩, ?_⟩
    have : u • (-eDA) = (u / d) • (D - A) := by
      simp only [eDA, div_eq_mul_inv, mul_smul, smul_neg]
      rw [← smul_neg, ← smul_neg, neg_sub]
    simp [T₄, this]
  · rw [dist_eq_norm, hT₁I, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr,
      norm_rot90, heAB, mul_one]
  · rw [dist_eq_norm, hT₂I, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr,
      norm_rot90, heBC, mul_one]
  · have hsq : ‖T₃ - I‖ ^ 2 = r ^ 2 := by
      have hsub : T₃ - I = z • eCD - (I - C) := by simp [T₃]; abel
      rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hz_pos.le, heCD,
        hIC_sq, inner_smul_left, real_inner_comm, hIC_eCD]
      simp only [RCLike.conj_to_real]
      ring
    rw [dist_eq_norm]
    have hsqrt := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr.le] at hsqrt
  · rw [dist_eq_norm, hT₄I, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hr,
      norm_rot90, heDA, mul_one]
  · rw [hT₁I, hBA, inner_smul_left, inner_smul_right, inner_rot90_self]; simp
  · rw [hT₂I, hCB, inner_smul_left, inner_smul_right, inner_rot90_self]; simp
  · have hsub : T₃ - I = z • eCD - (I - C) := by simp [T₃]; abel
    rw [hsub, hDC, inner_smul_right, inner_sub_left, inner_smul_left,
      real_inner_self_eq_norm_sq, heCD, hIC_eCD]
    simp
  · rw [hT₄I, hAD, inner_smul_left, inner_smul_right, inner_rot90_self]; simp

/-- **Pitot's theorem (iff characterization)** for strictly convex counterclockwise quadrilaterals
in `EuclideanSpace ℝ (Fin 2)`: a strictly convex quadrilateral admits an inscribed circle tangent
to all four side segments if and only if `dist A B + dist C D = dist B C + dist D A`. -/
theorem pitot_iff (A B C D : EuclideanSpace ℝ (Fin 2))
    (hABC : 0 < signedArea2 A B C) (hBCD : 0 < signedArea2 B C D)
    (hCDA : 0 < signedArea2 C D A) (hDAB : 0 < signedArea2 D A B) :
    (∃ (I : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (T₁ T₂ T₃ T₄ : EuclideanSpace ℝ (Fin 2)),
      0 < r ∧
      T₁ ∈ segment ℝ A B ∧ T₂ ∈ segment ℝ B C ∧ T₃ ∈ segment ℝ C D ∧ T₄ ∈ segment ℝ D A ∧
      dist T₁ I = r ∧ dist T₂ I = r ∧ dist T₃ I = r ∧ dist T₄ I = r ∧
      inner ℝ (T₁ - I) (B - A) = 0 ∧ inner ℝ (T₂ - I) (C - B) = 0 ∧
      inner ℝ (T₃ - I) (D - C) = 0 ∧ inner ℝ (T₄ - I) (A - D) = 0) ↔
    dist A B + dist C D = dist B C + dist D A :=
  ⟨fun ⟨I, _, T₁, T₂, T₃, T₄, _, hT₁, hT₂, hT₃, hT₄, hd₁, hd₂, hd₃, hd₄, ho₁, ho₂, ho₃, ho₄⟩ =>
      pitot_theorem A B C D I T₁ T₂ T₃ T₄ hT₁ hT₂ hT₃ hT₄ hd₁ hd₂ hd₃ hd₄ ho₁ ho₂ ho₃ ho₄,
   steiner_pitot_converse A B C D hABC hBCD hCDA hDAB⟩

end

end Pitot
