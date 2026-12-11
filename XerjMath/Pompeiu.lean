module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-!
# Pompeiu's Theorem

This file formalizes **Pompeiu's theorem** in both `EuclideanSpace ℝ (Fin 2)` and `ℂ`:

* `Pompeiu.pompeiu_heron_identity`: for any equilateral triangle `A B C` in
  `EuclideanSpace ℝ (Fin 2)` with circumcenter `O` and circumradius `R`, and any point `P`,
  `(dist P A + dist P B + dist P C) * (-dist P A + dist P B + dist P C) * (dist P A - dist P B + dist P C) * (dist P A + dist P B - dist P C) = 3 * (dist P O ^ 2 - R ^ 2) ^ 2`.
* `Pompeiu.pompeiu_ineq`: for any equilateral triangle `A B C` and any point `P`, the three
  distances `dist P A`, `dist P B`, `dist P C` satisfy all three triangle inequalities
  (`dist P A ≤ dist P B + dist P C`, etc.).
* `Pompeiu.pompeiu_eq_iff`: equality holds in one of the three triangle inequalities if and only
  if `P` lies on the circumcircle of `A B C` (`dist P O = R`).
* `Pompeiu.pompeiu_ineq_complex` / `Pompeiu.pompeiu_eq_iff_complex`: the corresponding
  statements in `ℂ`.
-/

namespace Pompeiu

private abbrev P2 := EuclideanSpace ℝ (Fin 2)

private lemma inner_p2 (u v : P2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_p2 (u : P2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have := real_inner_self_eq_norm_sq u
  rw [inner_p2] at this
  linarith

private lemma dist_sq_p2 (u v : P2) : dist u v ^ 2 = ‖u - v‖ ^ 2 := by
  rw [dist_eq_norm]

private lemma parseval_p2 {u v p : P2} (horth : inner ℝ u v = 0) :
    inner ℝ p u ^ 2 * ‖v‖ ^ 2 + inner ℝ p v ^ 2 * ‖u‖ ^ 2 =
      ‖p‖ ^ 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_p2, inner_p2, norm_sq_p2, norm_sq_p2, norm_sq_p2]
  rw [inner_p2] at horth
  have h1 : (p 0 * u 0 + p 1 * u 1) ^ 2 * (v 0 ^ 2 + v 1 ^ 2) +
      (p 0 * v 0 + p 1 * v 1) ^ 2 * (u 0 ^ 2 + u 1 ^ 2) -
      (p 0 ^ 2 + p 1 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) =
      (u 0 * v 0 + u 1 * v 1) *
        (2 * (p 0 * u 0 + p 1 * u 1) * (p 0 * v 0 + p 1 * v 1) -
          (p 0 ^ 2 + p 1 ^ 2) * (u 0 * v 0 + u 1 * v 1)) := by ring
  rw [horth, zero_mul] at h1
  linarith

private lemma centroid_is_circumcenter {A B C O : P2} {s R : ℝ}
    (hs : 0 < s) (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s)
    (hOA : dist A O = R) (hOB : dist B O = R) (hOC : dist C O = R) :
    O = (3 : ℝ)⁻¹ • (A + B + C) ∧ 3 * R ^ 2 = s ^ 2 := by
  set G : P2 := (3 : ℝ)⁻¹ • (A + B + C)
  set u := A - G; set v := B - G; set w := C - G
  have hsum : u + v + w = 0 := by
    ext i; simp only [u, v, w, G, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]; ring
  have huv : ‖u - v‖ ^ 2 = s ^ 2 := by
    have : u - v = A - B := by simp only [u, v]; abel
    rw [this, ← dist_eq_norm, hAB]
  have hvw : ‖v - w‖ ^ 2 = s ^ 2 := by
    have : v - w = B - C := by simp only [v, w]; abel
    rw [this, ← dist_eq_norm, hBC]
  have hwu : ‖w - u‖ ^ 2 = s ^ 2 := by
    have : w - u = C - A := by simp only [w, u]; abel
    rw [this, ← dist_eq_norm, hCA]
  have h3u : (3 : ℝ) • u = (u - v) - (w - u) := by
    ext i
    have hi := congrArg (fun x : P2 => x i) hsum
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have h3v : (3 : ℝ) • v = (v - w) - (u - v) := by
    ext i
    have hi := congrArg (fun x : P2 => x i) hsum
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have h3w : (3 : ℝ) • w = (w - u) - (v - w) := by
    ext i
    have hi := congrArg (fun x : P2 => x i) hsum
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at hi ⊢
    linarith
  have hsum_edges : (u - v) + (v - w) + (w - u) = 0 := by abel
  have hinner_uv_wu : 2 * inner ℝ (u - v) (w - u) = -s ^ 2 := by
    have h1 : v - w = -((u - v) + (w - u)) := by abel
    have h2 : ‖v - w‖ ^ 2 = ‖(u - v) + (w - u)‖ ^ 2 := by rw [h1, norm_neg]
    rw [norm_add_sq_real, huv, hvw, hwu] at h2
    linarith
  have hinner_vw_uv : 2 * inner ℝ (v - w) (u - v) = -s ^ 2 := by
    have h1 : w - u = -((v - w) + (u - v)) := by abel
    have h2 : ‖w - u‖ ^ 2 = ‖(v - w) + (u - v)‖ ^ 2 := by rw [h1, norm_neg]
    rw [norm_add_sq_real, huv, hvw, hwu] at h2
    linarith
  have hinner_wu_vw : 2 * inner ℝ (w - u) (v - w) = -s ^ 2 := by
    have h1 : u - v = -((w - u) + (v - w)) := by abel
    have h2 : ‖u - v‖ ^ 2 = ‖(w - u) + (v - w)‖ ^ 2 := by rw [h1, norm_neg]
    rw [norm_add_sq_real, huv, hvw, hwu] at h2
    linarith
  have hu_sq : 3 * ‖u‖ ^ 2 = s ^ 2 := by
    have h := congrArg (fun x : P2 => ‖x‖ ^ 2) h3u
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
      norm_sub_sq_real (u - v) (w - u), huv, hwu, hinner_uv_wu] at h
    linarith
  have hv_sq : 3 * ‖v‖ ^ 2 = s ^ 2 := by
    have h := congrArg (fun x : P2 => ‖x‖ ^ 2) h3v
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
      norm_sub_sq_real (v - w) (u - v), hvw, huv, hinner_vw_uv] at h
    linarith
  have hw_sq : 3 * ‖w‖ ^ 2 = s ^ 2 := by
    have h := congrArg (fun x : P2 => ‖x‖ ^ 2) h3w
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
      norm_sub_sq_real (w - u) (v - w), hwu, hvw, hinner_wu_vw] at h
    linarith
  set d := O - G
  have hd_u : ‖u - d‖ ^ 2 = R ^ 2 := by
    have : u - d = A - O := by simp only [u, d]; abel
    rw [this, ← dist_eq_norm, hOA]
  have hd_v : ‖v - d‖ ^ 2 = R ^ 2 := by
    have : v - d = B - O := by simp only [v, d]; abel
    rw [this, ← dist_eq_norm, hOB]
  have hd_w : ‖w - d‖ ^ 2 = R ^ 2 := by
    have : w - d = C - O := by simp only [w, d]; abel
    rw [this, ← dist_eq_norm, hOC]
  rw [norm_sub_sq_real] at hd_u hd_v hd_w
  have hdu : inner ℝ d u = 0 := by
    have hsum_inner : inner ℝ d u + inner ℝ d v + inner ℝ d w = 0 := by
      rw [← inner_add_right, ← inner_add_right, hsum, inner_zero_right]
    have h1 : inner ℝ d u = inner ℝ d v := by
      rw [real_inner_comm u d, real_inner_comm v d]; linarith
    have h2 : inner ℝ d v = inner ℝ d w := by
      rw [real_inner_comm v d, real_inner_comm w d]; linarith
    linarith
  have hdv : inner ℝ d v = 0 := by
    rw [real_inner_comm v d]; rw [real_inner_comm u d] at hdu; linarith
  have hdw : inner ℝ d w = 0 := by
    rw [real_inner_comm w d]; rw [real_inner_comm u d] at hdu; linarith
  have hd_vw : inner ℝ d (v - w) = 0 := by rw [inner_sub_right, hdv, hdw, sub_self]
  have hu_vw : inner ℝ u (v - w) = 0 := by
    have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
    have h2 : ‖w - u‖ ^ 2 = ‖w‖ ^ 2 - 2 * inner ℝ w u + ‖u‖ ^ 2 := norm_sub_sq_real w u
    rw [inner_sub_right, real_inner_comm w u]
    linarith
  have hu_pos : 0 < ‖u‖ := by
    have : 0 < ‖u‖ ^ 2 := by nlinarith
    exact norm_pos_iff.mpr fun h => by rw [h] at this; simp at this
  have hvw_pos : 0 < ‖v - w‖ := by
    have : 0 < ‖v - w‖ ^ 2 := by nlinarith
    exact norm_pos_iff.mpr fun h => by rw [h] at this; simp at this
  have hparseval := parseval_p2 (p := d) hu_vw
  rw [hdu, hd_vw] at hparseval
  have hd_zero : d = 0 := by
    have hmul : ‖d‖ ^ 2 * (‖u‖ ^ 2 * ‖v - w‖ ^ 2) = 0 := by linarith
    have hpos : ‖u‖ ^ 2 * ‖v - w‖ ^ 2 ≠ 0 := by positivity
    have hd2 : ‖d‖ ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hpos
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hd2)
  have hOG : O = G := sub_eq_zero.mp hd_zero
  refine ⟨hOG, ?_⟩
  rw [hd_zero, norm_zero, inner_zero_right] at hd_u
  linarith

private lemma tri_ineq_of_heron_nonneg {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : 0 ≤ (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z)) :
    x ≤ y + z ∧ y ≤ z + x ∧ z ≤ x + y := by
  refine ⟨?_, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h1 : 0 < x + y + z := by linarith
    have h2 : -x + y + z < 0 := by linarith
    have h3 : 0 < x - y + z := by linarith
    have h4 : 0 < x + y - z := by linarith
    have hneg : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) < 0 := by
      have : (x + y + z) * (x - y + z) * (x + y - z) * (-x + y + z) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) h2
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 : 0 < x + y + z := by linarith
    have h2 : 0 < -x + y + z := by linarith
    have h3 : x - y + z < 0 := by linarith
    have h4 : 0 < x + y - z := by linarith
    have hneg : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) < 0 := by
      have : (x + y + z) * (-x + y + z) * (x + y - z) * (x - y + z) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) h3
      linarith
    linarith
  · by_contra hlt
    push Not at hlt
    have h1 : 0 < x + y + z := by linarith
    have h2 : 0 < -x + y + z := by linarith
    have h3 : 0 < x - y + z := by linarith
    have h4 : x + y - z < 0 := by linarith
    have hneg : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) h4
    linarith

public section

/-- **Pompeiu's Heron identity** in `EuclideanSpace ℝ (Fin 2)`:
For an equilateral triangle `A B C` with circumcenter `O` and circumradius `R`
(`dist A B = dist B C = dist C A = s > 0`, `dist A O = dist B O = dist C O = R`),
and any point `P`,
`(PA + PB + PC) * (-PA + PB + PC) * (PA - PB + PC) * (PA + PB - PC) = 3 * (PO² - R²)²`. -/
theorem pompeiu_heron_identity (A B C O P : EuclideanSpace ℝ (Fin 2)) {s R : ℝ}
    (hs : 0 < s) (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s)
    (hOA : dist A O = R) (hOB : dist B O = R) (hOC : dist C O = R) :
    (dist P A + dist P B + dist P C) * (-dist P A + dist P B + dist P C) *
        (dist P A - dist P B + dist P C) * (dist P A + dist P B - dist P C) =
      3 * (dist P O ^ 2 - R ^ 2) ^ 2 := by
  obtain ⟨hOG, h3R2⟩ := centroid_is_circumcenter hs hAB hBC hCA hOA hOB hOC
  set u := A - O; set v := B - O; set w := C - O; set p := P - O
  have hsum : u + v + w = 0 := by
    dsimp only [u, v, w]
    rw [hOG]
    ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul]; ring
  have hu_norm : ‖u‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hOA]
  have hv_norm : ‖v‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hOB]
  have hw_norm : ‖w‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm, hOC]
  have hvw_norm : ‖v - w‖ ^ 2 = 3 * R ^ 2 := by
    have : v - w = B - C := by simp only [v, w]; abel
    rw [this, ← dist_eq_norm, hBC, h3R2]
  have hu_vw : inner ℝ u (v - w) = 0 := by
    have h1 : ‖u - v‖ ^ 2 = s ^ 2 := by
      have : u - v = A - B := by simp only [u, v]; abel
      rw [this, ← dist_eq_norm, hAB]
    have h2 : ‖w - u‖ ^ 2 = s ^ 2 := by
      have : w - u = C - A := by simp only [w, u]; abel
      rw [this, ← dist_eq_norm, hCA]
    rw [norm_sub_sq_real] at h1 h2
    rw [inner_sub_right, real_inner_comm w u]
    linarith
  have hR_pos : 0 < R ^ 2 := by nlinarith
  have hpars := parseval_p2 (p := p) hu_vw
  rw [hu_norm, hvw_norm] at hpars
  set α := inner ℝ p u; set β := inner ℝ p v; set γ := inner ℝ p w
  have hαβγ : α + β + γ = 0 := by
    simp only [α, β, γ]
    rw [← inner_add_right, ← inner_add_right, hsum, inner_zero_right]
  have hsum_sq : 2 * (α ^ 2 + β ^ 2 + γ ^ 2) = 3 * R ^ 2 * ‖p‖ ^ 2 := by
    have h1 : inner ℝ p (v - w) = β - γ := inner_sub_right p v w
    rw [h1] at hpars
    have h2 : R ^ 2 * (3 * α ^ 2 + (β - γ) ^ 2) = R ^ 2 * (3 * R ^ 2 * ‖p‖ ^ 2) := by linarith
    have h3 : 3 * α ^ 2 + (β - γ) ^ 2 = 3 * R ^ 2 * ‖p‖ ^ 2 :=
      mul_left_cancel₀ hR_pos.ne' h2
    have h4 : 2 * (α ^ 2 + β ^ 2 + γ ^ 2) = 3 * α ^ 2 + (β - γ) ^ 2 := by
      have hα : α = -(β + γ) := by linarith
      rw [hα]; ring
    linarith
  set x := dist P A; set y := dist P B; set z := dist P C; set d := dist P O
  have hx2 : x ^ 2 = d ^ 2 + R ^ 2 - 2 * α := by
    have h1 : P - A = p - u := by simp only [p, u]; abel
    have h2 : d ^ 2 = ‖p‖ ^ 2 := by simp only [d, p, dist_eq_norm]
    rw [show x ^ 2 = ‖p - u‖ ^ 2 by rw [show x = ‖P - A‖ from dist_eq_norm P A, h1],
      norm_sub_sq_real p u, hu_norm, ← h2]
    dsimp [α]; ring
  have hy2 : y ^ 2 = d ^ 2 + R ^ 2 - 2 * β := by
    have h1 : P - B = p - v := by simp only [p, v]; abel
    have h2 : d ^ 2 = ‖p‖ ^ 2 := by simp only [d, p, dist_eq_norm]
    rw [show y ^ 2 = ‖p - v‖ ^ 2 by rw [show y = ‖P - B‖ from dist_eq_norm P B, h1],
      norm_sub_sq_real p v, hv_norm, ← h2]
    dsimp [β]; ring
  have hz2 : z ^ 2 = d ^ 2 + R ^ 2 - 2 * γ := by
    have h1 : P - C = p - w := by simp only [p, w]; abel
    have h2 : d ^ 2 = ‖p‖ ^ 2 := by simp only [d, p, dist_eq_norm]
    rw [show z ^ 2 = ‖p - w‖ ^ 2 by rw [show z = ‖P - C‖ from dist_eq_norm P C, h1],
      norm_sub_sq_real p w, hw_norm, ← h2]
    dsimp [γ]; ring
  have hd_eq : d ^ 2 = ‖p‖ ^ 2 := by simp only [d, p, dist_eq_norm]
  have hheron : (x + y + z) * (-x + y + z) * (x - y + z) * (x + y - z) =
      (x ^ 2 + y ^ 2 + z ^ 2) ^ 2 - 2 * (x ^ 4 + y ^ 4 + z ^ 4) := by ring
  rw [hheron]
  have hx4 : x ^ 4 = (d ^ 2 + R ^ 2 - 2 * α) ^ 2 := by rw [← hx2]; ring
  have hy4 : y ^ 4 = (d ^ 2 + R ^ 2 - 2 * β) ^ 2 := by rw [← hy2]; ring
  have hz4 : z ^ 4 = (d ^ 2 + R ^ 2 - 2 * γ) ^ 2 := by rw [← hz2]; ring
  rw [hx4, hy4, hz4, hx2, hy2, hz2]
  have hpol :
      ((d ^ 2 + R ^ 2 - 2 * α) + (d ^ 2 + R ^ 2 - 2 * β) + (d ^ 2 + R ^ 2 - 2 * γ)) ^ 2 -
        2 * ((d ^ 2 + R ^ 2 - 2 * α) ^ 2 + (d ^ 2 + R ^ 2 - 2 * β) ^ 2 +
          (d ^ 2 + R ^ 2 - 2 * γ) ^ 2) =
      3 * (d ^ 2 + R ^ 2) ^ 2 - 8 * (α ^ 2 + β ^ 2 + γ ^ 2) +
        4 * (α + β + γ) * (α + β + γ - (d ^ 2 + R ^ 2)) := by ring
  rw [hpol, hαβγ, hd_eq]
  linarith

/-- **Pompeiu's theorem (triangle inequalities)** in `EuclideanSpace ℝ (Fin 2)`:
For any equilateral triangle `A B C` and any point `P`, the distances `dist P A`, `dist P B`,
`dist P C` satisfy all three triangle inequalities. -/
theorem pompeiu_ineq (A B C P : EuclideanSpace ℝ (Fin 2)) {s : ℝ}
    (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s) :
    dist P A ≤ dist P B + dist P C ∧
      dist P B ≤ dist P C + dist P A ∧
      dist P C ≤ dist P A + dist P B := by
  by_cases hs : s = 0
  · subst hs
    have h1 : A = B := dist_eq_zero.mp hAB
    have h2 : B = C := dist_eq_zero.mp hBC
    subst h1; subst h2
    refine ⟨by linarith [dist_nonneg (x := P) (y := A)],
      by linarith [dist_nonneg (x := P) (y := A)],
      by linarith [dist_nonneg (x := P) (y := A)]⟩
  · have hs_pos : 0 < s := lt_of_le_of_ne (hAB ▸ dist_nonneg) (Ne.symm hs)
    set O : P2 := (3 : ℝ)⁻¹ • (A + B + C)
    set R : ℝ := dist A O
    -- Verify `dist A O = dist B O = dist C O`
    have hdist_eq : dist B O = R ∧ dist C O = R := by
      set u := A - O; set v := B - O; set w := C - O
      have hsum : u + v + w = 0 := by
        ext i; simp only [u, v, w, O, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul]; ring
      have huv : ‖u - v‖ ^ 2 = s ^ 2 := by
        have : u - v = A - B := by simp only [u, v]; abel
        rw [this, ← dist_eq_norm, hAB]
      have hvw : ‖v - w‖ ^ 2 = s ^ 2 := by
        have : v - w = B - C := by simp only [v, w]; abel
        rw [this, ← dist_eq_norm, hBC]
      have hwu : ‖w - u‖ ^ 2 = s ^ 2 := by
        have : w - u = C - A := by simp only [w, u]; abel
        rw [this, ← dist_eq_norm, hCA]
      have h3u : (3 : ℝ) • u = (u - v) - (w - u) := by
        ext i; have hi := congrArg (fun x : P2 => x i) hsum
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul] at hi ⊢; linarith
      have h3v : (3 : ℝ) • v = (v - w) - (u - v) := by
        ext i; have hi := congrArg (fun x : P2 => x i) hsum
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul] at hi ⊢; linarith
      have h3w : (3 : ℝ) • w = (w - u) - (v - w) := by
        ext i; have hi := congrArg (fun x : P2 => x i) hsum
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply,
          smul_eq_mul] at hi ⊢; linarith
      have hinner1 : 2 * inner ℝ (u - v) (w - u) = -s ^ 2 := by
        have : ‖v - w‖ ^ 2 = ‖(u - v) + (w - u)‖ ^ 2 := by
          rw [show v - w = -((u - v) + (w - u)) by abel, norm_neg]
        rw [norm_add_sq_real, huv, hvw, hwu] at this; linarith
      have hinner2 : 2 * inner ℝ (v - w) (u - v) = -s ^ 2 := by
        have : ‖w - u‖ ^ 2 = ‖(v - w) + (u - v)‖ ^ 2 := by
          rw [show w - u = -((v - w) + (u - v)) by abel, norm_neg]
        rw [norm_add_sq_real, huv, hvw, hwu] at this; linarith
      have hinner3 : 2 * inner ℝ (w - u) (v - w) = -s ^ 2 := by
        have : ‖u - v‖ ^ 2 = ‖(w - u) + (v - w)‖ ^ 2 := by
          rw [show u - v = -((w - u) + (v - w)) by abel, norm_neg]
        rw [norm_add_sq_real, huv, hvw, hwu] at this; linarith
      have hu2 : 3 * ‖u‖ ^ 2 = s ^ 2 := by
        have h := congrArg (fun x : P2 => ‖x‖ ^ 2) h3u
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
          norm_sub_sq_real (u - v) (w - u), huv, hwu, hinner1] at h; linarith
      have hv2 : 3 * ‖v‖ ^ 2 = s ^ 2 := by
        have h := congrArg (fun x : P2 => ‖x‖ ^ 2) h3v
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
          norm_sub_sq_real (v - w) (u - v), hvw, huv, hinner2] at h; linarith
      have hw2 : 3 * ‖w‖ ^ 2 = s ^ 2 := by
        have h := congrArg (fun x : P2 => ‖x‖ ^ 2) h3w
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), mul_pow,
          norm_sub_sq_real (w - u) (v - w), hwu, hvw, hinner3] at h; linarith
      constructor
      · have hsq : dist B O ^ 2 = R ^ 2 := by
          simp only [R, dist_eq_norm]; change ‖v‖ ^ 2 = ‖u‖ ^ 2; linarith
        nlinarith [dist_nonneg (x := B) (y := O), dist_nonneg (x := A) (y := O),
          sq_nonneg (dist B O - R)]
      · have hsq : dist C O ^ 2 = R ^ 2 := by
          simp only [R, dist_eq_norm]; change ‖w‖ ^ 2 = ‖u‖ ^ 2; linarith
        nlinarith [dist_nonneg (x := C) (y := O), dist_nonneg (x := A) (y := O),
          sq_nonneg (dist C O - R)]
    have hheron := pompeiu_heron_identity A B C O P hs_pos hAB hBC hCA rfl hdist_eq.1 hdist_eq.2
    exact tri_ineq_of_heron_nonneg dist_nonneg dist_nonneg dist_nonneg
      (by rw [hheron]; positivity)

/-- **Pompeiu's theorem (equality characterization)** in `EuclideanSpace ℝ (Fin 2)`:
For an equilateral triangle `A B C` with side `s > 0`, circumcenter `O`, and circumradius `R`,
equality holds in one of the three Pompeiu triangle inequalities if and only if `P` lies on the
circumcircle of `A B C` (`dist P O = R`). -/
theorem pompeiu_eq_iff (A B C O P : EuclideanSpace ℝ (Fin 2)) {s R : ℝ}
    (hs : 0 < s) (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s)
    (hOA : dist A O = R) (hOB : dist B O = R) (hOC : dist C O = R) :
    (dist P A = dist P B + dist P C ∨
      dist P B = dist P C + dist P A ∨
      dist P C = dist P A + dist P B) ↔ dist P O = R := by
  have hheron := pompeiu_heron_identity A B C O P hs hAB hBC hCA hOA hOB hOC
  have hR_nonneg : 0 ≤ R := hOA ▸ dist_nonneg
  have hsum_pos : 0 < dist P A + dist P B + dist P C := by
    have htri : s ≤ dist P A + dist P B := by
      rw [← hAB, dist_comm P A]; exact dist_triangle A P B
    linarith [dist_nonneg (x := P) (y := C)]
  constructor
  · rintro (h | h | h)
    · have h0 : 3 * (dist P O ^ 2 - R ^ 2) ^ 2 = 0 := by
        rw [← hheron]; rw [h]; ring
      have hsq : dist P O ^ 2 = R ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := P) (y := O), sq_nonneg (dist P O - R)]
    · have h0 : 3 * (dist P O ^ 2 - R ^ 2) ^ 2 = 0 := by
        rw [← hheron]; rw [h]; ring
      have hsq : dist P O ^ 2 = R ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := P) (y := O), sq_nonneg (dist P O - R)]
    · have h0 : 3 * (dist P O ^ 2 - R ^ 2) ^ 2 = 0 := by
        rw [← hheron]; rw [h]; ring
      have hsq : dist P O ^ 2 = R ^ 2 := by nlinarith
      nlinarith [dist_nonneg (x := P) (y := O), sq_nonneg (dist P O - R)]
  · intro hPO
    rw [hPO, sub_self, zero_pow two_ne_zero, mul_zero] at hheron
    rcases mul_eq_zero.mp hheron with h123 | h4
    · rcases mul_eq_zero.mp h123 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · linarith
        · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))

private def complexToP2 (z : ℂ) : P2 := WithLp.toLp 2 ![z.re, z.im]

private lemma dist_complexToP2 (z w : ℂ) : dist (complexToP2 z) (complexToP2 w) = dist z w := by
  have hsq : dist (complexToP2 z) (complexToP2 w) ^ 2 = dist z w ^ 2 := by
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Fin.sum_univ_two, dist_eq_norm z w, Complex.sq_norm, Complex.normSq_apply]
    simp only [complexToP2, Real.dist_eq, sq_abs, Complex.sub_re, Complex.sub_im,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  nlinarith [dist_nonneg (x := complexToP2 z) (y := complexToP2 w),
    dist_nonneg (x := z) (y := w),
    sq_nonneg (dist (complexToP2 z) (complexToP2 w) - dist z w)]

/-- **Pompeiu's theorem (triangle inequalities)** in `ℂ`. -/
theorem pompeiu_ineq_complex (A B C P : ℂ) {s : ℝ}
    (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s) :
    dist P A ≤ dist P B + dist P C ∧
      dist P B ≤ dist P C + dist P A ∧
      dist P C ≤ dist P A + dist P B := by
  have h := pompeiu_ineq (complexToP2 A) (complexToP2 B) (complexToP2 C) (complexToP2 P) (s := s)
    (by rwa [dist_complexToP2]) (by rwa [dist_complexToP2]) (by rwa [dist_complexToP2])
  simpa only [dist_complexToP2] using h

/-- **Pompeiu's theorem (equality characterization)** in `ℂ`. -/
theorem pompeiu_eq_iff_complex (A B C O P : ℂ) {s R : ℝ}
    (hs : 0 < s) (hAB : dist A B = s) (hBC : dist B C = s) (hCA : dist C A = s)
    (hOA : dist A O = R) (hOB : dist B O = R) (hOC : dist C O = R) :
    (dist P A = dist P B + dist P C ∨
      dist P B = dist P C + dist P A ∨
      dist P C = dist P A + dist P B) ↔ dist P O = R := by
  have h := pompeiu_eq_iff (complexToP2 A) (complexToP2 B) (complexToP2 C) (complexToP2 O)
    (complexToP2 P) (s := s) (R := R) hs (by rwa [dist_complexToP2]) (by rwa [dist_complexToP2])
    (by rwa [dist_complexToP2]) (by rwa [dist_complexToP2]) (by rwa [dist_complexToP2])
    (by rwa [dist_complexToP2])
  simpa only [dist_complexToP2] using h

end

end Pompeiu
