module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic

/-!
# Beckman-Quarles Theorem

Formalizes the Beckman-Quarles theorem in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`): any map
`f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)` that preserves unit distance
(`∀ x y, dist x y = 1 → dist (f x) (f y) = 1`) is a global isometry
(`∀ x y, dist (f x) (f y) = dist x y`).
-/

public section

namespace BeckmanQuarles

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- Helper: in `E2`, construct an orthogonal vector `w` of norm `1` to any nonzero vector `v`. -/
private lemma exists_ortho_unit (v : E2) (hv : v ≠ 0) :
    ∃ w : E2, ‖w‖ = 1 ∧ @inner ℝ E2 _ v w = 0 := by
  let w₀ : E2 := !₂[-v 1, v 0]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h
    apply hv
    ext i
    fin_cases i
    · have := congr_arg (fun x : E2 => x 1) h; simpa [w₀] using this
    · have := congr_arg (fun x : E2 => x 0) h; simpa [w₀] using this
  have hw₀_norm : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  refine ⟨(‖w₀‖⁻¹) • w₀, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw₀_norm), inv_mul_cancel₀ (ne_of_gt hw₀_norm)]
  · rw [inner_smul_right]
    have hdot : @inner ℝ E2 _ v w₀ = 0 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        w₀, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hdot, mul_zero]

/-- Helper: given `a, b : E2` with `dist a b = r` (`0 < r < 2`), there exists `z : E2` with
`dist a z = 1` and `dist b z = 1`. -/
private lemma exists_unit_apex {a b : E2} {r : ℝ} (hr0 : 0 < r) (hr2 : r < 2)
    (hab : dist a b = r) : ∃ z : E2, dist a z = 1 ∧ dist b z = 1 := by
  let m : E2 := ((1 / 2 : ℝ)) • (a + b)
  let v : E2 := b - a
  have hv_norm : ‖v‖ = r := by rw [dist_eq_norm, norm_sub_rev] at hab; exact hab
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ ne_of_gt hr0)
  obtain ⟨w, hw1, hvw⟩ := exists_ortho_unit v hv_ne
  have hrad : 0 ≤ 1 - r ^ 2 / 4 := by nlinarith
  let h : ℝ := Real.sqrt (1 - r ^ 2 / 4)
  refine ⟨m + h • w, ?_, ?_⟩
  · have ha : a - (m + h • w) = (-(1 / 2 : ℝ)) • v - h • w := by
      simp only [m, v]; module
    rw [dist_eq_norm, ha]
    have hsq : ‖(-(1 / 2 : ℝ)) • v - h • w‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv_norm, hw1]
      simp only [mul_zero, sub_zero, mul_one, mul_pow, sq_abs]
      have hh2 : h ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt hrad
      rw [hh2]; ring
    nlinarith [norm_nonneg ((-(1 / 2 : ℝ)) • v - h • w)]
  · have hb : b - (m + h • w) = ((1 / 2 : ℝ)) • v - h • w := by
      simp only [m, v]; module
    rw [dist_eq_norm, hb]
    have hsq : ‖((1 / 2 : ℝ)) • v - h • w‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv_norm, hw1]
      simp only [mul_zero, sub_zero, mul_one, mul_pow, sq_abs]
      have hh2 : h ^ 2 = 1 - r ^ 2 / 4 := Real.sq_sqrt hrad
      rw [hh2]; ring
    nlinarith [norm_nonneg (((1 / 2 : ℝ)) • v - h • w)]

/-- In `E2`, any two points `u, v` at distance `1` from both `p` and `q` (where `dist p q = 1`)
satisfy `dist u v = 0 ∨ dist u v = √3`. -/
private lemma rhombus_dist_dichotomy {u v p q : E2}
    (hpq : dist p q = 1) (hup : dist u p = 1) (huq : dist u q = 1)
    (hvp : dist v p = 1) (hvq : dist v q = 1) :
    dist u v = 0 ∨ dist u v = Real.sqrt 3 := by
  let m : E2 := ((1 / 2 : ℝ)) • (p + q)
  let d : E2 := q - p
  have hd_norm : ‖d‖ = 1 := by rw [dist_eq_norm, norm_sub_rev] at hpq; exact hpq
  have hu_ortho : @inner ℝ E2 _ (u - m) d = 0 := by
    have h1 : ‖u - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hup]; norm_num
    have h2 : ‖u - q‖ ^ 2 = 1 := by rw [← dist_eq_norm, huq]; norm_num
    have hid1 : u - p = (u - m) + ((1 / 2 : ℝ)) • d := by simp only [m, d]; module
    have hid2 : u - q = (u - m) - ((1 / 2 : ℝ)) • d := by simp only [m, d]; module
    rw [hid1, norm_add_sq_real] at h1
    rw [hid2, norm_sub_sq_real] at h2
    simp only [inner_smul_right] at h1 h2
    linarith
  have hv_ortho : @inner ℝ E2 _ (v - m) d = 0 := by
    have h1 : ‖v - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hvp]; norm_num
    have h2 : ‖v - q‖ ^ 2 = 1 := by rw [← dist_eq_norm, hvq]; norm_num
    have hid1 : v - p = (v - m) + ((1 / 2 : ℝ)) • d := by simp only [m, d]; module
    have hid2 : v - q = (v - m) - ((1 / 2 : ℝ)) • d := by simp only [m, d]; module
    rw [hid1, norm_add_sq_real] at h1
    rw [hid2, norm_sub_sq_real] at h2
    simp only [inner_smul_right] at h1 h2
    linarith
  have hu_norm : ‖u - m‖ ^ 2 = 3 / 4 := by
    have h1 : ‖u - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hup]; norm_num
    have hid1 : u - p = (u - m) + ((1 / 2 : ℝ)) • d := by simp only [m, d]; module
    rw [hid1, norm_add_sq_real, inner_smul_right, hu_ortho, mul_zero, norm_smul,
      Real.norm_eq_abs, hd_norm, mul_one] at h1
    norm_num at h1; linarith
  have hv_norm : ‖v - m‖ ^ 2 = 3 / 4 := by
    have h1 : ‖v - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hvp]; norm_num
    have hid1 : v - p = (v - m) + ((1 / 2 : ℝ)) • d := by simp only [m, d]; module
    rw [hid1, norm_add_sq_real, inner_smul_right, hv_ortho, mul_zero, norm_smul,
      Real.norm_eq_abs, hd_norm, mul_one] at h1
    norm_num at h1; linarith
  -- In `ℝ²`, two vectors orthogonal to `d ≠ 0` are linearly dependent:
  -- `(u - m) 0 * d 0 + (u - m) 1 * d 1 = 0` and `(v - m) 0 * d 0 + (v - m) 1 * d 1 = 0`.
  have hd_dot_u : (u - m) 0 * d 0 + (u - m) 1 * d 1 = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hu_ortho
    linarith
  have hd_dot_v : (v - m) 0 * d 0 + (v - m) 1 * d 1 = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two] at hv_ortho
    linarith
  have hd_sq : d 0 ^ 2 + d 1 ^ 2 = 1 := by
    have h1 : ‖d‖ ^ 2 = 1 := by rw [hd_norm, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at h1
  have hu_sq : (u - m) 0 ^ 2 + (u - m) 1 ^ 2 = 3 / 4 := by
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hu_norm
  have hv_sq : (v - m) 0 ^ 2 + (v - m) 1 ^ 2 = 3 / 4 := by
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs] at hv_norm
  have hdet : ((u - m) 0 * (v - m) 1 - (u - m) 1 * (v - m) 0) = 0 := by
    have h0 : ((u - m) 0 * (v - m) 1 - (u - m) 1 * (v - m) 0) * d 0 = 0 := by
      calc ((u - m) 0 * (v - m) 1 - (u - m) 1 * (v - m) 0) * d 0
          = (u - m) 0 * d 0 * (v - m) 1 - (v - m) 0 * d 0 * (u - m) 1 := by ring
        _ = (-(u - m) 1 * d 1) * (v - m) 1 - (-(v - m) 1 * d 1) * (u - m) 1 := by
            rw [show (u - m) 0 * d 0 = -(u - m) 1 * d 1 by linarith,
                show (v - m) 0 * d 0 = -(v - m) 1 * d 1 by linarith]
        _ = 0 := by ring
    have h1 : ((u - m) 0 * (v - m) 1 - (u - m) 1 * (v - m) 0) * d 1 = 0 := by
      calc ((u - m) 0 * (v - m) 1 - (u - m) 1 * (v - m) 0) * d 1
          = (u - m) 0 * ((v - m) 1 * d 1) - (v - m) 0 * ((u - m) 1 * d 1) := by ring
        _ = (u - m) 0 * (-(v - m) 0 * d 0) - (v - m) 0 * (-(u - m) 0 * d 0) := by
            rw [show (v - m) 1 * d 1 = -(v - m) 0 * d 0 by linarith,
                show (u - m) 1 * d 1 = -(u - m) 0 * d 0 by linarith]
        _ = 0 := by ring
    by_cases hd0 : d 0 = 0
    · have hd1 : d 1 ≠ 0 := by intro h; rw [hd0, h] at hd_sq; norm_num at hd_sq
      exact (mul_eq_zero.mp h1).resolve_right hd1
    · exact (mul_eq_zero.mp h0).resolve_right hd0
  have hinner_sq : (@inner ℝ E2 _ (u - m) (v - m)) ^ 2 = (3 / 4) ^ 2 := by
    have hdot : @inner ℝ E2 _ (u - m) (v - m) = (u - m) 0 * (v - m) 0 + (u - m) 1 * (v - m) 1 := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
      ring
    rw [hdot]
    nlinarith [sq_nonneg ((u - m) 0 * (v - m) 1 - (u - m) 1 * (v - m) 0)]
  have hinner_cases : @inner ℝ E2 _ (u - m) (v - m) = 3 / 4 ∨
      @inner ℝ E2 _ (u - m) (v - m) = -(3 / 4) := by
    have : (@inner ℝ E2 _ (u - m) (v - m) - 3 / 4) *
        (@inner ℝ E2 _ (u - m) (v - m) + 3 / 4) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have hdiff_sq : ‖u - v‖ ^ 2 = ‖(u - m) - (v - m)‖ ^ 2 := by
    congr 1; congr 1; abel
  rw [norm_sub_sq_real (u - m) (v - m), hu_norm, hv_norm] at hdiff_sq
  rcases hinner_cases with h | h
  · left
    rw [h] at hdiff_sq
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u - v)]
  · right
    rw [h] at hdiff_sq
    rw [dist_eq_norm]
    have h3 : ‖u - v‖ ^ 2 = 3 := by linarith
    calc ‖u - v‖ = Real.sqrt (‖u - v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 3 := by rw [h3]

/-- Preserving distance `1` in `E2` implies preserving distance `√3`. -/
private lemma preserves_sqrt3 (f : E2 → E2) (hf : ∀ x y : E2, dist x y = 1 → dist (f x) (f y) = 1)
    {a b : E2} (hab : dist a b = Real.sqrt 3) : dist (f a) (f b) = Real.sqrt 3 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h_dich : ∀ u v : E2, dist u v = Real.sqrt 3 →
      dist (f u) (f v) = 0 ∨ dist (f u) (f v) = Real.sqrt 3 := by
    intro u v huv
    obtain ⟨p, hup, hvp⟩ := exists_unit_apex hsqrt3_pos hsqrt3_lt2 huv
    let m : E2 := ((1 / 2 : ℝ)) • (u + v)
    let q : E2 := (2 : ℝ) • m - p
    have huq : dist u q = 1 := by
      have : u - q = -(v - p) := by simp only [q, m]; module
      rw [dist_eq_norm, this, norm_neg, ← dist_eq_norm, hvp]
    have hvq : dist v q = 1 := by
      have : v - q = -(u - p) := by simp only [q, m]; module
      rw [dist_eq_norm, this, norm_neg, ← dist_eq_norm, hup]
    have hpq : dist p q = 1 := by
      have hortho : @inner ℝ E2 _ (p - m) (v - u) = 0 := by
        have h1 : ‖u - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hup]; norm_num
        have h2 : ‖v - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hvp]; norm_num
        have hid1 : u - p = -(p - m) - ((1 / 2 : ℝ)) • (v - u) := by simp only [m]; module
        have hid2 : v - p = -(p - m) + ((1 / 2 : ℝ)) • (v - u) := by simp only [m]; module
        rw [hid1, norm_sub_sq_real] at h1
        rw [hid2, norm_add_sq_real] at h2
        simp only [inner_smul_right, inner_neg_left] at h1 h2
        linarith
      have hpm_sq : ‖p - m‖ ^ 2 = 1 / 4 := by
        have h1 : ‖v - p‖ ^ 2 = 1 := by rw [← dist_eq_norm, hvp]; norm_num
        have hid2 : v - p = -(p - m) + ((1 / 2 : ℝ)) • (v - u) := by simp only [m]; module
        have hvu : ‖v - u‖ ^ 2 = 3 := by
          rw [← dist_eq_norm, dist_comm, huv, Real.sq_sqrt (by norm_num)]
        rw [hid2, norm_add_sq_real, inner_smul_right, inner_neg_left, hortho, neg_zero, mul_zero,
          norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hvu] at h1
        linarith
      have hpq_id : p - q = (2 : ℝ) • (p - m) := by simp only [q, m]; module
      rw [dist_eq_norm, hpq_id, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have : ‖p - m‖ = 1 / 2 := by nlinarith [norm_nonneg (p - m)]
      linarith
    exact rhombus_dist_dichotomy (hf p q hpq) (hf u p hup) (hf u q huq) (hf v p hvp) (hf v q hvq)
  rcases h_dich a b hab with h0 | h3
  · exfalso
    have hab_ne : b - a ≠ 0 := by
      rw [dist_eq_norm, norm_sub_rev] at hab
      exact norm_ne_zero_iff.mp (hab ▸ ne_of_gt hsqrt3_pos)
    obtain ⟨w, hw1, hvw⟩ := exists_ortho_unit (b - a) hab_ne
    -- Construct `c` with `dist a c = √3` and `dist b c = 1`
    let c : E2 := a + ((5 / 6 : ℝ)) • (b - a) + (Real.sqrt (11 / 12)) • w
    have hac : dist a c = Real.sqrt 3 := by
      have ha_c : a - c = -((5 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w := by
        simp only [c]; module
      rw [dist_eq_norm, ha_c]
      have hba : ‖b - a‖ = Real.sqrt 3 := by rw [dist_eq_norm, norm_sub_rev] at hab; exact hab
      have hsq : ‖-((5 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w‖ ^ 2 = 3 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, hvw, hba, hw1]
        simp only [mul_zero, sub_zero, mul_one, mul_pow, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 12)]
        norm_num
      calc ‖-((5 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w‖
          = Real.sqrt (‖-((5 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w‖ ^ 2) :=
            (Real.sqrt_sq (norm_nonneg _)).symm
        _ = Real.sqrt 3 := by rw [hsq]
    have hbc : dist b c = 1 := by
      have hb_c : b - c = ((1 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w := by
        simp only [c]; module
      rw [dist_eq_norm, hb_c]
      have hba : ‖b - a‖ = Real.sqrt 3 := by rw [dist_eq_norm, norm_sub_rev] at hab; exact hab
      have hsq : ‖((1 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w‖ ^ 2 = 1 := by
        rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          inner_smul_left, inner_smul_right, hvw, hba, hw1]
        simp only [mul_zero, sub_zero, mul_one, mul_pow, sq_abs,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11 / 12)]
        norm_num
      nlinarith [norm_nonneg (((1 / 6 : ℝ)) • (b - a) - (Real.sqrt (11 / 12)) • w)]
    have hfab : f a = f b := dist_eq_zero.mp h0
    have hfbc : dist (f b) (f c) = 1 := hf b c hbc
    have hfac : dist (f a) (f c) = 1 := by rw [hfab]; exact hfbc
    rcases h_dich a c hac with h0' | h3'
    · linarith
    · rw [hfac] at h3'
      have : (1 : ℝ) ^ 2 = (Real.sqrt 3) ^ 2 := by rw [h3']
      rw [Real.sq_sqrt (by norm_num)] at this
      norm_num at this
  · exact h3

/-- Preserving distance `1` in `E2` implies preserving distance `2`. -/
private lemma preserves_two (f : E2 → E2) (hf : ∀ x y : E2, dist x y = 1 → dist (f x) (f y) = 1)
    {a b : E2} (hab : dist a b = 2) : dist (f a) (f b) = 2 := by
  let m : E2 := ((1 / 2 : ℝ)) • (a + b)
  let v : E2 := b - m
  have hv1 : ‖v‖ = 1 := by
    have : v = ((1 / 2 : ℝ)) • (b - a) := by simp only [v, m]; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    rw [dist_eq_norm, norm_sub_rev] at hab
    linarith
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv1 ▸ one_ne_zero)
  obtain ⟨w, hw1, hvw⟩ := exists_ortho_unit v hv_ne
  let p : E2 := m - ((1 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w
  let q : E2 := m + ((1 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w
  have hap : dist a p = 1 := by
    have : a - p = -((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w := by
      simp only [p, v, m]; module
    rw [dist_eq_norm, this]
    have hsq : ‖-((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv1, hw1]
      simp only [mul_zero, sub_zero, mul_one, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg (-((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w)]
  have hmp : dist m p = 1 := by
    have : m - p = ((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w := by simp only [p]; module
    rw [dist_eq_norm, this]
    have hsq : ‖((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv1, hw1]
      simp only [mul_zero, sub_zero, mul_one, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg (((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w)]
  have hmq : dist m q = 1 := by
    have : m - q = -((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w := by simp only [q]; module
    rw [dist_eq_norm, this]
    have hsq : ‖-((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2 = 1 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv1, hw1]
      simp only [mul_zero, sub_zero, mul_one, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg (-((1 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w)]
  have hqb : dist q b = 1 := by
    have : q - b = -((1 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w := by simp only [q, v, m]; module
    rw [dist_eq_norm, this]
    have hsq : ‖-((1 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv1, hw1]
      simp only [mul_zero, add_zero, mul_one, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    nlinarith [norm_nonneg (-((1 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w)]
  have hpq : dist p q = 1 := by
    have : p - q = -v := by simp only [p, q]; module
    rw [dist_eq_norm, this, norm_neg, hv1]
  have ham : dist a m = 1 := by
    have : a - m = -v := by simp only [v, m]; module
    rw [dist_eq_norm, this, norm_neg, hv1]
  have hmb : dist m b = 1 := by
    have : m - b = -v := by simp only [v]; module
    rw [dist_eq_norm, this, norm_neg, hv1]
  have haq : dist a q = Real.sqrt 3 := by
    have : a - q = -((3 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w := by
      simp only [q, v, m]; module
    rw [dist_eq_norm, this]
    have hsq : ‖-((3 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2 = 3 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv1, hw1]
      simp only [mul_zero, sub_zero, mul_one, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    calc ‖-((3 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w‖
        = Real.sqrt (‖-((3 / 2 : ℝ)) • v - ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 3 := by rw [hsq]
  have hpb : dist p b = Real.sqrt 3 := by
    have : p - b = -((3 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w := by
      simp only [p, v]; module
    rw [dist_eq_norm, this]
    have hsq : ‖-((3 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2 = 3 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        inner_smul_left, inner_smul_right, hvw, hv1, hw1]
      simp only [mul_zero, add_zero, mul_one, div_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      norm_num
    calc ‖-((3 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w‖
        = Real.sqrt (‖-((3 / 2 : ℝ)) • v + ((Real.sqrt 3 / 2 : ℝ)) • w‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt 3 := by rw [hsq]
  -- Now transfer to `f`:
  let A : E2 := f a - f m
  let P : E2 := f p - f m
  let Q : E2 := f q - f m
  let B : E2 := f b - f m
  have hA1 : ‖A‖ = 1 := by simpa [A, dist_eq_norm] using hf a m ham
  have hP1 : ‖P‖ = 1 := by simpa [P, dist_eq_norm, norm_sub_rev] using hf m p hmp
  have hQ1 : ‖Q‖ = 1 := by simpa [Q, dist_eq_norm, norm_sub_rev] using hf m q hmq
  have hB1 : ‖B‖ = 1 := by simpa [B, dist_eq_norm, norm_sub_rev] using hf m b hmb
  have hAP : @inner ℝ E2 _ A P = 1 / 2 := by
    have h1 : ‖A - P‖ ^ 2 = 1 := by
      have : A - P = f a - f p := by simp only [A, P]; abel
      rw [this, ← dist_eq_norm, hf a p hap]; norm_num
    rw [norm_sub_sq_real, hA1, hP1] at h1; linarith
  have hPQ : @inner ℝ E2 _ P Q = 1 / 2 := by
    have h1 : ‖P - Q‖ ^ 2 = 1 := by
      have : P - Q = f p - f q := by simp only [P, Q]; abel
      rw [this, ← dist_eq_norm, hf p q hpq]; norm_num
    rw [norm_sub_sq_real, hP1, hQ1] at h1; linarith
  have hQB : @inner ℝ E2 _ Q B = 1 / 2 := by
    have h1 : ‖Q - B‖ ^ 2 = 1 := by
      have : Q - B = f q - f b := by simp only [Q, B]; abel
      rw [this, ← dist_eq_norm, hf q b hqb]; norm_num
    rw [norm_sub_sq_real, hQ1, hB1] at h1; linarith
  have hAQ : @inner ℝ E2 _ A Q = -(1 / 2) := by
    have h3 : ‖A - Q‖ ^ 2 = 3 := by
      have : A - Q = f a - f q := by simp only [A, Q]; abel
      rw [this, ← dist_eq_norm, preserves_sqrt3 f hf haq, Real.sq_sqrt (by norm_num)]
    rw [norm_sub_sq_real, hA1, hQ1] at h3; linarith
  have hPB : @inner ℝ E2 _ P B = -(1 / 2) := by
    have h3 : ‖P - B‖ ^ 2 = 3 := by
      have : P - B = f p - f b := by simp only [P, B]; abel
      rw [this, ← dist_eq_norm, preserves_sqrt3 f hf hpb, Real.sq_sqrt (by norm_num)]
    rw [norm_sub_sq_real, hP1, hB1] at h3; linarith
  have hQAP : Q + A - P = 0 := by
    rw [← norm_eq_zero]
    have hsq : ‖(Q + A) - P‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, hQ1, hA1, hP1]
      rw [real_inner_comm (x := A) (y := Q), hAQ, real_inner_comm (x := P) (y := Q), hPQ, hAP]
      norm_num
    nlinarith [norm_nonneg (Q + A - P)]
  have hBPQ : B + P - Q = 0 := by
    rw [← norm_eq_zero]
    have hsq : ‖(B + P) - Q‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left, hB1, hP1, hQ1]
      rw [real_inner_comm (x := P) (y := B), hPB, real_inner_comm (x := Q) (y := B), hQB, hPQ]
      norm_num
    nlinarith [norm_nonneg (B + P - Q)]
  have hAB : A - B = (2 : ℝ) • A := by
    have h1 : Q + A = P := sub_eq_zero.mp hQAP
    have h2 : B + P = Q := sub_eq_zero.mp hBPQ
    have h0 : A + B = 0 := by
      calc A + B = (P - Q) + (Q - P) := by
            rw [show A = P - Q by rw [← h1]; abel, show B = Q - P by rw [← h2]; abel]
        _ = 0 := by abel
    have hB_neg : B = -A := eq_neg_of_add_eq_zero_right h0
    rw [hB_neg, sub_neg_eq_add]
    module
  have hfab : f a - f b = A - B := by simp only [A, B]; abel
  rw [dist_eq_norm, hfab, hAB, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hA1, mul_one]

/-- Preserving distance `1` in `E2` implies preserving all positive integer distances `n : ℕ`. -/
private lemma preserves_nat (f : E2 → E2) (hf : ∀ x y : E2, dist x y = 1 → dist (f x) (f y) = 1)
    (n : ℕ) (hn : 1 ≤ n) : ∀ a b : E2, dist a b = n → dist (f a) (f b) = n := by
  have hcol : ∀ a b : E2, ∀ k : ℕ, 1 ≤ k → dist a b = k →
      ∃ x : ℕ → E2, x 0 = a ∧ x k = b ∧ ∀ i < k, dist (x i) (x (i + 1)) = 1 ∧
        ∀ i, i + 1 < k → dist (x i) (x (i + 2)) = 2 := by
    intro a b k hk hab
    let v : E2 := (1 / (k : ℝ)) • (b - a)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hv1 : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [dist_comm, dist_eq_norm] at hab
      rw [hab, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos)]
    refine ⟨fun i => a + (i : ℝ) • v, ?_, ?_, ?_⟩
    · simp
    · simp only [v, smul_smul, mul_one_div, div_self (ne_of_gt hk_pos), one_smul]
      abel
    · intro i hi
      constructor
      · have hdiff : (a + (i : ℝ) • v) - (a + ((i + 1 : ℕ) : ℝ) • v) = -v := by
          push_cast; module
        rw [dist_eq_norm, hdiff, norm_neg, hv1]
      · intro i2 hi2
        have hdiff : (a + (i2 : ℝ) • v) - (a + ((i2 + 2 : ℕ) : ℝ) • v) = -((2 : ℝ) • v) := by
          push_cast; module
        dsimp only
        rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num),
          hv1, mul_one]
  intro a b hab
  obtain ⟨x, hx0, hxk, hstep⟩ := hcol a b n hn hab
  have hstep_f : ∀ i < n, f (x (i + 1)) - f (x i) = f (x 1) - f (x 0) := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have hih := ih (Nat.lt_of_succ_lt hi)
      have h1 := hf (x i) (x (i + 1)) (hstep i (Nat.lt_of_succ_lt hi)).1
      have h2 := hf (x (i + 1)) (x (i + 2)) (hstep (i + 1) hi).1
      have h20 := preserves_two f hf ((hstep i (Nat.lt_of_succ_lt hi)).2 i hi)
      let u : E2 := f (x (i + 1)) - f (x i)
      let w : E2 := f (x (i + 2)) - f (x (i + 1))
      have hu1 : ‖u‖ = 1 := by simpa [u, dist_eq_norm, norm_sub_rev] using h1
      have hw1 : ‖w‖ = 1 := by simpa [w, dist_eq_norm, norm_sub_rev] using h2
      have huw2 : ‖u + w‖ = 2 := by
        have : u + w = f (x (i + 2)) - f (x i) := by simp only [u, w]; abel
        simpa [this, dist_eq_norm, norm_sub_rev] using h20
      have huw_eq : u = w := by
        rw [← sub_eq_zero, ← norm_eq_zero]
        have hsq : ‖u - w‖ ^ 2 = 0 := by
          have hadd : ‖u + w‖ ^ 2 = 4 := by rw [huw2]; norm_num
          rw [norm_add_sq_real, hu1, hw1] at hadd
          rw [norm_sub_sq_real, hu1, hw1]
          linarith
        nlinarith [norm_nonneg (u - w)]
      rw [← hih]
      exact huw_eq.symm
  have hsum : f b - f a = (n : ℝ) • (f (x 1) - f (x 0)) := by
    have htelesc : ∀ m ≤ n, f (x m) - f (x 0) = (m : ℝ) • (f (x 1) - f (x 0)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (Nat.le_of_succ_le hm)
        have h2 := hstep_f m hm
        calc f (x (m + 1)) - f (x 0)
            = (f (x (m + 1)) - f (x m)) + (f (x m) - f (x 0)) := by abel
          _ = (f (x 1) - f (x 0)) + (m : ℝ) • (f (x 1) - f (x 0)) := by rw [h2, h1]
          _ = ((m + 1 : ℕ) : ℝ) • (f (x 1) - f (x 0)) := by push_cast; module
    rw [← hx0, ← hxk]
    exact htelesc n le_rfl
  have hfx01 : ‖f (x 1) - f (x 0)‖ = 1 := by
    have := hf (x 0) (x 1) (hstep 0 hn).1
    rwa [dist_eq_norm, norm_sub_rev] at this
  rw [dist_eq_norm, norm_sub_rev, hsum, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg n), hfx01, mul_one]

/-- Preserving distance `1` in `E2` implies preserving `1 / k` for all `k ≥ 1`. -/
private lemma preserves_inv_nat (f : E2 → E2) (hf : ∀ x y : E2, dist x y = 1 → dist (f x) (f y) = 1)
    (k : ℕ) (hk : 1 ≤ k) {a b : E2} (hab : dist a b = 1 / (k : ℝ)) :
    dist (f a) (f b) = 1 / (k : ℝ) := by
  by_cases hk1 : k = 1
  · subst hk1; simpa using hf a b (by simpa using hab)
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hab_lt2 : dist a b < 2 := by
    rw [hab, div_lt_iff₀ hk_pos]
    have : (1 : ℝ) < 2 * k := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      linarith
    exact this
  have hab_pos : 0 < dist a b := by rw [hab]; positivity
  obtain ⟨w, haw, hbw⟩ := exists_unit_apex (r := 1 / (k : ℝ)) (by positivity) (by rw [← hab]; exact hab_lt2) hab
  let u : E2 := w + (k : ℝ) • (a - w)
  let v : E2 := w + (k : ℝ) • (b - w)
  have hwu : dist w u = k := by
    have : w - u = -((k : ℝ) • (a - w)) := by simp only [u]; module
    rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
    rw [dist_eq_norm, norm_sub_rev] at haw
    rw [norm_sub_rev a w, haw, mul_one]
  have hwv : dist w v = k := by
    have : w - v = -((k : ℝ) • (b - w)) := by simp only [v]; module
    rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos]
    rw [dist_eq_norm, norm_sub_rev] at hbw
    rw [norm_sub_rev b w, hbw, mul_one]
  have hau : dist a u = ((k - 1 : ℕ) : ℝ) := by
    have : a - u = -(((k - 1 : ℕ) : ℝ) • (a - w)) := by
      simp only [u]; rw [Nat.cast_sub hk, Nat.cast_one]; module
    rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    rw [dist_eq_norm, norm_sub_rev] at haw
    rw [norm_sub_rev a w, haw, mul_one]
  have hbv : dist b v = ((k - 1 : ℕ) : ℝ) := by
    have : b - v = -(((k - 1 : ℕ) : ℝ) • (b - w)) := by
      simp only [v]; rw [Nat.cast_sub hk, Nat.cast_one]; module
    rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg _)]
    rw [dist_eq_norm, norm_sub_rev] at hbw
    rw [norm_sub_rev b w, hbw, mul_one]
  have huv : dist u v = 1 := by
    have : u - v = (k : ℝ) • (a - b) := by simp only [u, v]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos,
      ← dist_eq_norm, hab, mul_one_div, div_self (ne_of_gt hk_pos)]
  have hfwu := preserves_nat f hf k hk w u hwu
  have hfwv := preserves_nat f hf k hk w v hwv
  have hfau := preserves_nat f hf (k - 1) (by omega) a u hau
  have hfbv := preserves_nat f hf (k - 1) (by omega) b v hbv
  have hfaw := hf a w haw
  have hfbw := hf b w hbw
  have hfuv := hf u v huv
  -- Collinearity on `(f w, f a, f u)`:
  have hcol_a : f a - f w = (1 / (k : ℝ)) • (f u - f w) := by
    let p₁ : E2 := f a - f w
    let p₂ : E2 := f u - f a
    have hp₁ : ‖p₁‖ = 1 := by simpa [p₁, dist_eq_norm, norm_sub_rev] using hfaw
    have hp₂ : ‖p₂‖ = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one] at hfau
      simpa [p₂, dist_eq_norm, norm_sub_rev] using hfau
    have hp₁₂ : ‖p₁ + p₂‖ = k := by
      have : p₁ + p₂ = f u - f w := by simp only [p₁, p₂]; abel
      simpa [this, dist_eq_norm, norm_sub_rev] using hfwu
    have hinner : @inner ℝ E2 _ p₁ p₂ = (k : ℝ) - 1 := by
      have hsq : ‖p₁ + p₂‖ ^ 2 = (k : ℝ) ^ 2 := by rw [hp₁₂]
      rw [norm_add_sq_real, hp₁, hp₂] at hsq
      linarith
    have hzero : ‖((k : ℝ) - 1) • p₁ - p₂‖ ^ 2 = 0 := by
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk_ge1),
        real_inner_smul_left, hp₁, hp₂, hinner]
      ring
    have heq : ((k : ℝ) - 1) • p₁ = p₂ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (((k : ℝ) - 1) • p₁ - p₂)]))
    have hsum : f u - f w = (k : ℝ) • p₁ := by
      calc f u - f w = p₁ + p₂ := by simp only [p₁, p₂]; abel
        _ = p₁ + ((k : ℝ) - 1) • p₁ := by rw [heq]
        _ = (k : ℝ) • p₁ := by module
    rw [hsum, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
  have hcol_b : f b - f w = (1 / (k : ℝ)) • (f v - f w) := by
    let p₁ : E2 := f b - f w
    let p₂ : E2 := f v - f b
    have hp₁ : ‖p₁‖ = 1 := by simpa [p₁, dist_eq_norm, norm_sub_rev] using hfbw
    have hp₂ : ‖p₂‖ = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one] at hfbv
      simpa [p₂, dist_eq_norm, norm_sub_rev] using hfbv
    have hp₁₂ : ‖p₁ + p₂‖ = k := by
      have : p₁ + p₂ = f v - f w := by simp only [p₁, p₂]; abel
      simpa [this, dist_eq_norm, norm_sub_rev] using hfwv
    have hinner : @inner ℝ E2 _ p₁ p₂ = (k : ℝ) - 1 := by
      have hsq : ‖p₁ + p₂‖ ^ 2 = (k : ℝ) ^ 2 := by rw [hp₁₂]
      rw [norm_add_sq_real, hp₁, hp₂] at hsq
      linarith
    have hzero : ‖((k : ℝ) - 1) • p₁ - p₂‖ ^ 2 = 0 := by
      have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hk_ge1),
        real_inner_smul_left, hp₁, hp₂, hinner]
      ring
    have heq : ((k : ℝ) - 1) • p₁ = p₂ := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (((k : ℝ) - 1) • p₁ - p₂)]))
    have hsum : f v - f w = (k : ℝ) • p₁ := by
      calc f v - f w = p₁ + p₂ := by simp only [p₁, p₂]; abel
        _ = p₁ + ((k : ℝ) - 1) • p₁ := by rw [heq]
        _ = (k : ℝ) • p₁ := by module
    rw [hsum, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
  have hdiff : f a - f b = (1 / (k : ℝ)) • (f u - f v) := by
    calc f a - f b = (f a - f w) - (f b - f w) := by abel
      _ = (1 / (k : ℝ)) • (f u - f w) - (1 / (k : ℝ)) • (f v - f w) := by rw [hcol_a, hcol_b]
      _ = (1 / (k : ℝ)) • (f u - f v) := by module
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
    ← dist_eq_norm, hfuv, mul_one]

/-- Helper: if `dist x y < 2 / k` (`k ≥ 1`), then `dist (f x) (f y) ≤ 2 / k`. -/
private lemma dist_le_two_div_of_lt (f : E2 → E2)
    (hf : ∀ x y : E2, dist x y = 1 → dist (f x) (f y) = 1)
    (k : ℕ) (hk : 1 ≤ k) {x y : E2} (hxy : dist x y < 2 / (k : ℝ)) :
    dist (f x) (f y) ≤ 2 / (k : ℝ) := by
  by_cases heq : x = y
  · rw [heq, dist_self]; positivity
  have hpos : 0 < dist x y := dist_pos.mpr heq
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h_scaled : dist ((k : ℝ) • x) ((k : ℝ) • y) < 2 := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, ← dist_eq_norm]
    rw [lt_div_iff₀ hk_pos] at hxy
    linarith
  have h_scaled_pos : 0 < dist ((k : ℝ) • x) ((k : ℝ) • y) := by
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hk_pos, ← dist_eq_norm]
    positivity
  obtain ⟨z', hxz', hyz'⟩ := exists_unit_apex h_scaled_pos h_scaled rfl
  let z : E2 := (1 / (k : ℝ)) • z'
  have hxz : dist x z = 1 / (k : ℝ) := by
    have : x - z = (1 / (k : ℝ)) • ((k : ℝ) • x - z') := by
      simp only [z, smul_sub, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, hxz', mul_one]
  have hyz : dist y z = 1 / (k : ℝ) := by
    have : y - z = (1 / (k : ℝ)) • ((k : ℝ) • y - z') := by
      simp only [z, smul_sub, smul_smul, one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), one_smul]
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      ← dist_eq_norm, hyz', mul_one]
  calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f z) (f y) := dist_triangle _ _ _
    _ = 1 / (k : ℝ) + 1 / (k : ℝ) := by
        rw [preserves_inv_nat f hf k hk hxz, dist_comm (f z) (f y), preserves_inv_nat f hf k hk hyz]
    _ = 2 / (k : ℝ) := by ring

/-- **Beckman-Quarles theorem**: any map `f : ℝ² → ℝ²` preserving distance `1` is a global
isometry. -/
public theorem beckman_quarles (f : E2 → E2)
    (hf : ∀ x y : E2, dist x y = 1 → dist (f x) (f y) = 1) :
    ∀ x y : E2, dist (f x) (f y) = dist x y := by
  have hle : ∀ x y : E2, dist (f x) (f y) ≤ dist x y := by
    intro x y
    by_cases heq : x = y
    · rw [heq, dist_self, dist_self]
    have hpos : 0 < dist x y := dist_pos.mpr heq
    suffices h : ∀ k : ℕ, 1 ≤ k → dist (f x) (f y) ≤ dist x y + 2 / (k : ℝ) by
      by_contra hgt
      push Not at hgt
      obtain ⟨k, hk⟩ := exists_nat_gt (2 / (dist (f x) (f y) - dist x y))
      have hk1 : 1 ≤ k := by
        have : (0 : ℝ) < 2 / (dist (f x) (f y) - dist x y) := by
          apply div_pos (by norm_num) (sub_pos.mpr hgt)
        have : (0 : ℝ) < k := lt_trans this hk
        exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have h2k : 2 / (k : ℝ) < dist (f x) (f y) - dist x y := by
        rw [div_lt_iff₀ hk_pos]
        rw [div_lt_iff₀ (sub_pos.mpr hgt)] at hk
        linarith
      linarith [h k hk1]
    intro k hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let m : ℕ := Nat.floor (k * dist x y)
    have hm_le : (m : ℝ) ≤ k * dist x y := Nat.floor_le (by positivity)
    have hm_lt : k * dist x y < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    let u : E2 := (1 / dist x y) • (y - x)
    have hu1 : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm,
        dist_comm, one_div, inv_mul_cancel₀ (ne_of_gt (dist_comm x y ▸ hpos))]
    let p : ℕ → E2 := fun i => x + ((i : ℝ) / k) • u
    have hp_step : ∀ i : ℕ, dist (f (p i)) (f (p (i + 1))) = 1 / (k : ℝ) := by
      intro i
      apply preserves_inv_nat f hf k hk
      have : p i - p (i + 1) = (-(1 / (k : ℝ))) • u := by
        simp only [p]; push_cast; module
      rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity),
        hu1, mul_one]
    have hwalk : dist (f x) (f (p m)) ≤ (m : ℝ) / k := by
      have hx0 : p 0 = x := by simp [p]
      rw [← hx0]
      clear hx0
      induction m with
      | zero => simp
      | succ m ih =>
        calc dist (f (p 0)) (f (p (m + 1)))
            ≤ dist (f (p 0)) (f (p m)) + dist (f (p m)) (f (p (m + 1))) := dist_triangle _ _ _
          _ ≤ (m : ℝ) / k + 1 / (k : ℝ) := add_le_add ih (le_of_eq (hp_step m))
          _ = ((m + 1 : ℕ) : ℝ) / k := by push_cast; ring
    have hrem : dist (p m) y < 2 / (k : ℝ) := by
      have hy_eq : y - x = (dist x y) • u := by
        simp only [u, smul_smul, mul_one_div_cancel (ne_of_gt hpos), one_smul]
      have hdiff : p m - y = ((m : ℝ) / k - dist x y) • u := by
        calc p m - y = (x + ((m : ℝ) / k) • u) - y := rfl
          _ = ((m : ℝ) / k) • u - (y - x) := by abel
          _ = ((m : ℝ) / k) • u - (dist x y) • u := by rw [hy_eq]
          _ = ((m : ℝ) / k - dist x y) • u := by module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, hu1, mul_one, abs_lt]
      have h1 : dist x y < (m : ℝ) / k + 1 / k := by
        rw [← add_div, lt_div_iff₀ hk_pos]; linarith
      have h2 : (1 : ℝ) / k < 2 / k := div_lt_div_of_pos_right (by norm_num) hk_pos
      have h3 : (m : ℝ) / k ≤ dist x y := (div_le_iff₀ hk_pos).mpr (by linarith)
      constructor <;> linarith
    have hfrem := dist_le_two_div_of_lt f hf k hk hrem
    have hmk : (m : ℝ) / k ≤ dist x y := (div_le_iff₀ hk_pos).mpr (by linarith)
    calc dist (f x) (f y) ≤ dist (f x) (f (p m)) + dist (f (p m)) (f y) := dist_triangle _ _ _
      _ ≤ (m : ℝ) / k + 2 / (k : ℝ) := add_le_add hwalk hfrem
      _ ≤ dist x y + 2 / (k : ℝ) := by linarith
  intro x y
  apply le_antisymm (hle x y)
  by_cases heq : x = y
  · rw [heq, dist_self, dist_self]
  have hpos : 0 < dist x y := dist_pos.mpr heq
  obtain ⟨N, hN⟩ := exists_nat_gt (dist x y)
  have hN1 : 1 ≤ N := by
    have : (0 : ℝ) < N := lt_trans hpos hN
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp this)
  let u : E2 := (1 / dist x y) • (y - x)
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm,
      dist_comm, one_div, inv_mul_cancel₀ (ne_of_gt (dist_comm x y ▸ hpos))]
  let z : E2 := x + (N : ℝ) • u
  have hxz : dist x z = N := by
    have : x - z = -((N : ℝ) • u) := by simp only [z]; module
    rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg N), hu1, mul_one]
  have hyz : dist y z = (N : ℝ) - dist x y := by
    have : y - z = -(((N : ℝ) - dist x y) • u) := by
      simp only [z, u]
      have h1 : y - x = (dist x y) • ((1 / dist x y) • (y - x)) := by
        rw [smul_smul, mul_one_div_cancel (ne_of_gt hpos), one_smul]
      calc y - (x + (N : ℝ) • ((1 / dist x y) • (y - x)))
          = (y - x) - (N : ℝ) • ((1 / dist x y) • (y - x)) := by abel
        _ = (dist x y) • ((1 / dist x y) • (y - x)) -
            (N : ℝ) • ((1 / dist x y) • (y - x)) := by rw [← h1]
        _ = -(((N : ℝ) - dist x y) • ((1 / dist x y) • (y - x))) := by module
    rw [dist_eq_norm, this, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hN), hu1, mul_one]
  have hfxz : dist (f x) (f z) = N := preserves_nat f hf N hN1 x z hxz
  have hfyz : dist (f y) (f z) ≤ (N : ℝ) - dist x y := hyz ▸ hle y z
  linarith [dist_triangle (f x) (f y) (f z)]

end BeckmanQuarles
