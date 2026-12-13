module

public import Mathlib

public section

/-!
# The Conway Circle Theorem

This file formalizes **Conway's circle theorem** in any real inner product space `E`
(including `EuclideanSpace ℝ (Fin 2)`):

For any non-degenerate triangle `A B C` with side lengths `a = dist B C`, `b = dist C A`,
`c = dist A B`, semiperimeter `s = (a + b + c) / 2`, incenter
`I = (a / (a + b + c)) • A + (b / (a + b + c)) • B + (c / (a + b + c)) • C`, and inradius
`r = √((s - a) * (s - b) * (s - c) / s)`:

Extending each side past both of its endpoints by the length of the opposite side produces
six points:
- `extAB A B C = A + (a / c) • (A - B)` (extending `BA` past `A` by `a`)
- `extBA A B C = B + (b / c) • (B - A)` (extending `AB` past `B` by `b`)
- `extBC A B C = B + (b / a) • (B - C)` (extending `CB` past `B` by `b`)
- `extCB A B C = C + (c / a) • (C - B)` (extending `BC` past `C` by `c`)
- `extCA A B C = C + (c / b) • (C - A)` (extending `AC` past `C` by `c`)
- `extAC A B C = A + (a / b) • (A - C)` (extending `CA` past `A` by `a`)

All six points lie on a single circle (the **Conway circle**) centered at the incenter `I`
with radius `√(r ^ 2 + s ^ 2)`.
-/

namespace ConwayCircle

section InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Semiperimeter `s = (dist B C + dist C A + dist A B) / 2` of triangle `A B C`. -/
noncomputable def semiperimeter (A B C : E) : ℝ :=
  (dist B C + dist C A + dist A B) / 2

/-- Incenter `I` of triangle `A B C` as the barycentric combination with weights
`a = dist B C`, `b = dist C A`, `c = dist A B`. -/
noncomputable def incenter (A B C : E) : E :=
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let p := a + b + c
  (a / p) • A + (b / p) • B + (c / p) • C

/-- Inradius `r = √((s - a) * (s - b) * (s - c) / s)` of triangle `A B C`. -/
noncomputable def inradius (A B C : E) : ℝ :=
  let a := dist B C
  let b := dist C A
  let c := dist A B
  let s := semiperimeter A B C
  Real.sqrt ((s - a) * (s - b) * (s - c) / s)

/-- Point obtained by extending side `BA` past `A` by length `a = dist B C`. -/
noncomputable def conwayPoint (A B C : E) : E :=
  A + (dist B C / dist A B) • (A - B)

theorem incenter_perm_rot (A B C : E) : incenter B C A = incenter A B C := by
  simp only [incenter, dist_comm]
  have hp : dist A C + dist A B + dist B C = dist B C + dist A C + dist A B := by ring
  rw [hp]
  abel

theorem incenter_perm_swap (A B C : E) : incenter A C B = incenter A B C := by
  simp only [incenter, dist_comm]
  have hp' : dist B C + dist A B + dist A C = dist B C + dist A C + dist A B := by ring
  rw [hp']
  abel

omit [InnerProductSpace ℝ E] in
theorem semiperimeter_perm_rot (A B C : E) : semiperimeter B C A = semiperimeter A B C := by
  simp only [semiperimeter]
  ring

omit [InnerProductSpace ℝ E] in
theorem semiperimeter_perm_swap (A B C : E) : semiperimeter A C B = semiperimeter A B C := by
  simp only [semiperimeter, dist_comm]
  ring

omit [InnerProductSpace ℝ E] in
theorem inradius_perm_rot (A B C : E) : inradius B C A = inradius A B C := by
  simp only [inradius, semiperimeter_perm_rot]
  congr 2
  ring

omit [InnerProductSpace ℝ E] in
theorem inradius_perm_swap (A B C : E) : inradius A C B = inradius A B C := by
  simp only [inradius, semiperimeter_perm_swap, dist_comm]
  congr 2
  ring

private theorem inner_sub_eq (A B C : E) :
    inner ℝ (B - A) (C - A) = (dist A B ^ 2 + dist C A ^ 2 - dist B C ^ 2) / 2 := by
  have h : dist B C ^ 2 = dist A B ^ 2 + dist C A ^ 2 - 2 * inner ℝ (B - A) (C - A) := by
    have hvec : B - C = (B - A) - (C - A) := by abel
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hvec, norm_sub_sq_real, norm_sub_rev B A]
    ring
  linarith

/-- Key identity: for any triangle `A B C` with nonzero side lengths `a, b, c`,
`dist (conwayPoint A B C) (incenter A B C) ^ 2 = inradius A B C ^ 2 + semiperimeter A B C ^ 2`. -/
theorem dist_sq_conwayPoint_incenter {A B C : E}
    (ha : dist B C ≠ 0) (hb : dist C A ≠ 0) (hc : dist A B ≠ 0) :
    dist (conwayPoint A B C) (incenter A B C) ^ 2 =
      inradius A B C ^ 2 + semiperimeter A B C ^ 2 := by
  set a := dist B C
  set b := dist C A
  set c := dist A B
  set s := semiperimeter A B C
  have ha_pos : 0 < a := lt_of_le_of_ne dist_nonneg ha.symm
  have hb_pos : 0 < b := lt_of_le_of_ne dist_nonneg hb.symm
  have hc_pos : 0 < c := lt_of_le_of_ne dist_nonneg hc.symm
  have hp_pos : 0 < a + b + c := by linarith
  have hs_pos : 0 < s := by simp only [s, semiperimeter]; linarith
  have hs_eq : 2 * s = a + b + c := by simp only [s, semiperimeter]; ring
  let u := B - A
  let v := C - A
  have hu_sq : inner ℝ u u = c ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm]
  have hv_sq : inner ℝ v v = b ^ 2 := by
    rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
  have huv : inner ℝ u v = (c ^ 2 + b ^ 2 - a ^ 2) / 2 := inner_sub_eq A B C
  let T : E := A + ((s - a) / c) • u
  have hPT : conwayPoint A B C - T = (-(s / c)) • u := by
    simp only [conwayPoint, T, u]
    rw [show dist B C = a from rfl, show dist A B = c from rfl]
    calc A + (a / c) • (A - B) - (A + ((s - a) / c) • (B - A))
        = A + (-(a / c)) • (B - A) - (A + ((s - a) / c) • (B - A)) := by
            rw [show A - B = -(B - A) from by abel, smul_neg, neg_smul]
      _ = (-(a / c) - (s - a) / c) • (B - A) := by rw [sub_smul]; abel
      _ = (-(s / c)) • (B - A) := by congr 1; ring
  have hIA : incenter A B C - A = (b / (a + b + c)) • u + (c / (a + b + c)) • v := by
    simp only [incenter, u, v]
    rw [show dist B C = a from rfl, show dist C A = b from rfl, show dist A B = c from rfl]
    have hsum : (1 : ℝ) = a / (a + b + c) + b / (a + b + c) + c / (a + b + c) := by
      field_simp [hp_pos.ne']
    calc (a / (a + b + c)) • A + (b / (a + b + c)) • B + (c / (a + b + c)) • C - A
        = (a / (a + b + c)) • A + (b / (a + b + c)) • B + (c / (a + b + c)) • C -
            (a / (a + b + c) + b / (a + b + c) + c / (a + b + c)) • A := by
          rw [← hsum, one_smul]
      _ = (b / (a + b + c)) • (B - A) + (c / (a + b + c)) • (C - A) := by
          simp only [add_smul, smul_sub]
          abel
  have hTI : T - incenter A B C =
      ((s - a) / c - b / (a + b + c)) • u - (c / (a + b + c)) • v := by
    have h1 : T - incenter A B C = (T - A) - (incenter A B C - A) := by abel
    rw [h1, hIA]
    have hTA : T - A = ((s - a) / c) • u := by simp [T]
    rw [hTA, sub_smul]
    abel
  have h_orth : inner ℝ u (T - incenter A B C) = 0 := by
    rw [hTI, inner_sub_right, inner_smul_right, inner_smul_right, hu_sq, huv]
    field_simp [hc, hp_pos.ne']
    rw [show s = (a + b + c) / 2 from rfl]
    ring
  have h_pt_ti_orth : inner ℝ (conwayPoint A B C - T) (T - incenter A B C) = 0 := by
    rw [hPT, inner_smul_left, h_orth, mul_zero]
  have h_pyth : dist (conwayPoint A B C) (incenter A B C) ^ 2 =
      ‖conwayPoint A B C - T‖ ^ 2 + ‖T - incenter A B C‖ ^ 2 := by
    have hsum : conwayPoint A B C - incenter A B C =
        (conwayPoint A B C - T) + (T - incenter A B C) := by abel
    rw [dist_eq_norm, hsum, norm_add_sq_real, h_pt_ti_orth]
    ring
  have h_pt_norm : ‖conwayPoint A B C - T‖ ^ 2 = s ^ 2 := by
    rw [hPT, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← real_inner_self_eq_norm_sq, hu_sq]
    field_simp [hc]
  have h_ti_norm : ‖T - incenter A B C‖ ^ 2 = (s - a) * (s - b) * (s - c) / s := by
    rw [← real_inner_self_eq_norm_sq, hTI]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial, hu_sq, hv_sq]
    have hvu : inner ℝ v u = (c ^ 2 + b ^ 2 - a ^ 2) / 2 := (real_inner_comm u v).trans huv
    rw [hvu, huv]
    field_simp [hc, hp_pos.ne', hs_pos.ne']
    rw [show s = (a + b + c) / 2 from rfl]
    ring
  have h_rad_nonneg : 0 ≤ (s - a) * (s - b) * (s - c) / s := by
    have h1 : a ≤ b + c := by
      have := dist_triangle B A C
      rw [dist_comm B A, dist_comm A C] at this
      linarith
    have h2 : b ≤ c + a := by
      have := dist_triangle C B A
      rw [dist_comm C B, dist_comm B A] at this
      linarith
    have h3 : c ≤ a + b := by
      have := dist_triangle A C B
      rw [dist_comm A C, dist_comm C B] at this
      linarith
    have hxa : 0 ≤ s - a := by simp only [s, semiperimeter]; linarith
    have hxb : 0 ≤ s - b := by simp only [s, semiperimeter]; linarith
    have hxc : 0 ≤ s - c := by simp only [s, semiperimeter]; linarith
    exact div_nonneg (mul_nonneg (mul_nonneg hxa hxb) hxc) hs_pos.le
  have h_r_sq : inradius A B C ^ 2 = (s - a) * (s - b) * (s - c) / s := by
    simp only [inradius]
    exact Real.sq_sqrt h_rad_nonneg
  rw [h_pyth, h_pt_norm, h_ti_norm, h_r_sq]
  ring

/-- **Conway's Circle Theorem**:
All six points obtained by extending the sides of a non-degenerate triangle `A B C` past
each endpoint by the length of the opposite side lie on a single circle centered at the
incenter `I = incenter A B C` with radius `R = √(inradius A B C ^ 2 + semiperimeter A B C ^ 2)`. -/
theorem conway_circle_theorem {A B C : E}
    (ha : dist B C ≠ 0) (hb : dist C A ≠ 0) (hc : dist A B ≠ 0) :
    let I := incenter A B C
    let R := Real.sqrt (inradius A B C ^ 2 + semiperimeter A B C ^ 2)
    dist (conwayPoint A B C) I = R ∧
    dist (conwayPoint B A C) I = R ∧
    dist (conwayPoint B C A) I = R ∧
    dist (conwayPoint C B A) I = R ∧
    dist (conwayPoint C A B) I = R ∧
    dist (conwayPoint A C B) I = R := by
  intro I R
  have hd : ∀ {X Y Z : E}, dist Y Z ≠ 0 → dist Z X ≠ 0 → dist X Y ≠ 0 →
      dist (conwayPoint X Y Z) (incenter X Y Z) =
        Real.sqrt (inradius X Y Z ^ 2 + semiperimeter X Y Z ^ 2) := by
    intro X Y Z h1 h2 h3
    rw [← Real.sqrt_sq dist_nonneg, dist_sq_conwayPoint_incenter h1 h2 h3]
  have hi12 : incenter B A C = I := by rw [incenter_perm_swap, incenter_perm_rot]
  have hi23 : incenter B C A = I := incenter_perm_rot A B C
  have hi31 : incenter C A B = I := by rw [incenter_perm_rot, incenter_perm_rot]
  have hi13 : incenter C B A = I := by rw [incenter_perm_swap, incenter_perm_rot, incenter_perm_rot]
  have hi13' : incenter A C B = I := incenter_perm_swap A B C
  have hr12 : inradius B A C = inradius A B C := by rw [inradius_perm_swap, inradius_perm_rot]
  have hr31 : inradius C A B = inradius A B C := by rw [inradius_perm_rot, inradius_perm_rot]
  have hr13 : inradius C B A = inradius A B C := by rw [inradius_perm_swap, inradius_perm_rot, inradius_perm_rot]
  have hs12 : semiperimeter B A C = semiperimeter A B C := by rw [semiperimeter_perm_swap, semiperimeter_perm_rot]
  have hs31 : semiperimeter C A B = semiperimeter A B C := by rw [semiperimeter_perm_rot, semiperimeter_perm_rot]
  have hs13 : semiperimeter C B A = semiperimeter A B C := by rw [semiperimeter_perm_swap, semiperimeter_perm_rot, semiperimeter_perm_rot]
  refine ⟨hd ha hb hc, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hd (dist_comm C A ▸ hb) (dist_comm B C ▸ ha) (dist_comm A B ▸ hc)
    rwa [hi12, hr12, hs12] at h
  · have h := hd hb hc ha
    rwa [hi23, inradius_perm_rot, semiperimeter_perm_rot] at h
  · have h := hd (dist_comm A B ▸ hc) (dist_comm C A ▸ hb) (dist_comm B C ▸ ha)
    rwa [hi13, hr13, hs13] at h
  · have h := hd hc ha hb
    rwa [hi31, hr31, hs31] at h
  · have h := hd (dist_comm B C ▸ ha) (dist_comm A B ▸ hc) (dist_comm C A ▸ hb)
    rwa [hi13', inradius_perm_swap, semiperimeter_perm_swap] at h

end InnerProductSpace

end ConwayCircle
