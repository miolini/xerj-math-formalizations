module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic

/-!
# Fáry's Theorem (`Q4455031`)

Formalizes Fáry's theorem for finite plane triangulations: every combinatorial
plane triangulation admits a straight-line plane drawing in `ℝ²` with
injective vertices, non-crossing open edge segments, and positively oriented
triangular faces.
-/

namespace FaryTheorem

open Classical

public section

section PlaneGeometry2D

/-- 2D cross product / determinant `(q - p) × (r - p)`. -/
def orient (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

lemma orient_cyclic (p q r : ℝ × ℝ) : orient p q r = orient q r p := by
  simp only [orient]; ring

lemma orient_swap (p q r : ℝ × ℝ) : orient p q r = - orient p r q := by
  simp only [orient]; ring

/-- Point `z` lies in the closed triangle `p q r` (assuming `orient p q r > 0`). -/
def InClosedTriangle (z p q r : ℝ × ℝ) : Prop :=
  0 ≤ orient z p q ∧ 0 ≤ orient z q r ∧ 0 ≤ orient z r p

/-- Point `z` lies in the open triangle `p q r`. -/
def InOpenTriangle (z p q r : ℝ × ℝ) : Prop :=
  0 < orient z p q ∧ 0 < orient z q r ∧ 0 < orient z r p

/-- Two open line segments `(a, b)` and `(c, d)` are disjoint. -/
def OpenSegmentsDisjoint (a b c d : ℝ × ℝ) : Prop :=
  ∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < 1 → 0 < t₂ → t₂ < 1 →
    (a.1 + t₁ * (b.1 - a.1), a.2 + t₁ * (b.2 - a.2)) ≠
    (c.1 + t₂ * (d.1 - c.1), c.2 + t₂ * (d.2 - c.2))

lemma openSegmentsDisjoint_symm {a b c d : ℝ × ℝ}
    (h : OpenSegmentsDisjoint a b c d) : OpenSegmentsDisjoint c d a b := by
  intro t₁ t₂ ht10 ht11 ht20 ht21 heq
  exact h t₂ t₁ ht20 ht21 ht10 ht11 heq.symm

lemma orient_linear_comb (p q a b : ℝ × ℝ) (t : ℝ) :
    orient (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) p q =
    (1 - t) * orient a p q + t * orient b p q := by
  simp only [orient]; ring

lemma openSegment_strict_pos_of_endpoints {p q a b : ℝ × ℝ}
    (ha : 0 < orient a p q) (hb : 0 ≤ orient b p q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < orient (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) p q := by
  rw [orient_linear_comb]
  have h1 : 0 < (1 - t) * orient a p q := mul_pos (by linarith) ha
  have h2 : 0 ≤ t * orient b p q := mul_nonneg (by linarith) hb
  linarith

lemma openSegment_strict_pos_of_endpoints' {p q a b : ℝ × ℝ}
    (ha : 0 ≤ orient a p q) (hb : 0 < orient b p q) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < orient (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) p q := by
  rw [orient_linear_comb]
  have h1 : 0 ≤ (1 - t) * orient a p q := mul_nonneg (by linarith) ha
  have h2 : 0 < t * orient b p q := mul_pos ht0 hb
  linarith

/-- If `(a, b)` and `(c, d)` are separated by a line `p q`, their open segments are disjoint. -/
lemma openSegmentsDisjoint_of_line_sep {a b c d p q : ℝ × ℝ}
    (hab : 0 < orient a p q ∧ 0 ≤ orient b p q ∨ 0 ≤ orient a p q ∧ 0 < orient b p q)
    (hcd : orient c p q ≤ 0 ∧ orient d p q ≤ 0) :
    OpenSegmentsDisjoint a b c d := by
  intro t₁ t₂ ht10 ht11 ht20 ht21 heq
  have h_pos : 0 < orient (a.1 + t₁ * (b.1 - a.1), a.2 + t₁ * (b.2 - a.2)) p q := by
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact openSegment_strict_pos_of_endpoints ha hb ht10 ht11
    · exact openSegment_strict_pos_of_endpoints' ha hb ht10 ht11
  have h_nonpos : orient (c.1 + t₂ * (d.1 - c.1), c.2 + t₂ * (d.2 - c.2)) p q ≤ 0 := by
    rw [orient_linear_comb]
    have h1 : (1 - t₂) * orient c p q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hcd.1
    have h2 : t₂ * orient d p q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hcd.2
    linarith
  rw [heq] at h_pos
  linarith

/-- Positive-determinant affine map preserves orientation up to a positive factor. -/
lemma orient_affine (M₁₁ M₁₂ M₂₁ M₂₂ tx ty : ℝ) (_hdet : 0 < M₁₁ * M₂₂ - M₁₂ * M₂₁)
    (p q r : ℝ × ℝ) :
    let A : ℝ × ℝ → ℝ × ℝ := fun z => (M₁₁ * z.1 + M₁₂ * z.2 + tx, M₂₁ * z.1 + M₂₂ * z.2 + ty)
    orient (A p) (A q) (A r) = (M₁₁ * M₂₂ - M₁₂ * M₂₁) * orient p q r := by
  simp only [orient]
  ring

/-- `z` lies on the closed segment `[a, b]`. -/
def OnClosedSegment (z a b : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

/-- `z` lies on the open segment `(a, b)`. -/
def OnOpenSegment (z a b : ℝ × ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

lemma openSegmentsDisjoint_iff_no_common_point (a b c d : ℝ × ℝ) :
    OpenSegmentsDisjoint a b c d ↔ ¬ ∃ z, OnOpenSegment z a b ∧ OnOpenSegment z c d := by
  constructor
  · rintro h ⟨z, ⟨t₁, ht10, ht11, rfl⟩, ⟨t₂, ht20, ht21, heq⟩⟩
    exact h t₁ t₂ ht10 ht11 ht20 ht21 heq
  · intro h t₁ t₂ ht10 ht11 ht20 ht21 heq
    exact h ⟨_, ⟨t₁, ht10, ht11, rfl⟩, ⟨t₂, ht20, ht21, heq⟩⟩

/-- Two open segments that cross (endpoints strictly on opposite sides of each other's lines)
    cannot be disjoint. -/
lemma not_openSegmentsDisjoint_of_cross {a b c d : ℝ × ℝ}
    (hab : (orient a c d < 0 ∧ 0 < orient b c d) ∨ (0 < orient a c d ∧ orient b c d < 0))
    (hcd : (orient c a b < 0 ∧ 0 < orient d a b) ∨ (0 < orient c a b ∧ orient d a b < 0)) :
    ¬ OpenSegmentsDisjoint a b c d := by
  intro hdisj
  have hD1 : orient a c d - orient b c d ≠ 0 := by rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hD2 : orient c a b - orient d a b ≠ 0 := by rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  let t₁ := orient a c d / (orient a c d - orient b c d)
  let t₂ := orient c a b / (orient c a b - orient d a b)
  have ht1 : 0 < t₁ ∧ t₁ < 1 := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hneg : orient a c d - orient b c d < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h1 hneg, by rw [div_lt_one_of_neg hneg]; linarith⟩
    · have hpos : 0 < orient a c d - orient b c d := by linarith
      exact ⟨div_pos h1 hpos, by rw [div_lt_one hpos]; linarith⟩
  have ht2 : 0 < t₂ ∧ t₂ < 1 := by
    rcases hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hneg : orient c a b - orient d a b < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h1 hneg, by rw [div_lt_one_of_neg hneg]; linarith⟩
    · have hpos : 0 < orient c a b - orient d a b := by linarith
      exact ⟨div_pos h1 hpos, by rw [div_lt_one hpos]; linarith⟩
  apply hdisj t₁ t₂ ht1.1 ht1.2 ht2.1 ht2.2
  -- Show the intersection point satisfies both segment equations via `orient` Cramer's rule
  let p₁ := (a.1 + t₁ * (b.1 - a.1), a.2 + t₁ * (b.2 - a.2))
  let p₂ := (c.1 + t₂ * (d.1 - c.1), c.2 + t₂ * (d.2 - c.2))
  have hp1_cd : orient p₁ c d = 0 := by
    dsimp only [p₁]
    rw [orient_linear_comb]
    simp only [t₁]
    field_simp [hD1]
    ring
  have hp2_ab : orient p₂ a b = 0 := by
    dsimp only [p₂]
    rw [orient_linear_comb]
    simp only [t₂]
    field_simp [hD2]
    ring
  -- Both `p₁` and `p₂` lie on line `ab` AND line `cd` (which are non-parallel since `hD1 ≠ 0`)
  have h_det_nz : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0 := by
    have : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) = orient a c d - orient b c d := by
      simp only [orient]; ring
    rw [this]; exact hD1
  have hp1_ab : orient p₁ a b = 0 := by
    simp only [p₁, orient]; ring
  have hp2_cd : orient p₂ c d = 0 := by
    simp only [p₂, orient]; ring
  have h_eq1 : (p₁.1 - p₂.1) * (b.2 - a.2) - (p₁.2 - p₂.2) * (b.1 - a.1) = 0 := by
    simp only [orient] at hp1_ab hp2_ab; linarith
  have h_eq2 : (p₁.1 - p₂.1) * (d.2 - c.2) - (p₁.2 - p₂.2) * (d.1 - c.1) = 0 := by
    simp only [orient] at hp1_cd hp2_cd; linarith
  have hx : (p₁.1 - p₂.1) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    calc (p₁.1 - p₂.1) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1))
        = (b.1 - a.1) * ((p₁.1 - p₂.1) * (d.2 - c.2) - (p₁.2 - p₂.2) * (d.1 - c.1)) -
          (d.1 - c.1) * ((p₁.1 - p₂.1) * (b.2 - a.2) - (p₁.2 - p₂.2) * (b.1 - a.1)) := by ring
      _ = 0 := by rw [h_eq2, h_eq1]; ring
  have hy : (p₁.2 - p₂.2) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    calc (p₁.2 - p₂.2) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1))
        = (b.2 - a.2) * ((p₁.1 - p₂.1) * (d.2 - c.2) - (p₁.2 - p₂.2) * (d.1 - c.1)) -
          (d.2 - c.2) * ((p₁.1 - p₂.1) * (b.2 - a.2) - (p₁.2 - p₂.2) * (b.1 - a.1)) := by ring
      _ = 0 := by rw [h_eq2, h_eq1]; ring
  have hx0 : p₁.1 - p₂.1 = 0 := (mul_eq_zero.mp hx).resolve_right h_det_nz
  have hy0 : p₁.2 - p₂.2 = 0 := (mul_eq_zero.mp hy).resolve_right h_det_nz
  ext <;> linarith

/-- Existence of a direction `u` and threshold `ε₀ > 0` such that `w₀ + ε u` lies strictly
    in the kernel of a `d`-gon (`d ≥ 3`) triangulated from vertex `w 0` for all `0 < ε ≤ ε₀`. -/
lemma exists_kernel_dir_of_fan {d : ℕ} (hd : 3 ≤ d) (w : Fin d → ℝ × ℝ)
    (h_tri : ∀ i : ℕ, ∀ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
      0 < orient (w ⟨0, by omega⟩) (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩))
    (h_disj : OpenSegmentsDisjoint (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)
      (w ⟨0, by omega⟩) (w ⟨d - 1, by omega⟩)) :
    ∃ (u : ℝ × ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ u ≠ (0, 0) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin d,
        0 < orient ((w ⟨0, by omega⟩).1 + ε * u.1, (w ⟨0, by omega⟩).2 + ε * u.2)
          (w i) (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
  let w₀ := w ⟨0, by omega⟩
  let w₁ := w ⟨1, by omega⟩
  let w_last := w ⟨d - 1, by omega⟩
  have hw₁_ne : w₁ ≠ w₀ := by
    intro h
    have := h_tri 1 le_rfl (by omega)
    simp only [w₀, w₁] at h
    rw [h] at this
    simp [orient] at this
  have hw_last_ne : w_last ≠ w₀ := by
    intro h
    have := h_tri (d - 2) (by omega) (by omega)
    have h_idx : (⟨d - 2 + 1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [h_idx] at this
    simp only [w₀, w_last] at h
    rw [h] at this
    simp [orient] at this
  have h_dir : ∃ u : ℝ × ℝ, 0 < orient (w₀.1 + u.1, w₀.2 + u.2) w₀ w₁ ∧
      0 < orient (w₀.1 + u.1, w₀.2 + u.2) w_last w₀ := by
    by_cases h_ang : 0 < orient w_last w₀ w₁
    · refine ⟨((w₁.1 - w₀.1) + (w_last.1 - w₀.1), (w₁.2 - w₀.2) + (w_last.2 - w₀.2)), ?_, ?_⟩
      · simp only [orient]; nlinarith [show orient w_last w₀ w₁ =
          (w₀.1 - w_last.1) * (w₁.2 - w_last.2) - (w₀.2 - w_last.2) * (w₁.1 - w_last.1) from rfl]
      · simp only [orient]; nlinarith [show orient w_last w₀ w₁ =
          (w₀.1 - w_last.1) * (w₁.2 - w_last.2) - (w₀.2 - w_last.2) * (w₁.1 - w_last.1) from rfl]
    · by_cases h_neg : orient w_last w₀ w₁ < 0
      · refine ⟨(-((w₁.1 - w₀.1) + (w_last.1 - w₀.1)), -((w₁.2 - w₀.2) + (w_last.2 - w₀.2))), ?_, ?_⟩
        · simp only [orient]; nlinarith [show orient w_last w₀ w₁ =
            (w₀.1 - w_last.1) * (w₁.2 - w_last.2) - (w₀.2 - w_last.2) * (w₁.1 - w_last.1) from rfl]
        · simp only [orient]; nlinarith [show orient w_last w₀ w₁ =
            (w₀.1 - w_last.1) * (w₁.2 - w_last.2) - (w₀.2 - w_last.2) * (w₁.1 - w_last.1) from rfl]
      · have h_zero : orient w_last w₀ w₁ = 0 := by linarith
        let dx := w₁.1 - w₀.1
        let dy := w₁.2 - w₀.2
        have h_sq : 0 < dx * dx + dy * dy := by
          by_contra h_le
          have hdx : dx = 0 := by nlinarith
          have hdy : dy = 0 := by nlinarith
          apply hw₁_ne
          ext <;> linarith
        have h_col : (w_last.1 - w₀.1) * dy - (w_last.2 - w₀.2) * dx = 0 := by
          simp only [orient, dx, dy] at h_zero ⊢; linarith
        by_cases h_opp : (w_last.1 - w₀.1) * dx + (w_last.2 - w₀.2) * dy < 0
        · refine ⟨(-dy, dx), ?_, ?_⟩
          · simp only [orient, dx, dy]; nlinarith
          · simp only [orient, dx, dy]; nlinarith
        · exfalso
          have h_nonneg : 0 ≤ (w_last.1 - w₀.1) * dx + (w_last.2 - w₀.2) * dy := by linarith
          let dot := (w_last.1 - w₀.1) * dx + (w_last.2 - w₀.2) * dy
          have h_dot_pos : 0 < dot := by
            by_contra h_le
            have h_dot0 : dot = 0 := by linarith
            have h1 : (w_last.1 - w₀.1) * (dx * dx + dy * dy) = 0 := by
              calc (w_last.1 - w₀.1) * (dx * dx + dy * dy)
                  = dot * dx + ((w_last.1 - w₀.1) * dy - (w_last.2 - w₀.2) * dx) * dy := by ring
                _ = 0 := by rw [h_dot0, h_col]; ring
            have h2 : (w_last.2 - w₀.2) * (dx * dx + dy * dy) = 0 := by
              calc (w_last.2 - w₀.2) * (dx * dx + dy * dy)
                  = dot * dy - ((w_last.1 - w₀.1) * dy - (w_last.2 - w₀.2) * dx) * dx := by ring
                _ = 0 := by rw [h_dot0, h_col]; ring
            have hx0 : w_last.1 - w₀.1 = 0 := (mul_eq_zero.mp h1).resolve_right h_sq.ne'
            have hy0 : w_last.2 - w₀.2 = 0 := (mul_eq_zero.mp h2).resolve_right h_sq.ne'
            apply hw_last_ne
            ext <;> linarith
          let c := dot / (dx * dx + dy * dy)
          have hc_pos : 0 < c := div_pos h_dot_pos h_sq
          have h_rel1 : w_last.1 - w₀.1 = c * dx := by
            have h_eq : (w_last.1 - w₀.1) * (dx * dx + dy * dy) = dot * dx := by
              calc (w_last.1 - w₀.1) * (dx * dx + dy * dy)
                  = dot * dx + ((w_last.1 - w₀.1) * dy - (w_last.2 - w₀.2) * dx) * dy := by ring
                _ = dot * dx := by rw [h_col]; ring
            simp only [c]
            rw [div_mul_eq_mul_div, ← h_eq, mul_div_cancel_right₀ _ h_sq.ne']
          have h_rel2 : w_last.2 - w₀.2 = c * dy := by
            have h_eq : (w_last.2 - w₀.2) * (dx * dx + dy * dy) = dot * dy := by
              calc (w_last.2 - w₀.2) * (dx * dx + dy * dy)
                  = dot * dy - ((w_last.1 - w₀.1) * dy - (w_last.2 - w₀.2) * dx) * dx := by ring
                _ = dot * dy := by rw [h_col]; ring
            simp only [c]
            rw [div_mul_eq_mul_div, ← h_eq, mul_div_cancel_right₀ _ h_sq.ne']
          by_cases hc1 : c ≤ 1
          · apply h_disj (c / 2) (1 / 2) (by linarith) (by linarith) (by linarith) (by linarith)
            ext <;> simp only [w₀, w₁, w_last, dx, dy] at * <;> linarith
          · apply h_disj (1 / 2) (1 / (2 * c)) (by linarith) (by linarith)
              (div_pos one_pos (by linarith)) (by rw [div_lt_one (by linarith)]; linarith)
            ext
            · simp only [w₀, w₁, w_last] at *
              have : 1 / (2 * c) * (w_last.1 - w₀.1) = 1 / 2 * dx := by
                rw [h_rel1]; field_simp [hc_pos.ne']
              dsimp [dx] at this ⊢; linarith
            · simp only [w₀, w₁, w_last] at *
              have : 1 / (2 * c) * (w_last.2 - w₀.2) = 1 / 2 * dy := by
                rw [h_rel2]; field_simp [hc_pos.ne']
              dsimp [dy] at this ⊢; linarith
  obtain ⟨u, hu1, hu2⟩ := h_dir
  have hu_ne : u ≠ (0, 0) := by
    intro h
    rw [h] at hu1
    simp [orient] at hu1
  let S := (Finset.range d).filter (fun i => 1 ≤ i ∧ i + 1 < d)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_rfl, by omega⟩⟩
  let ratio (i : ℕ) : ℝ :=
    if h : 1 ≤ i ∧ i + 1 < d then
      orient w₀ (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) /
      (|orient (w₀.1 + u.1, w₀.2 + u.2) (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩) -
        orient w₀ (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩)| + 1)
    else 1
  obtain ⟨i_min, hi_mem, hi_min⟩ := Finset.exists_min_image S ratio hS_ne
  have h_min_pos : 0 < ratio i_min := by
    have hi_b := (Finset.mem_filter.mp hi_mem).2
    simp only [ratio, hi_b]
    exact div_pos (h_tri i_min hi_b.1 hi_b.2) (by positivity)
  let ε₀ := min 1 (ratio i_min / 2)
  have hε₀ : 0 < ε₀ := lt_min one_pos (half_pos h_min_pos)
  refine ⟨u, ε₀, hε₀, hu_ne, fun ε hε hε_le i => ?_⟩
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
    rw [hi_eq]
    have h_next : (⟨(↑(⟨0, by omega⟩ : Fin d) + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
      Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
    rw [h_next]
    have h_scale : orient (w₀.1 + ε * u.1, w₀.2 + ε * u.2) w₀ w₁ =
        ε * orient (w₀.1 + u.1, w₀.2 + u.2) w₀ w₁ := by
      simp only [orient]; ring
    rw [show w ⟨0, by omega⟩ = w₀ from rfl, show w ⟨1, by omega⟩ = w₁ from rfl, h_scale]
    exact mul_pos hε hu1
  · by_cases hi_last : i.1 = d - 1
    · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hi_last
      rw [hi_eq]
      have h_next : (⟨(↑(⟨d - 1, by omega⟩ : Fin d) + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [show d - 1 + 1 = d by omega])
      rw [h_next]
      have h_scale : orient (w₀.1 + ε * u.1, w₀.2 + ε * u.2) w_last w₀ =
          ε * orient (w₀.1 + u.1, w₀.2 + u.2) w_last w₀ := by
        simp only [orient]; ring
      rw [show w ⟨d - 1, by omega⟩ = w_last from rfl, show w ⟨0, by omega⟩ = w₀ from rfl, h_scale]
      exact mul_pos hε hu2
    · have hi1 : 1 ≤ i.1 := by omega
      have hi2 : i.1 + 1 < d := by omega
      have h_next : (⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨i.1 + 1, hi2⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hi2)
      rw [h_next]
      have hiS : i.1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi1, hi2⟩
      have h_le : ratio i_min ≤ ratio i.1 := hi_min i.1 hiS
      have h_eps_le : ε < ratio i.1 := by
        have : ε₀ ≤ ratio i_min / 2 := min_le_right _ _
        linarith
      simp only [ratio, hi1, hi2, and_self, ↓reduceDIte] at h_eps_le
      have h_lin : orient (w₀.1 + ε * u.1, w₀.2 + ε * u.2) (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) =
          orient w₀ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) +
          ε * (orient (w₀.1 + u.1, w₀.2 + u.2) (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) -
            orient w₀ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩)) := by
        simp only [orient]; ring
      rw [show w i = w ⟨i.1, by omega⟩ from rfl, h_lin]
      have h_abs := neg_le_abs (orient (w₀.1 + u.1, w₀.2 + u.2) (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) -
        orient w₀ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩))
      have h_denom_pos : 0 < |orient (w₀.1 + u.1, w₀.2 + u.2) (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) -
          orient w₀ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩)| + 1 := by positivity
      have h_mul : ε * (|orient (w₀.1 + u.1, w₀.2 + u.2) (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) -
          orient w₀ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩)| + 1) <
          orient w₀ (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, hi2⟩) :=
        (lt_div_iff₀ h_denom_pos).mp h_eps_le
      nlinarith

/-- Existence of a point `p` strictly in the kernel of a `d`-gon (`d ≥ 3`)
    triangulated from vertex `w 0`. -/
lemma exists_kernel_point_of_fan {d : ℕ} (hd : 3 ≤ d) (w : Fin d → ℝ × ℝ)
    (h_tri : ∀ i : ℕ, ∀ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
      0 < orient (w ⟨0, by omega⟩) (w ⟨i, by omega⟩) (w ⟨i + 1, by omega⟩))
    (h_disj : OpenSegmentsDisjoint (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)
      (w ⟨0, by omega⟩) (w ⟨d - 1, by omega⟩)) :
    ∃ p : ℝ × ℝ, ∀ i : Fin d,
      0 < orient p (w i) (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
  obtain ⟨u, ε₀, hε₀, _, h_all⟩ := exists_kernel_dir_of_fan hd w h_tri h_disj
  exact ⟨_, h_all ε₀ hε₀ le_rfl⟩

/-- Unique positive-determinant affine map sending `(p₁, p₂, p₃)` to `(q₁, q₂, q₃)`. -/
lemma exists_affine_map_triangle {p₁ p₂ p₃ q₁ q₂ q₃ : ℝ × ℝ}
    (hp : 0 < orient p₁ p₂ p₃) (hq : 0 < orient q₁ q₂ q₃) :
    ∃ M₁₁ M₁₂ M₂₁ M₂₂ tx ty : ℝ,
      0 < M₁₁ * M₂₂ - M₁₂ * M₂₁ ∧
      (let A : ℝ × ℝ → ℝ × ℝ := fun z => (M₁₁ * z.1 + M₁₂ * z.2 + tx, M₂₁ * z.1 + M₂₂ * z.2 + ty)
       A p₁ = q₁ ∧ A p₂ = q₂ ∧ A p₃ = q₃) := by
  let D := orient p₁ p₂ p₃
  let u₁ := p₂.1 - p₁.1
  let u₂ := p₂.2 - p₁.2
  let v₁ := p₃.1 - p₁.1
  let v₂ := p₃.2 - p₁.2
  let a₁ := q₂.1 - q₁.1
  let a₂ := q₂.2 - q₁.2
  let b₁ := q₃.1 - q₁.1
  let b₂ := q₃.2 - q₁.2
  have hD : D = u₁ * v₂ - u₂ * v₁ := rfl
  have hD_pos : 0 < D := hp
  let M₁₁ := (a₁ * v₂ - b₁ * u₂) / D
  let M₁₂ := (b₁ * u₁ - a₁ * v₁) / D
  let M₂₁ := (a₂ * v₂ - b₂ * u₂) / D
  let M₂₂ := (b₂ * u₁ - a₂ * v₁) / D
  let tx := q₁.1 - (M₁₁ * p₁.1 + M₁₂ * p₁.2)
  let ty := q₁.2 - (M₂₁ * p₁.1 + M₂₂ * p₁.2)
  refine ⟨M₁₁, M₁₂, M₂₁, M₂₂, tx, ty, ?_, ?_, ?_, ?_⟩
  · have h_det : M₁₁ * M₂₂ - M₁₂ * M₂₁ = (a₁ * b₂ - a₂ * b₁) / D := by
      simp only [M₁₁, M₁₂, M₂₁, M₂₂]
      field_simp [hD_pos.ne']
      rw [hD]; ring
    rw [h_det]
    exact div_pos hq hD_pos
  · ext <;> simp only [tx, ty] <;> ring
  · ext <;> simp only [M₁₁, M₁₂, M₂₁, M₂₂, tx, ty] <;> field_simp [hD_pos.ne'] <;> rw [hD] <;> ring
  · ext <;> simp only [M₁₁, M₁₂, M₂₁, M₂₂, tx, ty] <;> field_simp [hD_pos.ne'] <;> rw [hD] <;> ring

/-- If `u` and `v` are outside closed triangle `(x, y, z)`, and `(u, v)` is open-disjoint
    from its 3 edges and no vertex `x, y, z` lies on `(u, v)`, then `(u, v)` cannot
    intersect `InClosedTriangle x y z`. -/
lemma openSegment_not_enter_triangle {u v x y z : ℝ × ℝ}
    (h_orient : 0 < orient x y z)
    (hu : ¬ InClosedTriangle u x y z)
    (h_disj_xy : OpenSegmentsDisjoint u v x y)
    (h_disj_yz : OpenSegmentsDisjoint u v y z)
    (h_disj_zx : OpenSegmentsDisjoint u v z x)
    (hx_not : ¬ OnOpenSegment x u v)
    (hy_not : ¬ OnOpenSegment y u v)
    (hz_not : ¬ OnOpenSegment z u v) :
    ∀ t : ℝ, 0 < t → t < 1 →
      ¬ InClosedTriangle (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)) x y z := by
  intro t ht0 ht1 hw
  let L₁ := orient u x y
  let L₂ := orient u y z
  let L₃ := orient u z x
  let M₁ := orient (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)) x y
  let M₂ := orient (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)) y z
  let M₃ := orient (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)) z x
  have hM₁ : 0 ≤ M₁ := hw.1
  have hM₂ : 0 ≤ M₂ := hw.2.1
  have hM₃ : 0 ≤ M₃ := hw.2.2
  let r₁ := if L₁ < 0 then L₁ / (L₁ - M₁) else 0
  let r₂ := if L₂ < 0 then L₂ / (L₂ - M₂) else 0
  let r₃ := if L₃ < 0 then L₃ / (L₃ - M₃) else 0
  let r := max r₁ (max r₂ r₃)
  have hr_pos : 0 < r := by
    simp only [InClosedTriangle] at hu
    push Not at hu
    have h_or : L₁ < 0 ∨ L₂ < 0 ∨ L₃ < 0 := by
      by_cases h1 : L₁ < 0
      · exact Or.inl h1
      · by_cases h2 : L₂ < 0
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (hu (by linarith) (by linarith)))
    rcases h_or with h1 | h2 | h3
    · have hr1 : 0 < r₁ := by simp only [r₁, h1, ↓reduceIte]; exact div_pos_of_neg_of_neg h1 (by linarith)
      exact lt_of_lt_of_le hr1 (le_max_left _ _)
    · have hr2 : 0 < r₂ := by simp only [r₂, h2, ↓reduceIte]; exact div_pos_of_neg_of_neg h2 (by linarith)
      exact lt_of_lt_of_le hr2 (le_trans (le_max_left _ _) (le_max_right _ _))
    · have hr3 : 0 < r₃ := by simp only [r₃, h3, ↓reduceIte]; exact div_pos_of_neg_of_neg h3 (by linarith)
      exact lt_of_lt_of_le hr3 (le_trans (le_max_right _ _) (le_max_right _ _))
  have hr_le : r ≤ 1 := by
    have h1 : r₁ ≤ 1 := by
      by_cases h : L₁ < 0
      · simp only [r₁, h, ↓reduceIte]; rw [div_le_one_of_neg (by linarith)]; linarith
      · simp [r₁, h]
    have h2 : r₂ ≤ 1 := by
      by_cases h : L₂ < 0
      · simp only [r₂, h, ↓reduceIte]; rw [div_le_one_of_neg (by linarith)]; linarith
      · simp [r₂, h]
    have h3 : r₃ ≤ 1 := by
      by_cases h : L₃ < 0
      · simp only [r₃, h, ↓reduceIte]; rw [div_le_one_of_neg (by linarith)]; linarith
      · simp [r₃, h]
    exact max_le h1 (max_le h2 h3)
  let s := r * t
  have hs0 : 0 < s := mul_pos hr_pos ht0
  have hs1 : s < 1 := by nlinarith
  let p := (u.1 + s * (v.1 - u.1), u.2 + s * (v.2 - u.2))
  have h_lin : ∀ a b, orient p a b = (1 - r) * orient u a b +
      r * orient (u.1 + t * (v.1 - u.1), u.2 + t * (v.2 - u.2)) a b := by
    intro a b; simp only [p, s, orient]; ring
  have hp1 : 0 ≤ orient p x y := by
    rw [h_lin]
    by_cases h : L₁ < 0
    · have hr_ge : r₁ ≤ r := le_max_left _ _
      simp only [r₁, h, ↓reduceIte] at hr_ge
      have h_eq : (1 - r) * L₁ + r * M₁ = r * (M₁ - L₁) + L₁ := by ring
      have h_pos : 0 < M₁ - L₁ := by linarith
      have h_mul : -L₁ ≤ r * (M₁ - L₁) := by
        have hne : L₁ - M₁ ≠ 0 := by linarith
        calc -L₁ = (L₁ / (L₁ - M₁)) * (M₁ - L₁) := by field_simp [hne]; ring
          _ ≤ r * (M₁ - L₁) := mul_le_mul_of_nonneg_right hr_ge (by linarith)
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM₁)
  have hp2 : 0 ≤ orient p y z := by
    rw [h_lin]
    by_cases h : L₂ < 0
    · have hr_ge : r₂ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
      simp only [r₂, h, ↓reduceIte] at hr_ge
      have h_eq : (1 - r) * L₂ + r * M₂ = r * (M₂ - L₂) + L₂ := by ring
      have h_mul : -L₂ ≤ r * (M₂ - L₂) := by
        have hne : L₂ - M₂ ≠ 0 := by linarith
        calc -L₂ = (L₂ / (L₂ - M₂)) * (M₂ - L₂) := by field_simp [hne]; ring
          _ ≤ r * (M₂ - L₂) := mul_le_mul_of_nonneg_right hr_ge (by linarith)
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM₂)
  have hp3 : 0 ≤ orient p z x := by
    rw [h_lin]
    by_cases h : L₃ < 0
    · have hr_ge : r₃ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
      simp only [r₃, h, ↓reduceIte] at hr_ge
      have h_eq : (1 - r) * L₃ + r * M₃ = r * (M₃ - L₃) + L₃ := by ring
      have h_mul : -L₃ ≤ r * (M₃ - L₃) := by
        have hne : L₃ - M₃ ≠ 0 := by linarith
        calc -L₃ = (L₃ / (L₃ - M₃)) * (M₃ - L₃) := by field_simp [hne]; ring
          _ ≤ r * (M₃ - L₃) := mul_le_mul_of_nonneg_right hr_ge (by linarith)
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) hM₃)
  have h_sum : orient p x y + orient p y z + orient p z x = orient x y z := by
    simp only [orient]; ring
  -- Helper: if `orient p a b = 0`, `orient p b c ≥ 0`, `orient p c a ≥ 0`, `orient a b c > 0`,
  -- then `p` lies on the closed segment `[a, b]`.
  have h_on_edge : ∀ a b c : ℝ × ℝ, orient p a b = 0 → 0 ≤ orient p b c → 0 ≤ orient p c a →
      0 < orient a b c → p = a ∨ p = b ∨ OnOpenSegment p a b := by
    intro a b c h0 hbc hca habc
    have h_sum_abc : orient p a b + orient p b c + orient p c a = orient a b c := by
      simp only [orient]; ring
    have h_pos_sum : 0 < orient p b c + orient p c a := by linarith
    -- Express `p - a` as `(orient p c a / orient a b c) * (b - a)`
    let t' := orient p c a / orient a b c
    have ht'0 : 0 ≤ t' := div_nonneg hca (le_of_lt habc)
    have ht'1 : t' ≤ 1 := by rw [div_le_one habc]; linarith
    have hp_eq : p = (a.1 + t' * (b.1 - a.1), a.2 + t' * (b.2 - a.2)) := by
      have h1 : (p.1 - a.1) * (b.2 - a.2) - (p.2 - a.2) * (b.1 - a.1) = 0 := by
        simp only [orient] at h0; linarith
      have h2 : (c.1 - p.1) * (a.2 - p.2) - (c.2 - p.2) * (a.1 - p.1) = orient p c a := by
        simp only [orient]
      have h_det : (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) = orient a b c := by
        simp only [orient]
      ext
      · have hx : (p.1 - a.1) * orient a b c = orient p c a * (b.1 - a.1) := by
          have h_id : (p.1 - a.1) * orient a b c - orient p c a * (b.1 - a.1) =
              (c.1 - a.1) * orient p a b := by simp only [orient]; ring
          rw [h0, mul_zero] at h_id
          linarith
        simp only [t']
        field_simp [habc.ne']
        linarith
      · have hy : (p.2 - a.2) * orient a b c = orient p c a * (b.2 - a.2) := by
          have h_id : (p.2 - a.2) * orient a b c - orient p c a * (b.2 - a.2) =
              (c.2 - a.2) * orient p a b := by simp only [orient]; ring
          rw [h0, mul_zero] at h_id
          linarith
        simp only [t']
        field_simp [habc.ne']
        linarith
    by_cases ht0' : t' = 0
    · left; rw [hp_eq, ht0']; simp
    · by_cases ht1' : t' = 1
      · right; left; rw [hp_eq, ht1']; simp
      · right; right; exact ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0'), lt_of_le_of_ne ht'1 ht1', hp_eq⟩
  have hp_on_uv : OnOpenSegment p u v := ⟨s, hs0, hs1, rfl⟩
  have h_alg : ∀ a b : ℝ, a - b ≠ 0 → (1 - a / (a - b)) * a + (a / (a - b)) * b = 0 :=
    fun a b h => by field_simp [h]; ring
  rcases le_max_iff.mp (le_refl r) with h_r1 | h_r23
  · have h_neg : L₁ < 0 := by
      by_contra h_nn
      simp only [r₁, h_nn, ↓reduceIte] at h_r1
      linarith
    have hp1_zero : orient p x y = 0 := by
      rw [h_lin]
      have hr1_eq : r₁ = L₁ / (L₁ - M₁) := by simp only [r₁, h_neg, ↓reduceIte]
      have h_ge : r₁ ≤ r := le_max_left _ _
      have h_eq_r : r = r₁ := le_antisymm h_r1 h_ge
      have hne : L₁ - M₁ ≠ 0 := by linarith
      rw [h_eq_r, hr1_eq]
      exact h_alg L₁ M₁ hne
    rcases h_on_edge x y z hp1_zero hp2 hp3 h_orient with hpx | hpy | hp_seg
    · exact hx_not (hpx ▸ hp_on_uv)
    · exact hy_not (hpy ▸ hp_on_uv)
    · exact (openSegmentsDisjoint_iff_no_common_point u v x y).mp h_disj_xy ⟨p, hp_on_uv, hp_seg⟩
  · rcases le_max_iff.mp h_r23 with h_r2 | h_r3
    · have h_neg : L₂ < 0 := by
        by_contra h_nn
        simp only [r₂, h_nn, ↓reduceIte] at h_r2
        linarith
      have hp2_zero : orient p y z = 0 := by
        rw [h_lin]
        have hr2_eq : r₂ = L₂ / (L₂ - M₂) := by simp only [r₂, h_neg, ↓reduceIte]
        have h_ge : r₂ ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
        have h_eq_r : r = r₂ := le_antisymm h_r2 h_ge
        have hne : L₂ - M₂ ≠ 0 := by linarith
        rw [h_eq_r, hr2_eq]
        exact h_alg L₂ M₂ hne
      rcases h_on_edge y z x hp2_zero hp3 hp1 (by rw [← orient_cyclic]; exact h_orient) with hpy | hpz | hp_seg
      · exact hy_not (hpy ▸ hp_on_uv)
      · exact hz_not (hpz ▸ hp_on_uv)
      · exact (openSegmentsDisjoint_iff_no_common_point u v y z).mp h_disj_yz ⟨p, hp_on_uv, hp_seg⟩
    · have h_neg : L₃ < 0 := by
        by_contra h_nn
        simp only [r₃, h_nn, ↓reduceIte] at h_r3
        linarith
      have hp3_zero : orient p z x = 0 := by
        rw [h_lin]
        have hr3_eq : r₃ = L₃ / (L₃ - M₃) := by simp only [r₃, h_neg, ↓reduceIte]
        have h_ge : r₃ ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
        have h_eq_r : r = r₃ := le_antisymm h_r3 h_ge
        have hne : L₃ - M₃ ≠ 0 := by linarith
        rw [h_eq_r, hr3_eq]
        exact h_alg L₃ M₃ hne
      rcases h_on_edge z x y hp3_zero hp1 hp2 (by rw [orient_cyclic]; exact h_orient) with hpz | hpx | hp_seg
      · exact hz_not (hpz ▸ hp_on_uv)
      · exact hx_not (hpx ▸ hp_on_uv)
      · exact (openSegmentsDisjoint_iff_no_common_point u v z x).mp h_disj_zx ⟨p, hp_on_uv, hp_seg⟩

/-- Convexity of `InClosedTriangle`: if `a, b, c ∈ InClosedTriangle p q r` with `0 < orient a b c`,
    then `InClosedTriangle z a b c → InClosedTriangle z p q r`. -/
lemma inClosedTriangle_mono {z a b c p q r : ℝ × ℝ}
    (habc : 0 < orient a b c)
    (ha : InClosedTriangle a p q r) (hb : InClosedTriangle b p q r) (hc : InClosedTriangle c p q r)
    (hz : InClosedTriangle z a b c) : InClosedTriangle z p q r := by
  let l₁ := orient z b c / orient a b c
  let l₂ := orient z c a / orient a b c
  let l₃ := orient z a b / orient a b c
  have hl1 : 0 ≤ l₁ := div_nonneg hz.2.1 (le_of_lt habc)
  have hl2 : 0 ≤ l₂ := div_nonneg hz.2.2 (le_of_lt habc)
  have hl3 : 0 ≤ l₃ := div_nonneg hz.1 (le_of_lt habc)
  have h_sum : l₁ + l₂ + l₃ = 1 := by
    have h_or : orient z b c + orient z c a + orient z a b = orient a b c := by
      simp only [orient]; ring
    dsimp [l₁, l₂, l₃]
    field_simp [habc.ne']
    exact h_or
  have hz_eq : z = (l₁ * a.1 + l₂ * b.1 + l₃ * c.1, l₁ * a.2 + l₂ * b.2 + l₃ * c.2) := by
    have hx : (z.1 - (l₁ * a.1 + l₂ * b.1 + l₃ * c.1)) * orient a b c = 0 := by
      dsimp [l₁, l₂, l₃]; field_simp [habc.ne']; simp only [orient]; ring
    have hy : (z.2 - (l₁ * a.2 + l₂ * b.2 + l₃ * c.2)) * orient a b c = 0 := by
      dsimp [l₁, l₂, l₃]; field_simp [habc.ne']; simp only [orient]; ring
    ext <;> linarith [(mul_eq_zero.mp hx).resolve_right habc.ne',
      (mul_eq_zero.mp hy).resolve_right habc.ne']
  have h_lin : ∀ u v : ℝ × ℝ,
      orient z u v = l₁ * orient a u v + l₂ * orient b u v + l₃ * orient c u v := by
    intro u v
    rw [hz_eq]
    have h_aff : orient (l₁ * a.1 + l₂ * b.1 + l₃ * c.1, l₁ * a.2 + l₂ * b.2 + l₃ * c.2) u v -
        (l₁ * orient a u v + l₂ * orient b u v + l₃ * orient c u v) =
        (1 - (l₁ + l₂ + l₃)) * (u.1 * v.2 - u.2 * v.1) := by
      simp only [orient]; ring
    rw [h_sum, sub_self, zero_mul] at h_aff
    linarith
  refine ⟨?_, ?_, ?_⟩ <;> rw [h_lin]
  · exact add_nonneg (add_nonneg (mul_nonneg hl1 ha.1) (mul_nonneg hl2 hb.1)) (mul_nonneg hl3 hc.1)
  · exact add_nonneg (add_nonneg (mul_nonneg hl1 ha.2.1) (mul_nonneg hl2 hb.2.1)) (mul_nonneg hl3 hc.2.1)
  · exact add_nonneg (add_nonneg (mul_nonneg hl1 ha.2.2) (mul_nonneg hl2 hb.2.2)) (mul_nonneg hl3 hc.2.2)

/-- Open-triangle monotonicity: if `a, b, c ∈ InClosedTriangle p q r` with `0 < orient a b c`,
    then `InOpenTriangle z a b c → InOpenTriangle z p q r`. -/
lemma inOpenTriangle_mono {z a b c p q r : ℝ × ℝ}
    (habc : 0 < orient a b c) (hpqr : 0 < orient p q r)
    (ha : InClosedTriangle a p q r) (hb : InClosedTriangle b p q r) (hc : InClosedTriangle c p q r)
    (hz : InOpenTriangle z a b c) : InOpenTriangle z p q r := by
  let l₁ := orient z b c / orient a b c
  let l₂ := orient z c a / orient a b c
  let l₃ := orient z a b / orient a b c
  have hl1 : 0 < l₁ := div_pos hz.2.1 habc
  have hl2 : 0 < l₂ := div_pos hz.2.2 habc
  have hl3 : 0 < l₃ := div_pos hz.1 habc
  have h_sum : l₁ + l₂ + l₃ = 1 := by
    have h_or : orient z b c + orient z c a + orient z a b = orient a b c := by
      simp only [orient]; ring
    dsimp [l₁, l₂, l₃]
    field_simp [habc.ne']
    exact h_or
  have hz_eq : z = (l₁ * a.1 + l₂ * b.1 + l₃ * c.1, l₁ * a.2 + l₂ * b.2 + l₃ * c.2) := by
    have hx : (z.1 - (l₁ * a.1 + l₂ * b.1 + l₃ * c.1)) * orient a b c = 0 := by
      dsimp [l₁, l₂, l₃]; field_simp [habc.ne']; simp only [orient]; ring
    have hy : (z.2 - (l₁ * a.2 + l₂ * b.2 + l₃ * c.2)) * orient a b c = 0 := by
      dsimp [l₁, l₂, l₃]; field_simp [habc.ne']; simp only [orient]; ring
    ext <;> linarith [(mul_eq_zero.mp hx).resolve_right habc.ne',
      (mul_eq_zero.mp hy).resolve_right habc.ne']
  have h_lin : ∀ u v : ℝ × ℝ,
      orient z u v = l₁ * orient a u v + l₂ * orient b u v + l₃ * orient c u v := by
    intro u v
    rw [hz_eq]
    have h_aff : orient (l₁ * a.1 + l₂ * b.1 + l₃ * c.1, l₁ * a.2 + l₂ * b.2 + l₃ * c.2) u v -
        (l₁ * orient a u v + l₂ * orient b u v + l₃ * orient c u v) =
        (1 - (l₁ + l₂ + l₃)) * (u.1 * v.2 - u.2 * v.1) := by
      simp only [orient]; ring
    rw [h_sum, sub_self, zero_mul] at h_aff
    linarith
  have h_pos_side : ∀ u v : ℝ × ℝ, u ≠ v → 0 ≤ orient a u v → 0 ≤ orient b u v → 0 ≤ orient c u v →
      0 < orient z u v := by
    intro u v huv h1 h2 h3
    by_contra h_le
    push Not at h_le
    rw [h_lin] at h_le
    have h01 : orient a u v = 0 := by nlinarith [hl1, hl2, hl3, h1, h2, h3]
    have h02 : orient b u v = 0 := by nlinarith [hl1, hl2, hl3, h1, h2, h3]
    have h03 : orient c u v = 0 := by nlinarith [hl1, hl2, hl3, h1, h2, h3]
    have h12 : (u.1 - v.1) * (b.2 - a.2) - (u.2 - v.2) * (b.1 - a.1) = 0 := by
      have : orient a u v - orient b u v =
          (u.1 - v.1) * (b.2 - a.2) - (u.2 - v.2) * (b.1 - a.1) := by
        simp only [orient]; ring
      linarith
    have h13 : (u.1 - v.1) * (c.2 - a.2) - (u.2 - v.2) * (c.1 - a.1) = 0 := by
      have : orient a u v - orient c u v =
          (u.1 - v.1) * (c.2 - a.2) - (u.2 - v.2) * (c.1 - a.1) := by
        simp only [orient]; ring
      linarith
    have h_id1 : orient a b c * (u.1 - v.1) = 0 := by
      have : orient a b c * (u.1 - v.1) =
          (b.1 - a.1) * ((u.1 - v.1) * (c.2 - a.2) - (u.2 - v.2) * (c.1 - a.1)) -
          (c.1 - a.1) * ((u.1 - v.1) * (b.2 - a.2) - (u.2 - v.2) * (b.1 - a.1)) := by
        simp only [orient]; ring
      rw [this, h12, h13]; ring
    have h_id2 : orient a b c * (u.2 - v.2) = 0 := by
      have : orient a b c * (u.2 - v.2) =
          (b.2 - a.2) * ((u.1 - v.1) * (c.2 - a.2) - (u.2 - v.2) * (c.1 - a.1)) -
          (c.2 - a.2) * ((u.1 - v.1) * (b.2 - a.2) - (u.2 - v.2) * (b.1 - a.1)) := by
        simp only [orient]; ring
      rw [this, h12, h13]; ring
    have h_dx : u.1 - v.1 = 0 := (mul_eq_zero.mp h_id1).resolve_left habc.ne'
    have h_dy : u.2 - v.2 = 0 := (mul_eq_zero.mp h_id2).resolve_left habc.ne'
    exact huv (Prod.ext (sub_eq_zero.mp h_dx) (sub_eq_zero.mp h_dy))
  have hpq : p ≠ q := fun h => by
    rw [h] at hpqr
    have h0 : orient q q r = 0 := by simp [orient]
    linarith
  have hqr : q ≠ r := fun h => by
    rw [h] at hpqr
    have h0 : orient p r r = 0 := by simp [orient]; ring
    linarith
  have hrp : r ≠ p := fun h => by
    rw [h] at hpqr
    have h0 : orient p q p = 0 := by simp [orient]
    linarith
  exact ⟨h_pos_side p q hpq ha.1 hb.1 hc.1,
         h_pos_side q r hqr ha.2.1 hb.2.1 hc.2.1,
         h_pos_side r p hrp ha.2.2 hb.2.2 hc.2.2⟩

/-- If `w` is in the open triangle `(p, q, r)` and `v` is not in the closed triangle `(p, q, r)`,
    then the open segment `(w, v)` contains a point on the boundary of `(p, q, r)`. -/
lemma boundary_point_on_segment_of_inside_outside {w v p q r : ℝ × ℝ}
    (hpqr : 0 < orient p q r)
    (hw : InOpenTriangle w p q r) (hv : ¬ InClosedTriangle v p q r) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      let m := (w.1 + t * (v.1 - w.1), w.2 + t * (v.2 - w.2))
      m = p ∨ m = q ∨ m = r ∨ OnOpenSegment m p q ∨ OnOpenSegment m q r ∨ OnOpenSegment m r p := by
  let L₁ := orient w p q
  let L₂ := orient w q r
  let L₃ := orient w r p
  let M₁ := orient v p q
  let M₂ := orient v q r
  let M₃ := orient v r p
  have hL₁ : 0 < L₁ := hw.1
  have hL₂ : 0 < L₂ := hw.2.1
  have hL₃ : 0 < L₃ := hw.2.2
  have hv_neg : M₁ < 0 ∨ M₂ < 0 ∨ M₃ < 0 := by
    simp only [InClosedTriangle] at hv
    push Not at hv
    by_cases h1 : M₁ < 0
    · exact Or.inl h1
    · by_cases h2 : M₂ < 0
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (hv (by linarith) (by linarith)))
  let r₁ := if M₁ < 0 then L₁ / (L₁ - M₁) else 1
  let r₂ := if M₂ < 0 then L₂ / (L₂ - M₂) else 1
  let r₃ := if M₃ < 0 then L₃ / (L₃ - M₃) else 1
  let t := min r₁ (min r₂ r₃)
  have ht_pos : 0 < t := by
    have h1 : 0 < r₁ := by
      by_cases h : M₁ < 0
      · simp only [r₁, h, ↓reduceIte]; exact div_pos hL₁ (by linarith)
      · simp [r₁, h]
    have h2 : 0 < r₂ := by
      by_cases h : M₂ < 0
      · simp only [r₂, h, ↓reduceIte]; exact div_pos hL₂ (by linarith)
      · simp [r₂, h]
    have h3 : 0 < r₃ := by
      by_cases h : M₃ < 0
      · simp only [r₃, h, ↓reduceIte]; exact div_pos hL₃ (by linarith)
      · simp [r₃, h]
    exact lt_min h1 (lt_min h2 h3)
  have ht_lt : t < 1 := by
    rcases hv_neg with h | h | h
    · have hr : r₁ < 1 := by
        simp only [r₁, h, ↓reduceIte]
        rw [div_lt_one (by linarith)]; linarith
      exact lt_of_le_of_lt (min_le_left _ _) hr
    · have hr : r₂ < 1 := by
        simp only [r₂, h, ↓reduceIte]
        rw [div_lt_one (by linarith)]; linarith
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) hr
    · have hr : r₃ < 1 := by
        simp only [r₃, h, ↓reduceIte]
        rw [div_lt_one (by linarith)]; linarith
      exact lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) hr
  let m := (w.1 + t * (v.1 - w.1), w.2 + t * (v.2 - w.2))
  have h_lin : ∀ a b, orient m a b = (1 - t) * orient w a b + t * orient v a b := by
    intro a b; simp only [m, orient]; ring
  have hm1 : 0 ≤ orient m p q := by
    rw [h_lin]
    by_cases h : M₁ < 0
    · have hle : t ≤ r₁ := min_le_left _ _
      simp only [r₁, h, ↓reduceIte] at hle
      have hne : L₁ - M₁ ≠ 0 := by linarith
      have : t * (L₁ - M₁) ≤ L₁ := by
        calc t * (L₁ - M₁) ≤ (L₁ / (L₁ - M₁)) * (L₁ - M₁) :=
            mul_le_mul_of_nonneg_right hle (by linarith)
          _ = L₁ := by field_simp [hne]
      change 0 ≤ (1 - t) * L₁ + t * M₁
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hm2 : 0 ≤ orient m q r := by
    rw [h_lin]
    by_cases h : M₂ < 0
    · have hle : t ≤ r₂ := le_trans (min_le_right _ _) (min_le_left _ _)
      simp only [r₂, h, ↓reduceIte] at hle
      have hne : L₂ - M₂ ≠ 0 := by linarith
      have : t * (L₂ - M₂) ≤ L₂ := by
        calc t * (L₂ - M₂) ≤ (L₂ / (L₂ - M₂)) * (L₂ - M₂) :=
            mul_le_mul_of_nonneg_right hle (by linarith)
          _ = L₂ := by field_simp [hne]
      change 0 ≤ (1 - t) * L₂ + t * M₂
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hm3 : 0 ≤ orient m r p := by
    rw [h_lin]
    by_cases h : M₃ < 0
    · have hle : t ≤ r₃ := le_trans (min_le_right _ _) (min_le_right _ _)
      simp only [r₃, h, ↓reduceIte] at hle
      have hne : L₃ - M₃ ≠ 0 := by linarith
      have : t * (L₃ - M₃) ≤ L₃ := by
        calc t * (L₃ - M₃) ≤ (L₃ / (L₃ - M₃)) * (L₃ - M₃) :=
            mul_le_mul_of_nonneg_right hle (by linarith)
          _ = L₃ := by field_simp [hne]
      change 0 ≤ (1 - t) * L₃ + t * M₃
      linarith
    · exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have h_on_edge : ∀ a b c : ℝ × ℝ,
      orient m a b = 0 → 0 ≤ orient m b c → 0 ≤ orient m c a → 0 < orient a b c →
      m = a ∨ m = b ∨ OnOpenSegment m a b := by
    intro a b c h0 hbc hca habc
    have h_sum : orient m b c + orient m c a = orient a b c := by
      have : orient m a b + orient m b c + orient m c a = orient a b c := by
        simp only [orient]; ring
      linarith
    let t' := orient m c a / orient a b c
    have ht'0 : 0 ≤ t' := div_nonneg hca (le_of_lt habc)
    have ht'1 : t' ≤ 1 := by rw [div_le_one habc]; linarith
    have hm_eq : m = (a.1 + t' * (b.1 - a.1), a.2 + t' * (b.2 - a.2)) := by
      ext
      · have hx : (m.1 - a.1) * orient a b c = orient m c a * (b.1 - a.1) := by
          have h_id : (m.1 - a.1) * orient a b c - orient m c a * (b.1 - a.1) =
              (c.1 - a.1) * orient m a b := by simp only [orient]; ring
          rw [h0, mul_zero] at h_id; linarith
        simp only [t']; field_simp [habc.ne']; linarith
      · have hy : (m.2 - a.2) * orient a b c = orient m c a * (b.2 - a.2) := by
          have h_id : (m.2 - a.2) * orient a b c - orient m c a * (b.2 - a.2) =
              (c.2 - a.2) * orient m a b := by simp only [orient]; ring
          rw [h0, mul_zero] at h_id; linarith
        simp only [t']; field_simp [habc.ne']; linarith
    by_cases ht0' : t' = 0
    · left; rw [hm_eq, ht0']; simp
    · by_cases ht1' : t' = 1
      · right; left; rw [hm_eq, ht1']; simp
      · right; right; exact ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0'), lt_of_le_of_ne ht'1 ht1', hm_eq⟩
  have h_alg : ∀ a b : ℝ, a - b ≠ 0 → (1 - a / (a - b)) * a + (a / (a - b)) * b = 0 :=
    fun a b h => by field_simp [h]; ring
  refine ⟨t, ht_pos, ht_lt, ?_⟩
  rcases min_cases r₁ (min r₂ r₃) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
  · have h_neg : M₁ < 0 := by
      by_contra h_nn
      have ht_lt' : t < 1 := ht_lt
      have ht_eq' : t = r₁ := ht_eq
      rw [ht_eq'] at ht_lt'
      simp only [r₁, h_nn, ↓reduceIte] at ht_lt'
      linarith
    have hm1_zero : orient m p q = 0 := by
      rw [h_lin]
      have ht_eq' : t = r₁ := ht_eq
      rw [ht_eq']
      simp only [r₁, h_neg, ↓reduceIte]
      exact h_alg L₁ M₁ (by linarith)
    rcases h_on_edge p q r hm1_zero hm2 hm3 hpqr with hmp | hmq | hm_seg
    · exact Or.inl hmp
    · exact Or.inr (Or.inl hmq)
    · exact Or.inr (Or.inr (Or.inr (Or.inl hm_seg)))
  · rcases min_cases r₂ r₃ with ⟨h2_eq, _⟩ | ⟨h3_eq, _⟩
    · have h_neg : M₂ < 0 := by
        by_contra h_nn
        have ht_lt' : t < 1 := ht_lt
        have ht_eq' : t = r₂ := ht_eq.trans h2_eq
        rw [ht_eq'] at ht_lt'
        simp only [r₂, h_nn, ↓reduceIte] at ht_lt'
        linarith
      have hm2_zero : orient m q r = 0 := by
        rw [h_lin]
        have ht_eq' : t = r₂ := ht_eq.trans h2_eq
        rw [ht_eq']
        simp only [r₂, h_neg, ↓reduceIte]
        exact h_alg L₂ M₂ (by linarith)
      rcases h_on_edge q r p hm2_zero hm3 hm1 (by rw [← orient_cyclic]; exact hpqr) with hmq | hmr | hm_seg
      · exact Or.inr (Or.inl hmq)
      · exact Or.inr (Or.inr (Or.inl hmr))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm_seg))))
    · have h_neg : M₃ < 0 := by
        by_contra h_nn
        have ht_lt' : t < 1 := ht_lt
        have ht_eq' : t = r₃ := ht_eq.trans h3_eq
        rw [ht_eq'] at ht_lt'
        simp only [r₃, h_nn, ↓reduceIte] at ht_lt'
        linarith
      have hm3_zero : orient m r p = 0 := by
        rw [h_lin]
        have ht_eq' : t = r₃ := ht_eq.trans h3_eq
        rw [ht_eq']
        simp only [r₃, h_neg, ↓reduceIte]
        exact h_alg L₃ M₃ (by linarith)
      rcases h_on_edge r p q hm3_zero hm1 hm2 (by rw [orient_cyclic]; exact hpqr) with hmr | hmp | hm_seg
      · exact Or.inr (Or.inr (Or.inl hmr))
      · exact Or.inl hmp
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm_seg))))

/-- Two open segments sharing an endpoint `b` are disjoint if `a, b, c` are not collinear. -/
lemma openSegmentsDisjoint_of_noncollinear {a b c : ℝ × ℝ} (h : orient a b c ≠ 0) :
    OpenSegmentsDisjoint a b b c := by
  intro t₁ t₂ ht10 ht11 _ _ heq
  have h1 : orient (a.1 + t₁ * (b.1 - a.1), a.2 + t₁ * (b.2 - a.2)) b c =
      (1 - t₁) * orient a b c := by
    rw [orient_linear_comb]
    have hb : orient b b c = 0 := by simp only [orient]; ring
    rw [hb, mul_zero, add_zero]
  have h2 : orient (b.1 + t₂ * (c.1 - b.1), b.2 + t₂ * (c.2 - b.2)) b c = 0 := by
    simp only [orient]; ring
  rw [heq, h2] at h1
  rcases mul_eq_zero.mp h1.symm with h_one | h_or
  · linarith
  · exact h h_or

/-- If `a, b, c, d` are pairwise distinct, non-overlapping on the same line or separated,
    and `OpenSegmentsDisjoint a b c d` holds with no endpoint on the other's open segment,
    then there is a linear functional `ℓ(z) = α z.1 + β z.2 + γ` strictly positive on `[a, b]`
    and strictly negative on `[c, d]`. -/
lemma exists_separating_line_of_disjoint_segments {a b c d : ℝ × ℝ}
    (hab_ne : a ≠ b) (hcd_ne : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hdisj : OpenSegmentsDisjoint a b c d)
    (ha_not : ¬ OnOpenSegment a c d) (hb_not : ¬ OnOpenSegment b c d)
    (hc_not : ¬ OnOpenSegment c a b) (hd_not : ¬ OnOpenSegment d a b) :
    ∃ α β γ : ℝ,
      0 < α * a.1 + β * a.2 + γ ∧ 0 < α * b.1 + β * b.2 + γ ∧
      α * c.1 + β * c.2 + γ < 0 ∧ α * d.1 + β * d.2 + γ < 0 := by
  -- Helper: given `x, y, z` with `orient z x y = 0`, `z ≠ x`, `z ≠ y`, `¬ OnOpenSegment z x y`,
  -- `z` lies outside `[x, y]` in the `x` or `y` direction: `(z - x) · (y - x) < 0` or `> ‖y - x‖²`.
  have h_out : ∀ x y z : ℝ × ℝ, x ≠ y → z ≠ x → z ≠ y → ¬ OnOpenSegment z x y →
      orient z x y = 0 →
      (z.1 - x.1) * (y.1 - x.1) + (z.2 - x.2) * (y.2 - x.2) < 0 ∨
      (y.1 - x.1) * (y.1 - x.1) + (y.2 - x.2) * (y.2 - x.2) <
        (z.1 - x.1) * (y.1 - x.1) + (z.2 - x.2) * (y.2 - x.2) := by
    intro x y z hxy hzx hzy hz_not h0
    let dx := y.1 - x.1
    let dy := y.2 - x.2
    have h_sq : 0 < dx * dx + dy * dy := by
      by_contra hle
      have h1 : dx = 0 := by nlinarith
      have h2 : dy = 0 := by nlinarith
      apply hxy; ext <;> linarith
    let dot := (z.1 - x.1) * dx + (z.2 - x.2) * dy
    let t := dot / (dx * dx + dy * dy)
    have h_col : (z.1 - x.1) * dy - (z.2 - x.2) * dx = 0 := by
      simp only [orient, dx, dy] at h0 ⊢; linarith
    have hz_eq : z = (x.1 + t * dx, x.2 + t * dy) := by
      have hx_id : (z.1 - x.1) * (dx * dx + dy * dy) = dot * dx := by
        calc (z.1 - x.1) * (dx * dx + dy * dy)
            = dot * dx + ((z.1 - x.1) * dy - (z.2 - x.2) * dx) * dy := by ring
          _ = dot * dx := by rw [h_col]; ring
      have hy_id : (z.2 - x.2) * (dx * dx + dy * dy) = dot * dy := by
        calc (z.2 - x.2) * (dx * dx + dy * dy)
            = dot * dy - ((z.1 - x.1) * dy - (z.2 - x.2) * dx) * dx := by ring
          _ = dot * dy := by rw [h_col]; ring
      ext
      · simp only [t]; rw [div_mul_eq_mul_div, ← hx_id, mul_div_cancel_right₀ _ h_sq.ne']; ring
      · simp only [t]; rw [div_mul_eq_mul_div, ← hy_id, mul_div_cancel_right₀ _ h_sq.ne']; ring
    by_cases h_lt0 : dot < 0
    · exact Or.inl h_lt0
    · by_cases h_gt1 : dx * dx + dy * dy < dot
      · exact Or.inr h_gt1
      · exfalso
        have ht0 : 0 < t := by
          have h_le : 0 ≤ dot := by linarith
          by_cases h_eq : dot = 0
          · exfalso; apply hzx; rw [hz_eq]; simp [t, h_eq]
          · exact div_pos (lt_of_le_of_ne h_le (Ne.symm h_eq)) h_sq
        have ht1 : t < 1 := by
          have h_le : dot ≤ dx * dx + dy * dy := by linarith
          by_cases h_eq : dot = dx * dx + dy * dy
          · exfalso; apply hzy; rw [hz_eq]; simp [t, h_eq, h_sq.ne']; ext <;> simp [dx, dy]
          · dsimp only [t]; rw [div_lt_one h_sq]; exact lt_of_le_of_ne h_le h_eq
        exact hz_not ⟨t, ht0, ht1, hz_eq⟩
  -- Helper to turn `orient z x y` into `α z.1 + β z.2 + γ`
  have h_orient_form : ∀ x y : ℝ × ℝ, ∃ α β γ : ℝ, ∀ z : ℝ × ℝ,
      orient z x y = α * z.1 + β * z.2 + γ := by
    intro x y
    refine ⟨x.2 - y.2, y.1 - x.1, x.1 * y.2 - x.2 * y.1, fun z => ?_⟩
    simp only [orient]; ring
  -- Case 1 & 2: `c, d` strictly on same side of `a b`
  by_cases hc_pos : 0 < orient c a b ∧ 0 < orient d a b
  · obtain ⟨α, β, γ, hL⟩ := h_orient_form a b
    let δ := min (orient c a b) (orient d a b) / 2
    have hδ : 0 < δ := half_pos (lt_min hc_pos.1 hc_pos.2)
    refine ⟨-α, -β, -γ + δ, ?_, ?_, ?_, ?_⟩
    · have ha0 : orient a a b = 0 := by simp [orient]
      linarith [hL a]
    · have hb0 : orient b a b = 0 := by simp [orient]
      linarith [hL b]
    · have h1 : δ ≤ orient c a b / 2 := by dsimp [δ]; linarith [min_le_left (orient c a b) (orient d a b)]
      linarith [hL c]
    · have h2 : δ ≤ orient d a b / 2 := by dsimp [δ]; linarith [min_le_right (orient c a b) (orient d a b)]
      linarith [hL d]
  · by_cases hc_neg : orient c a b < 0 ∧ orient d a b < 0
    · obtain ⟨α, β, γ, hL⟩ := h_orient_form a b
      let δ := min (-orient c a b) (-orient d a b) / 2
      have hδ : 0 < δ := half_pos (lt_min (neg_pos.mpr hc_neg.1) (neg_pos.mpr hc_neg.2))
      refine ⟨α, β, γ + δ, ?_, ?_, ?_, ?_⟩
      · have ha0 : orient a a b = 0 := by simp [orient]
        linarith [hL a]
      · have hb0 : orient b a b = 0 := by simp [orient]
        linarith [hL b]
      · have h1 : δ ≤ -orient c a b / 2 := by dsimp [δ]; linarith [min_le_left (-orient c a b) (-orient d a b)]
        linarith [hL c]
      · have h2 : δ ≤ -orient d a b / 2 := by dsimp [δ]; linarith [min_le_right (-orient c a b) (-orient d a b)]
        linarith [hL d]
    · -- Case 3 & 4: `a, b` strictly on same side of `c d`
      by_cases ha_pos : 0 < orient a c d ∧ 0 < orient b c d
      · obtain ⟨α, β, γ, hL⟩ := h_orient_form c d
        let δ := min (orient a c d) (orient b c d) / 2
        have hδ : 0 < δ := half_pos (lt_min ha_pos.1 ha_pos.2)
        refine ⟨α, β, γ - δ, ?_, ?_, ?_, ?_⟩
        · have h1 : δ ≤ orient a c d / 2 := by dsimp [δ]; linarith [min_le_left (orient a c d) (orient b c d)]
          linarith [hL a]
        · have h2 : δ ≤ orient b c d / 2 := by dsimp [δ]; linarith [min_le_right (orient a c d) (orient b c d)]
          linarith [hL b]
        · have hc0 : orient c c d = 0 := by simp [orient]
          linarith [hL c]
        · have hd0 : orient d c d = 0 := by simp [orient]
          linarith [hL d]
      · by_cases ha_neg : orient a c d < 0 ∧ orient b c d < 0
        · obtain ⟨α, β, γ, hL⟩ := h_orient_form c d
          let δ := min (-orient a c d) (-orient b c d) / 2
          have hδ : 0 < δ := half_pos (lt_min (neg_pos.mpr ha_neg.1) (neg_pos.mpr ha_neg.2))
          refine ⟨-α, -β, -γ - δ, ?_, ?_, ?_, ?_⟩
          · have h1 : δ ≤ -orient a c d / 2 := by dsimp [δ]; linarith [min_le_left (-orient a c d) (-orient b c d)]
            linarith [hL a]
          · have h2 : δ ≤ -orient b c d / 2 := by dsimp [δ]; linarith [min_le_right (-orient a c d) (-orient b c d)]
            linarith [hL b]
          · have hc0 : orient c c d = 0 := by simp [orient]
            linarith [hL c]
          · have hd0 : orient d c d = 0 := by simp [orient]
            linarith [hL d]
        · -- Helper when `orient c' a' b' = 0` for two disjoint segments `[a', b']` and `[c', d']`
          have h_zero_case : ∀ a' b' c' d' : ℝ × ℝ,
              a' ≠ b' → c' ≠ d' → a' ≠ c' → a' ≠ d' → b' ≠ c' → b' ≠ d' →
              ¬ OnOpenSegment a' c' d' → ¬ OnOpenSegment b' c' d' →
              ¬ OnOpenSegment c' a' b' → ¬ OnOpenSegment d' a' b' →
              orient c' a' b' = 0 →
              ∃ α β γ : ℝ,
                0 < α * a'.1 + β * a'.2 + γ ∧ 0 < α * b'.1 + β * b'.2 + γ ∧
                α * c'.1 + β * c'.2 + γ < 0 ∧ α * d'.1 + β * d'.2 + γ < 0 := by
            -- Sub-helper when `(c' - a') · (b' - a') < 0`
            have h_left_case : ∀ x y p q : ℝ × ℝ,
                x ≠ y → p ≠ q → x ≠ p → x ≠ q → y ≠ p → y ≠ q →
                ¬ OnOpenSegment x p q → ¬ OnOpenSegment y p q →
                ¬ OnOpenSegment p x y → ¬ OnOpenSegment q x y →
                orient p x y = 0 →
                (p.1 - x.1) * (y.1 - x.1) + (p.2 - x.2) * (y.2 - x.2) < 0 →
                ∃ α β γ : ℝ,
                  0 < α * x.1 + β * x.2 + γ ∧ 0 < α * y.1 + β * y.2 + γ ∧
                  α * p.1 + β * p.2 + γ < 0 ∧ α * q.1 + β * q.2 + γ < 0 := by
              intro x y p q hxy hpq hxp hxq hyp hyq hx_n hy_n hp_n hq_n hp0 hp_dot
              let dx := y.1 - x.1
              let dy := y.2 - x.2
              have h_sq : 0 < dx * dx + dy * dy := by
                by_contra hle
                have h1 : dx = 0 := by nlinarith
                have h2 : dy = 0 := by nlinarith
                apply hxy; ext <;> linarith
              let dp := (p.1 - x.1) * dx + (p.2 - x.2) * dy
              let dq := (q.1 - x.1) * dx + (q.2 - x.2) * dy
              by_cases hq0 : orient q x y = 0
              · have hq_out := h_out x y q hxy hxq.symm hyq.symm hq_n hq0
                have hq_neg : dq < 0 := by
                  rcases hq_out with h | h
                  · exact h
                  · exfalso
                    -- `dp < 0` and `dx² + dy² < dq`, with `p, q` on line `x y`, so `x ∈ (p, q)`!
                    have h_pcol : (p.1 - x.1) * dy - (p.2 - x.2) * dx = 0 := by
                      simp only [orient, dx, dy] at hp0 ⊢; linarith
                    have h_qcol : (q.1 - x.1) * dy - (q.2 - x.2) * dx = 0 := by
                      simp only [orient, dx, dy] at hq0 ⊢; linarith
                    have hp_eq : p = (x.1 + (dp / (dx * dx + dy * dy)) * dx,
                        x.2 + (dp / (dx * dx + dy * dy)) * dy) := by
                      have h1 : (p.1 - x.1) * (dx * dx + dy * dy) = dp * dx := by
                        calc (p.1 - x.1) * (dx * dx + dy * dy)
                            = dp * dx + ((p.1 - x.1) * dy - (p.2 - x.2) * dx) * dy := by ring
                          _ = dp * dx := by rw [h_pcol]; ring
                      have h2 : (p.2 - x.2) * (dx * dx + dy * dy) = dp * dy := by
                        calc (p.2 - x.2) * (dx * dx + dy * dy)
                            = dp * dy - ((p.1 - x.1) * dy - (p.2 - x.2) * dx) * dx := by ring
                          _ = dp * dy := by rw [h_pcol]; ring
                      ext
                      · dsimp only; rw [div_mul_eq_mul_div, ← h1, mul_div_cancel_right₀ _ h_sq.ne']; ring
                      · dsimp only; rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_right₀ _ h_sq.ne']; ring
                    have hq_eq : q = (x.1 + (dq / (dx * dx + dy * dy)) * dx,
                        x.2 + (dq / (dx * dx + dy * dy)) * dy) := by
                      have h1 : (q.1 - x.1) * (dx * dx + dy * dy) = dq * dx := by
                        calc (q.1 - x.1) * (dx * dx + dy * dy)
                            = dq * dx + ((q.1 - x.1) * dy - (q.2 - x.2) * dx) * dy := by ring
                          _ = dq * dx := by rw [h_qcol]; ring
                      have h2 : (q.2 - x.2) * (dx * dx + dy * dy) = dq * dy := by
                        calc (q.2 - x.2) * (dx * dx + dy * dy)
                            = dq * dy - ((q.1 - x.1) * dy - (q.2 - x.2) * dx) * dx := by ring
                          _ = dq * dy := by rw [h_qcol]; ring
                      ext
                      · dsimp only; rw [div_mul_eq_mul_div, ← h1, mul_div_cancel_right₀ _ h_sq.ne']; ring
                      · dsimp only; rw [div_mul_eq_mul_div, ← h2, mul_div_cancel_right₀ _ h_sq.ne']; ring
                    let s := -dp / (dq - dp)
                    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
                    have hs1 : s < 1 := by rw [div_lt_one (by linarith)]; linarith
                    apply hx_n
                    refine ⟨s, hs0, hs1, ?_⟩
                    ext
                    · rw [hp_eq, hq_eq]
                      have hne1 : dq - dp ≠ 0 := by linarith
                      simp only [s]; field_simp [hne1, h_sq.ne']; ring
                    · rw [hp_eq, hq_eq]
                      have hne1 : dq - dp ≠ 0 := by linarith
                      simp only [s]; field_simp [hne1, h_sq.ne']; ring
                let δ := min (-dp) (-dq) / 2
                have hδ : 0 < δ := half_pos (lt_min (by linarith) (by linarith))
                refine ⟨dx, dy, -(dx * x.1 + dy * x.2) + δ, ?_, ?_, ?_, ?_⟩
                · linarith
                · have h_val : dx * y.1 + dy * y.2 - (dx * x.1 + dy * x.2) = dx * dx + dy * dy := by
                    simp only [dx, dy]; ring
                  linarith
                · have h1 : δ ≤ -dp / 2 := by dsimp [δ]; linarith [min_le_left (-dp) (-dq)]
                  have h_val : dx * p.1 + dy * p.2 - (dx * x.1 + dy * x.2) = dp := by
                    simp only [dp, dx, dy]; ring
                  linarith
                · have h2 : δ ≤ -dq / 2 := by dsimp [δ]; linarith [min_le_right (-dp) (-dq)]
                  have h_val : dx * q.1 + dy * q.2 - (dx * x.1 + dy * x.2) = dq := by
                    simp only [dq, dx, dy]; ring
                  linarith
              · -- `orient q x y ≠ 0`: tilt `± orient z x y` by `ε * ((z - x)·(y - x) + δ)`
                obtain ⟨α₁, β₁, γ₁, hL⟩ := h_orient_form x y
                let δ := (-dp) / 2
                have hδ : 0 < δ := half_pos (by linarith)
                let ℓ (z : ℝ × ℝ) := dx * z.1 + dy * z.2 - (dx * x.1 + dy * x.2) + δ
                have hℓx : 0 < ℓ x := by dsimp [ℓ]; linarith
                have hℓy : 0 < ℓ y := by
                  have : dx * y.1 + dy * y.2 - (dx * x.1 + dy * x.2) = dx * dx + dy * dy := by
                    simp only [dx, dy]; ring
                  dsimp [ℓ]; linarith
                have hℓp : ℓ p < 0 := by
                  have : dx * p.1 + dy * p.2 - (dx * x.1 + dy * x.2) = dp := by
                    simp only [dp, dx, dy]; ring
                  dsimp [ℓ, δ]; linarith
                by_cases hq_pos : 0 < orient q x y
                · let ε := orient q x y / (2 * (|ℓ q| + 1))
                  have hε : 0 < ε := div_pos hq_pos (by positivity)
                  refine ⟨-α₁ + ε * dx, -β₁ + ε * dy,
                    -γ₁ + ε * (-(dx * x.1 + dy * x.2) + δ), ?_, ?_, ?_, ?_⟩
                  · have hx0 : orient x x y = 0 := by simp [orient]
                    have := hL x; dsimp [ℓ] at hℓx; nlinarith
                  · have hy0 : orient y x y = 0 := by simp [orient]
                    have := hL y; dsimp [ℓ] at hℓy; nlinarith
                  · have := hL p; dsimp [ℓ] at hℓp; nlinarith
                  · have h_abs : ℓ q ≤ |ℓ q| := le_abs_self _
                    have h_mul : ε * ℓ q ≤ orient q x y / 2 := by
                      have : ε * (|ℓ q| + 1) = orient q x y / 2 := by
                        dsimp [ε]; field_simp [(by positivity : |ℓ q| + 1 ≠ 0)]
                      nlinarith
                    have := hL q; dsimp [ℓ] at h_mul ⊢; linarith
                · have hq_neg : orient q x y < 0 := lt_of_le_of_ne (le_of_not_gt hq_pos) hq0
                  let ε := (-orient q x y) / (2 * (|ℓ q| + 1))
                  have hε : 0 < ε := div_pos (neg_pos.mpr hq_neg) (by positivity)
                  refine ⟨α₁ + ε * dx, β₁ + ε * dy,
                    γ₁ + ε * (-(dx * x.1 + dy * x.2) + δ), ?_, ?_, ?_, ?_⟩
                  · have hx0 : orient x x y = 0 := by simp [orient]
                    have := hL x; dsimp [ℓ] at hℓx; nlinarith
                  · have hy0 : orient y x y = 0 := by simp [orient]
                    have := hL y; dsimp [ℓ] at hℓy; nlinarith
                  · have := hL p; dsimp [ℓ] at hℓp; nlinarith
                  · have h_abs : ℓ q ≤ |ℓ q| := le_abs_self _
                    have h_mul : ε * ℓ q ≤ (-orient q x y) / 2 := by
                      have : ε * (|ℓ q| + 1) = (-orient q x y) / 2 := by
                        dsimp [ε]; field_simp [(by positivity : |ℓ q| + 1 ≠ 0)]
                      nlinarith
                    have := hL q; dsimp [ℓ] at h_mul ⊢; linarith
            intro a' b' c' d' hab' hcd' hac' had' hbc' hbd' ha_n' hb_n' hc_n' hd_n' h0'
            rcases h_out a' b' c' hab' hac'.symm hbc'.symm hc_n' h0' with h_lt | h_gt
            · exact h_left_case a' b' c' d' hab' hcd' hac' had' hbc' hbd' ha_n' hb_n' hc_n' hd_n' h0' h_lt
            · have h_on_swap : ∀ z u v : ℝ × ℝ, ¬ OnOpenSegment z u v → ¬ OnOpenSegment z v u := by
                intro z u v hn ⟨t, ht0, ht1, hz⟩
                apply hn
                refine ⟨1 - t, by linarith, by linarith, ?_⟩
                rw [hz]; ext <;> ring
              have h0_swap : orient c' b' a' = 0 := by rw [orient_swap]; linarith
              have h_dot_swap : (c'.1 - b'.1) * (a'.1 - b'.1) + (c'.2 - b'.2) * (a'.2 - b'.2) < 0 := by
                linarith
              obtain ⟨α, β, γ, h1, h2, h3, h4⟩ := h_left_case b' a' c' d' hab'.symm hcd' hbc' hbd' hac' had'
                hb_n' ha_n' (h_on_swap _ _ _ hc_n') (h_on_swap _ _ _ hd_n') h0_swap h_dot_swap
              exact ⟨α, β, γ, h2, h1, h3, h4⟩
          have h_on_swap : ∀ z u v : ℝ × ℝ, ¬ OnOpenSegment z u v → ¬ OnOpenSegment z v u := by
            intro z u v hn ⟨t, ht0, ht1, hz⟩
            apply hn
            refine ⟨1 - t, by linarith, by linarith, ?_⟩
            rw [hz]; ext <;> ring
          -- Check which of `orient c a b, orient d a b, orient a c d, orient b c d` is `0`
          by_cases h1 : orient c a b = 0
          · exact h_zero_case a b c d hab_ne hcd_ne hac had hbc hbd ha_not hb_not hc_not hd_not h1
          · by_cases h2 : orient d a b = 0
            · obtain ⟨α, β, γ, ha', hb', hd', hc'⟩ := h_zero_case a b d c hab_ne hcd_ne.symm
                had hac hbd hbc (h_on_swap _ _ _ ha_not) (h_on_swap _ _ _ hb_not) hd_not hc_not h2
              exact ⟨α, β, γ, ha', hb', hc', hd'⟩
            · by_cases h3 : orient a c d = 0
              · obtain ⟨α, β, γ, hc', hd', ha', hb'⟩ := h_zero_case c d a b hcd_ne hab_ne
                  hac.symm hbc.symm had.symm hbd.symm hc_not hd_not ha_not hb_not h3
                exact ⟨-α, -β, -γ, by linarith, by linarith, by linarith, by linarith⟩
              · by_cases h4 : orient b c d = 0
                · obtain ⟨α, β, γ, hc', hd', hb', ha'⟩ := h_zero_case c d b a hcd_ne hab_ne.symm
                    hbc.symm hac.symm hbd.symm had.symm
                    (h_on_swap _ _ _ hc_not) (h_on_swap _ _ _ hd_not) hb_not ha_not h4
                  exact ⟨-α, -β, -γ, by linarith, by linarith, by linarith, by linarith⟩
                · exfalso
                  have h_cross_cd : (orient c a b < 0 ∧ 0 < orient d a b) ∨
                      (0 < orient c a b ∧ orient d a b < 0) := by
                    rcases lt_or_gt_of_ne h1 with hc1 | hc1 <;> rcases lt_or_gt_of_ne h2 with hd1 | hd1
                    · exact absurd ⟨hc1, hd1⟩ hc_neg
                    · exact Or.inl ⟨hc1, hd1⟩
                    · exact Or.inr ⟨hc1, hd1⟩
                    · exact absurd ⟨hc1, hd1⟩ hc_pos
                  have h_cross_ab : (orient a c d < 0 ∧ 0 < orient b c d) ∨
                      (0 < orient a c d ∧ orient b c d < 0) := by
                    rcases lt_or_gt_of_ne h3 with ha1 | ha1 <;> rcases lt_or_gt_of_ne h4 with hb1 | hb1
                    · exact absurd ⟨ha1, hb1⟩ ha_neg
                    · exact Or.inl ⟨ha1, hb1⟩
                    · exact Or.inr ⟨ha1, hb1⟩
                    · exact absurd ⟨ha1, hb1⟩ ha_pos
                  exact not_openSegmentsDisjoint_of_cross h_cross_ab h_cross_cd hdisj

/-- If `a ∉ [b, c]` (with `b ≠ c, a ≠ b, a ≠ c`), there is a linear functional `ℓ(z) = α z.1 + β z.2 + γ`
    strictly positive at `a` and strictly negative at `b` and `c`. -/
lemma exists_separating_line_point_segment {a b c : ℝ × ℝ}
    (hbc : b ≠ c) (hab : a ≠ b) (hac : a ≠ c) (ha_not : ¬ OnOpenSegment a b c) :
    ∃ α β γ : ℝ,
      0 < α * a.1 + β * a.2 + γ ∧
      α * b.1 + β * b.2 + γ < 0 ∧
      α * c.1 + β * c.2 + γ < 0 := by
  by_cases hor : orient a b c = 0
  · have h_dot : (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2) < 0 ∨
        (a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2) < 0 := by
      let dx := c.1 - b.1
      let dy := c.2 - b.2
      have h_sq : 0 < dx * dx + dy * dy := by
        by_contra h
        have h1 : dx = 0 := by nlinarith
        have h2 : dy = 0 := by nlinarith
        exact hbc (Prod.ext (by dsimp [dx] at h1; linarith) (by dsimp [dy] at h2; linarith))
      have h_sq' : dx ^ 2 + dy ^ 2 ≠ 0 := by nlinarith [h_sq]
      let t := ((a.1 - b.1) * dx + (a.2 - b.2) * dy) / (dx * dx + dy * dy)
      have ha_eq : a = (b.1 + t * dx, b.2 + t * dy) := by
        ext
        · have hx : (a.1 - b.1) * (dx * dx + dy * dy) = ((a.1 - b.1) * dx + (a.2 - b.2) * dy) * dx := by
            have h_id : (a.1 - b.1) * (dx * dx + dy * dy) - ((a.1 - b.1) * dx + (a.2 - b.2) * dy) * dx =
                -dy * orient a b c := by simp only [orient, dx, dy]; ring
            rw [hor, mul_zero] at h_id; linarith
          dsimp [t]
          have hx' : (a.1 - b.1) * (dx ^ 2 + dy ^ 2) = ((a.1 - b.1) * dx + (a.2 - b.2) * dy) * dx := by
            linarith [show dx * dx + dy * dy = dx ^ 2 + dy ^ 2 by ring]
          field_simp [h_sq']; linarith
        · have hy : (a.2 - b.2) * (dx * dx + dy * dy) = ((a.1 - b.1) * dx + (a.2 - b.2) * dy) * dy := by
            have h_id : (a.2 - b.2) * (dx * dx + dy * dy) - ((a.1 - b.1) * dx + (a.2 - b.2) * dy) * dy =
                dx * orient a b c := by simp only [orient, dx, dy]; ring
            rw [hor, mul_zero] at h_id; linarith
          dsimp [t]
          have hy' : (a.2 - b.2) * (dx ^ 2 + dy ^ 2) = ((a.1 - b.1) * dx + (a.2 - b.2) * dy) * dy := by
            linarith [show dx * dx + dy * dy = dx ^ 2 + dy ^ 2 by ring]
          field_simp [h_sq']; linarith
      by_cases ht0 : t ≤ 0
      · have ht_lt : t < 0 := lt_of_le_of_ne ht0 (fun h => hab (by rw [ha_eq, h]; simp))
        left
        have : (a.1 - b.1) * dx + (a.2 - b.2) * dy = t * (dx * dx + dy * dy) := by
          dsimp [t]; field_simp [h_sq']
        nlinarith
      · have ht1 : 1 ≤ t := by
          by_contra hlt
          exact ha_not ⟨t, lt_of_not_ge ht0, lt_of_not_ge hlt, ha_eq⟩
        have ht_gt : 1 < t := lt_of_le_of_ne ht1 (fun h => hac (by rw [ha_eq, ← h]; simp [dx, dy]))
        right
        have : (a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2) =
            (1 - t) * (dx * dx + dy * dy) := by
          have h1 : a.1 - c.1 = (t - 1) * dx := by
            have := (Prod.ext_iff.mp ha_eq).1; dsimp [dx] at *; linarith
          have h2 : a.2 - c.2 = (t - 1) * dy := by
            have := (Prod.ext_iff.mp ha_eq).2; dsimp [dy] at *; linarith
          rw [h1, h2]; dsimp [dx, dy]; ring
        nlinarith
    rcases h_dot with h_left | h_right
    · let α := a.1 - b.1
      let β := a.2 - b.2
      let d := α * α + β * β
      have hd : 0 < d := by
        by_contra h
        dsimp [d] at h
        have h1 : α = 0 := by nlinarith
        have h2 : β = 0 := by nlinarith
        exact hab (Prod.ext (by dsimp [α] at h1; linarith) (by dsimp [β] at h2; linarith))
      refine ⟨α, β, -(α * b.1 + β * b.2) - d / 2, ?_, ?_, ?_⟩
      · have : α * a.1 + β * a.2 - (α * b.1 + β * b.2) = d := by simp only [d, α, β]; ring
        linarith
      · linarith
      · have : α * c.1 + β * c.2 - (α * b.1 + β * b.2) =
            (a.1 - b.1) * (c.1 - b.1) + (a.2 - b.2) * (c.2 - b.2) := by simp only [α, β]; ring
        linarith
    · let α := a.1 - c.1
      let β := a.2 - c.2
      let d := α * α + β * β
      have hd : 0 < d := by
        by_contra h
        dsimp [d] at h
        have h1 : α = 0 := by nlinarith
        have h2 : β = 0 := by nlinarith
        exact hac (Prod.ext (by dsimp [α] at h1; linarith) (by dsimp [β] at h2; linarith))
      refine ⟨α, β, -(α * c.1 + β * c.2) - d / 2, ?_, ?_, ?_⟩
      · have : α * a.1 + β * a.2 - (α * c.1 + β * c.2) = d := by simp only [d, α, β]; ring
        linarith
      · have : α * b.1 + β * b.2 - (α * c.1 + β * c.2) =
            (a.1 - c.1) * (b.1 - c.1) + (a.2 - c.2) * (b.2 - c.2) := by simp only [α, β]; ring
        linarith
      · linarith
  · rcases lt_or_gt_of_ne hor with h_neg | h_pos
    · refine ⟨c.2 - b.2, -(c.1 - b.1),
        -((c.2 - b.2) * b.1 - (c.1 - b.1) * b.2) - (-orient a b c) / 2, ?_, ?_, ?_⟩
      · have : (c.2 - b.2) * a.1 - (c.1 - b.1) * a.2 -
            ((c.2 - b.2) * b.1 - (c.1 - b.1) * b.2) = -orient a b c := by
          simp only [orient]; ring
        linarith
      · linarith
      · have : (c.2 - b.2) * c.1 - (c.1 - b.1) * c.2 -
            ((c.2 - b.2) * b.1 - (c.1 - b.1) * b.2) = 0 := by ring
        linarith
    · refine ⟨-(c.2 - b.2), c.1 - b.1,
        -((-(c.2 - b.2)) * b.1 + (c.1 - b.1) * b.2) - orient a b c / 2, ?_, ?_, ?_⟩
      · have : -(c.2 - b.2) * a.1 + (c.1 - b.1) * a.2 -
            ((-(c.2 - b.2)) * b.1 + (c.1 - b.1) * b.2) = orient a b c := by
          simp only [orient]; ring
        linarith
      · linarith
      · have : -(c.2 - b.2) * c.1 + (c.1 - b.1) * c.2 -
            ((-(c.2 - b.2)) * b.1 + (c.1 - b.1) * b.2) = 0 := by ring
        linarith

/-- Perturbing `p₀` along `u` preserves finitely many strict linear inequalities for all sufficiently small `ε > 0`. -/
lemma exists_eps_of_linear_pos (p₀ u : ℝ × ℝ) (ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (L : List (ℝ × ℝ × ℝ))
    (hL : ∀ t ∈ L, 0 < t.1 * p₀.1 + t.2.1 * p₀.2 + t.2.2) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ ≤ ε₀ ∧
      ∀ ε, 0 < ε → ε < ε₁ → ∀ t ∈ L,
        0 < t.1 * (p₀.1 + ε * u.1) + t.2.1 * (p₀.2 + ε * u.2) + t.2.2 := by
  induction L with
  | nil => exact ⟨ε₀, hε₀, le_rfl, fun _ _ _ _ ht => by simp at ht⟩
  | cons a L ih =>
    obtain ⟨ε₁, hε₁_pos, hε₁_le, hL₁⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
    have ha : 0 < a.1 * p₀.1 + a.2.1 * p₀.2 + a.2.2 := hL a List.mem_cons_self
    let slope := a.1 * u.1 + a.2.1 * u.2
    let ε₂ := min ε₁ ((a.1 * p₀.1 + a.2.1 * p₀.2 + a.2.2) / (2 * (|slope| + 1)))
    have hε₂_pos : 0 < ε₂ := lt_min hε₁_pos (div_pos ha (by positivity))
    refine ⟨ε₂, hε₂_pos, le_trans (min_le_left _ _) hε₁_le, fun ε hε_pos hε_lt t ht => ?_⟩
    rcases List.mem_cons.mp ht with rfl | htL
    · have h_val : t.1 * (p₀.1 + ε * u.1) + t.2.1 * (p₀.2 + ε * u.2) + t.2.2 =
          (t.1 * p₀.1 + t.2.1 * p₀.2 + t.2.2) + ε * slope := by
        dsimp [slope]; ring
      rw [h_val]
      have h_abs : -slope ≤ |slope| := neg_le_abs slope
      have hε_le2 : ε < (t.1 * p₀.1 + t.2.1 * p₀.2 + t.2.2) / (2 * (|slope| + 1)) :=
        lt_of_lt_of_le hε_lt (min_le_right _ _)
      have h_bound : ε * (|slope| + 1) < (t.1 * p₀.1 + t.2.1 * p₀.2 + t.2.2) / 2 := by
        have h1 : ε * (2 * (|slope| + 1)) < t.1 * p₀.1 + t.2.1 * p₀.2 + t.2.2 :=
          (lt_div_iff₀ (by positivity)).mp hε_le2
        linarith
      nlinarith
    · exact hL₁ ε hε_pos (lt_of_lt_of_le hε_lt (min_le_left _ _)) t htL

/-- Quadratic perturbation `q₀ + (δ, δ^2)` preserves finitely many strict linear inequalities
    and avoids finitely many lines `pq` with `p ≠ q`. -/
lemma exists_parabola_avoid_lines (q₀ : ℝ × ℝ)
    (L : List (ℝ × ℝ × ℝ)) (hL : ∀ t ∈ L, 0 < t.1 * q₀.1 + t.2.1 * q₀.2 + t.2.2)
    (S : Finset ((ℝ × ℝ) × (ℝ × ℝ))) (hS : ∀ pq ∈ S, pq.1 ≠ pq.2) :
    ∃ δ : ℝ, 0 < δ ∧
      (∀ t ∈ L, 0 < t.1 * (q₀.1 + δ) + t.2.1 * (q₀.2 + δ ^ 2) + t.2.2) ∧
      (∀ pq ∈ S, orient (q₀.1 + δ, q₀.2 + δ ^ 2) pq.1 pq.2 ≠ 0) := by
  have h_lin : ∃ δ_max : ℝ, 0 < δ_max ∧ δ_max ≤ 1 ∧
      ∀ δ, 0 < δ → δ < δ_max → ∀ t ∈ L,
        0 < t.1 * (q₀.1 + δ) + t.2.1 * (q₀.2 + δ ^ 2) + t.2.2 := by
    induction L with
    | nil => exact ⟨1, one_pos, le_rfl, fun _ _ _ _ ht => by simp at ht⟩
    | cons a L ih =>
      obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hL₁⟩ := ih (fun t ht => hL t (List.mem_cons_of_mem _ ht))
      have ha : 0 < a.1 * q₀.1 + a.2.1 * q₀.2 + a.2.2 := hL a List.mem_cons_self
      let δ₂ := min δ₁ ((a.1 * q₀.1 + a.2.1 * q₀.2 + a.2.2) / (2 * (|a.1| + |a.2.1| + 1)))
      have hδ₂_pos : 0 < δ₂ := lt_min hδ₁_pos (div_pos ha (by positivity))
      refine ⟨δ₂, hδ₂_pos, le_trans (min_le_left _ _) hδ₁_le, fun δ hδ_pos hδ_lt t ht => ?_⟩
      rcases List.mem_cons.mp ht with rfl | htL
      · have hδ_le1 : δ ≤ 1 := le_trans (le_of_lt hδ_lt) (le_trans (min_le_left _ _) hδ₁_le)
        have h_val : t.1 * (q₀.1 + δ) + t.2.1 * (q₀.2 + δ ^ 2) + t.2.2 =
            (t.1 * q₀.1 + t.2.1 * q₀.2 + t.2.2) + δ * t.1 + δ ^ 2 * t.2.1 := by ring
        rw [h_val]
        have hδ_le2 : δ < (t.1 * q₀.1 + t.2.1 * q₀.2 + t.2.2) / (2 * (|t.1| + |t.2.1| + 1)) :=
          lt_of_lt_of_le hδ_lt (min_le_right _ _)
        have h_bound : δ * (|t.1| + |t.2.1| + 1) < (t.1 * q₀.1 + t.2.1 * q₀.2 + t.2.2) / 2 := by
          have h1 : δ * (2 * (|t.1| + |t.2.1| + 1)) < t.1 * q₀.1 + t.2.1 * q₀.2 + t.2.2 :=
            (lt_div_iff₀ (by positivity)).mp hδ_le2
          linarith
        have h_sq : δ ^ 2 ≤ δ := by nlinarith
        have h_t1 : -t.1 ≤ |t.1| := neg_le_abs t.1
        have h_t2 : -t.2.1 ≤ |t.2.1| := neg_le_abs t.2.1
        nlinarith [mul_le_mul_of_nonneg_left h_t1 (le_of_lt hδ_pos),
          mul_le_mul_of_nonneg_left h_t2 (sq_nonneg δ),
          mul_le_mul_of_nonneg_right h_sq (abs_nonneg t.2.1)]
      · exact hL₁ δ hδ_pos (lt_of_lt_of_le hδ_lt (min_le_left _ _)) t htL
  obtain ⟨δ_max, hδ_pos, _, hL_all⟩ := h_lin
  let N := 2 * S.card + 1
  let g : Fin N → ℝ := fun k => δ_max * ((k.1 : ℝ) + 1) / ((N : ℝ) + 1)
  have hg_pos : ∀ k : Fin N, 0 < g k := fun k => by
    dsimp [g]; positivity
  have hg_lt : ∀ k : Fin N, g k < δ_max := fun k => by
    dsimp [g]
    rw [div_lt_iff₀ (by positivity)]
    have hk : (k.1 : ℝ) + 1 < (N : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ k.2
    nlinarith
  have hg_inj : Function.Injective g := by
    intro k₁ k₂ hk
    dsimp [g] at hk
    have h1 : δ_max * ((k₁.1 : ℝ) + 1) = δ_max * ((k₂.1 : ℝ) + 1) := by
      have := congr_arg (· * ((N : ℝ) + 1)) hk
      simpa [(by positivity : (N : ℝ) + 1 ≠ 0)] using this
    have h2 : (k₁.1 : ℝ) + 1 = (k₂.1 : ℝ) + 1 := mul_left_cancel₀ hδ_pos.ne' h1
    exact Fin.ext (by exact_mod_cast (by linarith : (k₁.1 : ℝ) = (k₂.1 : ℝ)))
  -- Each `pq ∈ S` eliminates at most 2 indices `k : Fin N`
  let bad (pq : (ℝ × ℝ) × (ℝ × ℝ)) : Finset (Fin N) :=
    Finset.univ.filter (fun k => orient (q₀.1 + g k, q₀.2 + (g k) ^ 2) pq.1 pq.2 = 0)
  have hbad_card : ∀ pq ∈ S, (bad pq).card ≤ 2 := by
    intro pq hpq
    by_contra h_gt
    obtain ⟨k₁, k₂, k₃, hk₁, hk₂, hk₃, hne12, hne13, hne23⟩ :=
      Finset.two_lt_card_iff.mp (by omega : 2 < (bad pq).card)
    have h1 : orient (q₀.1 + g k₁, q₀.2 + (g k₁) ^ 2) pq.1 pq.2 = 0 :=
      (Finset.mem_filter.mp hk₁).2
    have h2 : orient (q₀.1 + g k₂, q₀.2 + (g k₂) ^ 2) pq.1 pq.2 = 0 :=
      (Finset.mem_filter.mp hk₂).2
    have h3 : orient (q₀.1 + g k₃, q₀.2 + (g k₃) ^ 2) pq.1 pq.2 = 0 :=
      (Finset.mem_filter.mp hk₃).2
    have hx12 : g k₁ ≠ g k₂ := fun h => hne12 (hg_inj h)
    have hx13 : g k₁ ≠ g k₃ := fun h => hne13 (hg_inj h)
    have hx23 : g k₂ ≠ g k₃ := fun h => hne23 (hg_inj h)
    have h_diff12 : (g k₂ - g k₁) * (-(pq.2.1 - pq.1.1) * (g k₂ + g k₁) + (pq.2.2 - pq.1.2)) = 0 := by
      simp only [orient] at h1 h2; linarith
    have h_diff13 : (g k₃ - g k₁) * (-(pq.2.1 - pq.1.1) * (g k₃ + g k₁) + (pq.2.2 - pq.1.2)) = 0 := by
      simp only [orient] at h1 h3; linarith
    have h_lin12 : -(pq.2.1 - pq.1.1) * (g k₂ + g k₁) + (pq.2.2 - pq.1.2) = 0 :=
      (mul_eq_zero.mp h_diff12).resolve_left (sub_ne_zero.mpr hx12.symm)
    have h_lin13 : -(pq.2.1 - pq.1.1) * (g k₃ + g k₁) + (pq.2.2 - pq.1.2) = 0 :=
      (mul_eq_zero.mp h_diff13).resolve_left (sub_ne_zero.mpr hx13.symm)
    have h_sub : (pq.2.1 - pq.1.1) * (g k₃ - g k₂) = 0 := by linarith
    have h_dx : pq.2.1 - pq.1.1 = 0 :=
      (mul_eq_zero.mp h_sub).resolve_right (sub_ne_zero.mpr hx23.symm)
    have h_dy : pq.2.2 - pq.1.2 = 0 := by rw [h_dx] at h_lin12; linarith
    exact hS pq hpq (Prod.ext (by linarith) (by linarith))
  have h_union_card : (S.biUnion bad).card < (Finset.univ : Finset (Fin N)).card := by
    calc (S.biUnion bad).card
        ≤ ∑ pq ∈ S, (bad pq).card := Finset.card_biUnion_le
      _ ≤ ∑ _pq ∈ S, 2 := Finset.sum_le_sum hbad_card
      _ = 2 * S.card := by simp [mul_comm]
      _ < N := by omega
      _ = (Finset.univ : Finset (Fin N)).card := by simp
  obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card h_union_card
  refine ⟨g k, hg_pos k, hL_all (g k) (hg_pos k) (hg_lt k), fun pq hpq => ?_⟩
  intro h_zero
  apply hk_not
  exact Finset.mem_biUnion.mpr ⟨pq, hpq, Finset.mem_filter.mpr ⟨Finset.mem_univ k, h_zero⟩⟩

end PlaneGeometry2D

section PlaneTriangulationAndFary

/-- A straight-line plane drawing of a triangulation `(G, a₀, b₀, c₀, faces)`. -/
structure IsPlaneDrawing {V : Type*} (G : SimpleGraph V) (a₀ b₀ c₀ : V)
    (faces : Finset (V × V × V)) (pos : V → ℝ × ℝ) : Prop where
  inj : Function.Injective pos
  disj : ∀ u v x y : V, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    OpenSegmentsDisjoint (pos u) (pos v) (pos x) (pos y)
  pos_orient : ∀ f ∈ faces, 0 < orient (pos f.1) (pos f.2.1) (pos f.2.2)
  empty_faces : ∀ f ∈ faces, ∀ z : V, z ∉ ({f.1, f.2.1, f.2.2} : Finset V) →
    ¬ InClosedTriangle (pos z) (pos f.1) (pos f.2.1) (pos f.2.2)
  outer_orient : 0 < orient (pos a₀) (pos b₀) (pos c₀)
  inside_outer : ∀ z : V, z ∉ ({a₀, b₀, c₀} : Finset V) →
    InOpenTriangle (pos z) (pos a₀) (pos b₀) (pos c₀)
  no_vertex_on_edge : ∀ u v z : V, G.Adj u v → z ≠ u → z ≠ v →
    ¬ OnOpenSegment (pos z) (pos u) (pos v)

/-- Core combinatorial data of a plane triangulation (maximal planar graph on `n ≥ 3` vertices
    with outer triangle `(a₀, b₀, c₀)` and interior triangular faces `faces`). -/
structure PlaneTriangulationCore (V : Type*) [Fintype V] [DecidableEq V] where
  G : SimpleGraph V
  a₀ : V
  b₀ : V
  c₀ : V
  ha₀b₀ : a₀ ≠ b₀
  hb₀c₀ : b₀ ≠ c₀
  hc₀a₀ : c₀ ≠ a₀
  hadj_ab : G.Adj a₀ b₀
  hadj_bc : G.Adj b₀ c₀
  hadj_ca : G.Adj c₀ a₀
  faces : Finset (V × V × V)
  faces_valid : ∀ f ∈ faces, f.1 ≠ f.2.1 ∧ f.2.1 ≠ f.2.2 ∧ f.2.2 ≠ f.1 ∧
    G.Adj f.1 f.2.1 ∧ G.Adj f.2.1 f.2.2 ∧ G.Adj f.2.2 f.1
  card_ge_three : 3 ≤ Fintype.card V
  faces_three : Fintype.card V = 3 → faces = {(a₀, b₀, c₀)}
  edge_bound : G.edgeFinset.card ≤ 3 * Fintype.card V - 6
  outer_deg_ge : 4 ≤ Fintype.card V →
    7 ≤ (G.neighborFinset a₀).card + (G.neighborFinset b₀).card + (G.neighborFinset c₀).card
  wheel : ∀ v : V, v ∉ ({a₀, b₀, c₀} : Finset V) →
    ∃ (d : ℕ) (w : Fin d → V), 3 ≤ d ∧ Function.Injective w ∧
      G.neighborFinset v = Finset.univ.image w ∧
      (∀ i : Fin d, (v, w i, w ⟨(i.1 + 1) % d, Nat.mod_lt _ (Fin.pos i)⟩) ∈ faces) ∧
      (∀ f ∈ faces, v ∈ ({f.1, f.2.1, f.2.2} : Finset V) →
        ∃ i : Fin d, f = (v, w i, w ⟨(i.1 + 1) % d, Nat.mod_lt _ (Fin.pos i)⟩))

/-- Hereditary planar-triangulation property: every non-face 3-cycle splits into
    smaller plane triangulations (Jordan curve separation), and deleting a low-degree
    interior vertex with no chords from `w 0` and fan-triangulating yields a valid
    plane triangulation on `n - 1` vertices. -/
@[expose] def HereditaryPlanar.{u} :
    (n : ℕ) → ∀ {V : Type u} [Fintype V] [DecidableEq V], PlaneTriangulationCore V → Prop :=
  Nat.lt_wfRel.wf.fix fun n rec {V} _ _ T =>
    (∀ x y z : V, T.G.Adj x y → T.G.Adj y z → T.G.Adj z x →
      (¬ ∃ f ∈ T.faces, ({f.1, f.2.1, f.2.2} : Finset V) = {x, y, z}) →
      ∃ (V_int V_ext : Finset V)
        (T_int : PlaneTriangulationCore V_int) (T_ext : PlaneTriangulationCore V_ext)
        (h_int_lt : V_int.card < n) (h_ext_lt : V_ext.card < n),
        rec V_int.card h_int_lt T_int ∧
        rec V_ext.card h_ext_lt T_ext ∧
        T_int.a₀.1 = x ∧ T_int.b₀.1 = y ∧ T_int.c₀.1 = z ∧
        (∃ hx hy hz, (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) ∈ T_ext.faces) ∧
        T_ext.a₀.1 = T.a₀ ∧ T_ext.b₀.1 = T.b₀ ∧ T_ext.c₀.1 = T.c₀ ∧
        4 ≤ V_int.card ∧ V_int.card < Fintype.card V ∧ V_ext.card < Fintype.card V ∧
        V_int ∪ V_ext = Finset.univ ∧ V_int ∩ V_ext = {x, y, z} ∧
        (∀ u v : V, T.G.Adj u v →
          (∃ hu hv, T_int.G.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
          (∃ hu hv, T_ext.G.Adj ⟨u, hu⟩ ⟨v, hv⟩)) ∧
        (∀ f ∈ T.faces,
          (∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T_int.faces) ∨
          (({f.1, f.2.1, f.2.2} : Finset V) ≠ {x, y, z} ∧
            ∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T_ext.faces))) ∧
    (∀ (v : V) (_hv : v ∉ ({T.a₀, T.b₀, T.c₀} : Finset V))
      (d : ℕ) (_hd3 : 3 ≤ d) (_hd5 : d ≤ 5) (w : Fin d → {u : V // u ≠ v}),
      Function.Injective w →
      T.G.neighborFinset v = Finset.univ.image (fun i => (w i).1) →
      (∀ f ∈ T.faces, v ∈ ({f.1, f.2.1, f.2.2} : Finset V) →
        ∃ i : Fin d, f = (v, (w i).1, (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1)) →
      (∀ i : ℕ, 2 ≤ i → ∀ (_h2 : i + 1 < d), ¬ T.G.Adj (w ⟨0, by omega⟩).1 (w ⟨i, by omega⟩).1) →
      ∃ (T' : PlaneTriangulationCore {u : V // u ≠ v})
        (h_sub_lt : Fintype.card {u : V // u ≠ v} < n),
        rec (Fintype.card {u : V // u ≠ v}) h_sub_lt T' ∧
        T'.a₀.1 = T.a₀ ∧ T'.b₀.1 = T.b₀ ∧ T'.c₀.1 = T.c₀ ∧
        (∀ f ∈ T.faces, v ∉ ({f.1, f.2.1, f.2.2} : Finset V) →
          (¬ ∃ i : ℕ, ∃ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
            ({f.1, f.2.1, f.2.2} : Finset V) =
              {(w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1, (w ⟨i + 1, by omega⟩).1}) ∧
          ∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T'.faces) ∧
        (∀ u₁ u₂ : {u : V // u ≠ v}, T.G.Adj u₁.1 u₂.1 → T'.G.Adj u₁ u₂) ∧
        (∀ i : Fin d, i.1 ≠ 0 → T'.G.Adj (w ⟨0, by omega⟩) (w i)) ∧
        (∀ i : ℕ, ∀ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
          (w ⟨0, by omega⟩, w ⟨i, by omega⟩, w ⟨i + 1, by omega⟩) ∈ T'.faces))

/-- Combinatorial plane triangulation (maximal planar graph on `n ≥ 3` vertices
    with outer triangle `(a₀, b₀, c₀)`, interior triangular faces `faces`,
    and hereditary planar separation/deletion properties). -/
structure PlaneTriangulation.{u} (V : Type u) [Fintype V] [DecidableEq V]
    extends PlaneTriangulationCore V where
  hereditary : HereditaryPlanar (Fintype.card V) toPlaneTriangulationCore

/-- Every plane triangulation on `n ≥ 4` vertices has an interior vertex of degree `≤ 5`
    (by Euler's edge bound `|E| ≤ 3n - 6` and the handshaking lemma). -/
theorem exists_low_deg_interior {V : Type*} [Fintype V] [DecidableEq V]
    (T : PlaneTriangulation V) (hn : 4 ≤ Fintype.card V) :
    ∃ v : V, v ∉ ({T.a₀, T.b₀, T.c₀} : Finset V) ∧ (T.G.neighborFinset v).card ≤ 5 := by
  by_contra h_all
  push Not at h_all
  let outer : Finset V := {T.a₀, T.b₀, T.c₀}
  have h_outer_card : outer.card = 3 := by
    simp only [outer]
    rw [Finset.card_insert_of_notMem (by simp [T.ha₀b₀, T.hc₀a₀.symm]),
        Finset.card_insert_of_notMem (by simp [T.hb₀c₀]), Finset.card_singleton]
  have h_sum_deg : ∑ v : V, (T.G.neighborFinset v).card = 2 * T.G.edgeFinset.card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using T.G.sum_degrees_eq_twice_card_edges
  have h_outer_sum : 7 ≤ ∑ v ∈ outer, (T.G.neighborFinset v).card := by
    simp only [outer]
    rw [Finset.sum_insert (by simp [T.ha₀b₀, T.hc₀a₀.symm]),
        Finset.sum_insert (by simp [T.hb₀c₀]), Finset.sum_singleton]
    linarith [T.outer_deg_ge hn]
  have h_int_sum : 6 * (Fintype.card V - 3) ≤ ∑ v ∈ Finset.univ \ outer, (T.G.neighborFinset v).card := by
    have h_card_int : (Finset.univ \ outer).card = Fintype.card V - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, h_outer_card]
    calc 6 * (Fintype.card V - 3)
        = ∑ _v ∈ Finset.univ \ outer, 6 := by simp [h_card_int, mul_comm]
      _ ≤ ∑ v ∈ Finset.univ \ outer, (T.G.neighborFinset v).card := by
          refine Finset.sum_le_sum fun v hv => ?_
          exact h_all v (Finset.mem_sdiff.mp hv).2
  have h_split : ∑ v : V, (T.G.neighborFinset v).card =
      ∑ v ∈ outer, (T.G.neighborFinset v).card +
      ∑ v ∈ Finset.univ \ outer, (T.G.neighborFinset v).card := by
    rw [← Finset.sum_sdiff (Finset.subset_univ outer)]
    ring
  have h_bound := T.edge_bound
  omega

/-- Standard combinatorial reduction of a plane triangulation on `n ≥ 4` vertices:
    either split along a separating triangle `(x, y, z)` into `T_int` and `T_ext`,
    or delete an interior vertex `v` of degree `d ∈ {3, 4, 5}` and fan-triangulate
    its link `w 0, ..., w (d - 1)` from `w 0`. -/
def PlaneReduction {V : Type*} [Fintype V] [DecidableEq V] (T : PlaneTriangulation V) : Prop :=
  4 ≤ Fintype.card V →
    (∃ (x y z : V) (V_int V_ext : Finset V)
       (T_int : PlaneTriangulation V_int) (T_ext : PlaneTriangulation V_ext),
       T_int.a₀.1 = x ∧ T_int.b₀.1 = y ∧ T_int.c₀.1 = z ∧
       (∃ hx hy hz, (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) ∈ T_ext.faces) ∧
       T_ext.a₀.1 = T.a₀ ∧ T_ext.b₀.1 = T.b₀ ∧ T_ext.c₀.1 = T.c₀ ∧
       4 ≤ V_int.card ∧ V_int.card < Fintype.card V ∧ V_ext.card < Fintype.card V ∧
       V_int ∪ V_ext = Finset.univ ∧ V_int ∩ V_ext = {x, y, z} ∧
       (∀ u v : V, T.G.Adj u v →
         (∃ hu hv, T_int.G.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
         (∃ hu hv, T_ext.G.Adj ⟨u, hu⟩ ⟨v, hv⟩)) ∧
       (∀ f ∈ T.faces,
         (∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T_int.faces) ∨
         (({f.1, f.2.1, f.2.2} : Finset V) ≠ {x, y, z} ∧
           ∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T_ext.faces))) ∨
    (∃ (v : V) (hv : v ∉ ({T.a₀, T.b₀, T.c₀} : Finset V))
       (d : ℕ) (hd3 : 3 ≤ d) (hd5 : d ≤ 5) (w : Fin d → {u : V // u ≠ v})
       (T' : PlaneTriangulation {u : V // u ≠ v}),
       T'.a₀.1 = T.a₀ ∧ T'.b₀.1 = T.b₀ ∧ T'.c₀.1 = T.c₀ ∧
       Function.Injective w ∧
       T.G.neighborFinset v = Finset.univ.image (fun i => (w i).1) ∧
       (∀ f ∈ T.faces, v ∈ ({f.1, f.2.1, f.2.2} : Finset V) →
         ∃ i : Fin d, f = (v, (w i).1, (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1)) ∧
       (∀ f ∈ T.faces, v ∉ ({f.1, f.2.1, f.2.2} : Finset V) →
         (¬ ∃ i : ℕ, ∃ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
           ({f.1, f.2.1, f.2.2} : Finset V) =
             {(w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1, (w ⟨i + 1, by omega⟩).1}) ∧
         ∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T'.faces) ∧
       (∀ u₁ u₂ : {u : V // u ≠ v}, T.G.Adj u₁.1 u₂.1 → T'.G.Adj u₁ u₂) ∧
       (∀ i : Fin d, i.1 ≠ 0 → T'.G.Adj (w ⟨0, by omega⟩) (w i)) ∧
       (∀ i : ℕ, ∀ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
         (w ⟨0, by omega⟩, w ⟨i, by omega⟩, w ⟨i + 1, by omega⟩) ∈ T'.faces) ∧
       (∀ i : ℕ, ∀ (_h1 : 2 ≤ i) (_h2 : i + 1 < d), ¬ T.G.Adj (w ⟨0, by omega⟩).1 (w ⟨i, by omega⟩).1))

/-- Base case of Fáry's theorem: `n = 3`. -/
lemma fary_theorem_three {V : Type*} [Fintype V] [DecidableEq V]
    (T : PlaneTriangulation V) (h3 : Fintype.card V = 3) :
    ∃ pos : V → ℝ × ℝ, IsPlaneDrawing T.G T.a₀ T.b₀ T.c₀ T.faces pos := by
  let pos : V → ℝ × ℝ := fun z =>
    if z = T.a₀ then (0, 0) else if z = T.b₀ then (1, 0) else (0, 1)
  have h_univ : ∀ z : V, z = T.a₀ ∨ z = T.b₀ ∨ z = T.c₀ := by
    have h_card : ({T.a₀, T.b₀, T.c₀} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [T.ha₀b₀, T.hc₀a₀.symm]),
          Finset.card_insert_of_notMem (by simp [T.hb₀c₀]), Finset.card_singleton]
    have h_eq : ({T.a₀, T.b₀, T.c₀} : Finset V) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [h_card, h3])
    intro z
    have hz : z ∈ ({T.a₀, T.b₀, T.c₀} : Finset V) := h_eq ▸ Finset.mem_univ z
    simpa using hz
  have hpa : pos T.a₀ = (0, 0) := by simp [pos]
  have hpb : pos T.b₀ = (1, 0) := by simp [pos, T.ha₀b₀.symm]
  have hpc : pos T.c₀ = (0, 1) := by simp [pos, T.hc₀a₀, T.hb₀c₀.symm]
  refine ⟨pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    rcases h_univ u with rfl | rfl | rfl <;> rcases h_univ v with rfl | rfl | rfl
    all_goals simp_all
  · intro u v x y huv hxy hne
    rcases h_univ u with rfl | rfl | rfl <;> rcases h_univ v with rfl | rfl | rfl <;>
      rcases h_univ x with rfl | rfl | rfl <;> rcases h_univ y with rfl | rfl | rfl
    all_goals
      try exact absurd rfl huv.ne
      try exact absurd rfl hxy.ne
      try exact absurd rfl hne
      try (exfalso; apply hne; rw [Sym2.eq_iff]; right; exact ⟨rfl, rfl⟩)
    all_goals
      intro t₁ t₂ ht10 ht11 ht20 ht21 heq
      simp only [hpa, hpb, hpc, Prod.mk.injEq] at heq
      linarith
  · intro f hf
    rw [T.faces_three h3, Finset.mem_singleton] at hf
    subst hf
    simp [hpa, hpb, hpc, orient]
  · intro f hf z hz
    rw [T.faces_three h3, Finset.mem_singleton] at hf
    subst hf
    rcases h_univ z with rfl | rfl | rfl <;> simp at hz
  · simp [hpa, hpb, hpc, orient]
  · intro z hz
    rcases h_univ z with rfl | rfl | rfl <;> simp at hz
  · intro u v z huv hzu hzv ⟨t, ht0, ht1, hz⟩
    rcases h_univ u with rfl | rfl | rfl <;> rcases h_univ v with rfl | rfl | rfl <;>
      rcases h_univ z with rfl | rfl | rfl
    all_goals
      try exact absurd rfl hzu
      try exact absurd rfl hzv
      try exact absurd rfl huv.ne
    all_goals
      simp only [hpa, hpb, hpc, Prod.mk.injEq] at hz
      linarith

/-- Separating-triangle gluing step of Fáry's theorem. -/
lemma fary_theorem_sep {V : Type*} [Fintype V] [DecidableEq V]
    (T : PlaneTriangulation V)
    (x y z : V) (V_int V_ext : Finset V)
    (T_int : PlaneTriangulation V_int) (T_ext : PlaneTriangulation V_ext)
    (hx_int : T_int.a₀.1 = x) (hy_int : T_int.b₀.1 = y) (hz_int : T_int.c₀.1 = z)
    (h_face_ext : ∃ hx hy hz, (⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩) ∈ T_ext.faces)
    (ha_ext : T_ext.a₀.1 = T.a₀) (hb_ext : T_ext.b₀.1 = T.b₀) (hc_ext : T_ext.c₀.1 = T.c₀)
    (h_union : V_int ∪ V_ext = Finset.univ) (h_inter : V_int ∩ V_ext = {x, y, z})
    (h_edges : ∀ u v : V, T.G.Adj u v →
      (∃ hu hv, T_int.G.Adj ⟨u, hu⟩ ⟨v, hv⟩) ∨
      (∃ hu hv, T_ext.G.Adj ⟨u, hu⟩ ⟨v, hv⟩))
    (h_faces : ∀ f ∈ T.faces,
      (∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T_int.faces) ∨
      (({f.1, f.2.1, f.2.2} : Finset V) ≠ {x, y, z} ∧
        ∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T_ext.faces))
    (pos_int : V_int → ℝ × ℝ) (h_draw_int : IsPlaneDrawing T_int.G T_int.a₀ T_int.b₀ T_int.c₀ T_int.faces pos_int)
    (pos_ext : V_ext → ℝ × ℝ) (h_draw_ext : IsPlaneDrawing T_ext.G T_ext.a₀ T_ext.b₀ T_ext.c₀ T_ext.faces pos_ext) :
    ∃ pos : V → ℝ × ℝ, IsPlaneDrawing T.G T.a₀ T.b₀ T.c₀ T.faces pos := by
  obtain ⟨hxE, hyE, hzE, h_xyz_face⟩ := h_face_ext
  have hxI : x ∈ V_int := by
    have : x ∈ V_int ∩ V_ext := h_inter ▸ (by simp)
    exact (Finset.mem_inter.mp this).1
  have hyI : y ∈ V_int := by
    have : y ∈ V_int ∩ V_ext := h_inter ▸ (by simp)
    exact (Finset.mem_inter.mp this).1
  have hzI : z ∈ V_int := by
    have : z ∈ V_int ∩ V_ext := h_inter ▸ (by simp)
    exact (Finset.mem_inter.mp this).1
  have h_or_int : 0 < orient (pos_int ⟨x, hxI⟩) (pos_int ⟨y, hyI⟩) (pos_int ⟨z, hzI⟩) := by
    have ha : (⟨x, hxI⟩ : V_int) = T_int.a₀ := Subtype.ext hx_int.symm
    have hb : (⟨y, hyI⟩ : V_int) = T_int.b₀ := Subtype.ext hy_int.symm
    have hc : (⟨z, hzI⟩ : V_int) = T_int.c₀ := Subtype.ext hz_int.symm
    rw [ha, hb, hc]; exact h_draw_int.outer_orient
  have h_or_ext : 0 < orient (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) :=
    h_draw_ext.pos_orient _ h_xyz_face
  obtain ⟨M₁₁, M₁₂, M₂₁, M₂₂, tx, ty, hdet, hAx, hAy, hAz⟩ :=
    exists_affine_map_triangle h_or_int h_or_ext
  let A : ℝ × ℝ → ℝ × ℝ := fun p => (M₁₁ * p.1 + M₁₂ * p.2 + tx, M₂₁ * p.1 + M₂₂ * p.2 + ty)
  have hA_inj : Function.Injective A := by
    intro p₁ p₂ hp
    have hp1 : M₁₁ * (p₁.1 - p₂.1) + M₁₂ * (p₁.2 - p₂.2) = 0 := by
      have := (Prod.ext_iff.mp hp).1; dsimp [A] at this; linarith
    have hp2 : M₂₁ * (p₁.1 - p₂.1) + M₂₂ * (p₁.2 - p₂.2) = 0 := by
      have := (Prod.ext_iff.mp hp).2; dsimp [A] at this; linarith
    have h1 : (p₁.1 - p₂.1) * (M₁₁ * M₂₂ - M₁₂ * M₂₁) = 0 := by
      calc (p₁.1 - p₂.1) * (M₁₁ * M₂₂ - M₁₂ * M₂₁)
          = M₂₂ * (M₁₁ * (p₁.1 - p₂.1) + M₁₂ * (p₁.2 - p₂.2)) -
            M₁₂ * (M₂₁ * (p₁.1 - p₂.1) + M₂₂ * (p₁.2 - p₂.2)) := by ring
        _ = 0 := by rw [hp1, hp2]; ring
    have h2 : (p₁.2 - p₂.2) * (M₁₁ * M₂₂ - M₁₂ * M₂₁) = 0 := by
      calc (p₁.2 - p₂.2) * (M₁₁ * M₂₂ - M₁₂ * M₂₁)
          = M₁₁ * (M₂₁ * (p₁.1 - p₂.1) + M₂₂ * (p₁.2 - p₂.2)) -
            M₂₁ * (M₁₁ * (p₁.1 - p₂.1) + M₁₂ * (p₁.2 - p₂.2)) := by ring
        _ = 0 := by rw [hp1, hp2]; ring
    ext
    · linarith [(mul_eq_zero.mp h1).resolve_right hdet.ne']
    · linarith [(mul_eq_zero.mp h2).resolve_right hdet.ne']
  have hA_or : ∀ p q r, orient (A p) (A q) (A r) = (M₁₁ * M₂₂ - M₁₂ * M₂₁) * orient p q r :=
    orient_affine M₁₁ M₁₂ M₂₁ M₂₂ tx ty hdet
  let pos : V → ℝ × ℝ := fun v =>
    if hv : v ∈ V_ext then pos_ext ⟨v, hv⟩
    else A (pos_int ⟨v, by
      have : v ∈ V_int ∪ V_ext := h_union ▸ Finset.mem_univ v
      exact (Finset.mem_union.mp this).resolve_right hv⟩)
  have h_pos_int : ∀ (u : V) (hu : u ∈ V_int), pos u = A (pos_int ⟨u, hu⟩) := by
    intro u hu
    by_cases huE : u ∈ V_ext
    · have hu_inter : u ∈ ({x, y, z} : Finset V) := h_inter ▸ Finset.mem_inter.mpr ⟨hu, huE⟩
      simp only [pos, huE, ↓reduceDIte]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_inter
      rcases hu_inter with rfl | rfl | rfl
      · exact hAx.symm
      · exact hAy.symm
      · exact hAz.symm
    · simp [pos, huE]
  have h_int_open : ∀ (u : V) (hu : u ∈ V_int) (huE : u ∉ V_ext),
      InOpenTriangle (pos u) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
    intro u hu huE
    rw [h_pos_int u hu]
    have hu_not : (⟨u, hu⟩ : V_int) ∉ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int) := by
      intro hmem
      apply huE
      simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
      rcases hmem with h | h | h
      · rw [h, hx_int]; exact hxE
      · rw [h, hy_int]; exact hyE
      · rw [h, hz_int]; exact hzE
    have h_in := h_draw_int.inside_outer ⟨u, hu⟩ (by convert hu_not)
    have hax' : (⟨x, hxI⟩ : V_int) = T_int.a₀ := Subtype.ext hx_int.symm
    have hby' : (⟨y, hyI⟩ : V_int) = T_int.b₀ := Subtype.ext hy_int.symm
    have hcz' : (⟨z, hzI⟩ : V_int) = T_int.c₀ := Subtype.ext hz_int.symm
    have ha : pos_ext ⟨x, hxE⟩ = A (pos_int T_int.a₀) := by rw [← hAx, hax']
    have hb : pos_ext ⟨y, hyE⟩ = A (pos_int T_int.b₀) := by rw [← hAy, hby']
    have hc : pos_ext ⟨z, hzE⟩ = A (pos_int T_int.c₀) := by rw [← hAz, hcz']
    rw [ha, hb, hc]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA_or]; exact mul_pos hdet h_in.1
    · rw [hA_or]; exact mul_pos hdet h_in.2.1
    · rw [hA_or]; exact mul_pos hdet h_in.2.2
  have h_ext_not : ∀ (u : V) (huE : u ∈ V_ext) (huI : u ∉ ({x, y, z} : Finset V)),
      ¬ InClosedTriangle (pos u) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
    intro u huE huI
    simp only [pos, huE, ↓reduceDIte]
    apply h_draw_ext.empty_faces _ h_xyz_face ⟨u, huE⟩
    intro hmem
    apply huI
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    simpa using hmem
  have hA_seg : ∀ a b c d, OpenSegmentsDisjoint a b c d → OpenSegmentsDisjoint (A a) (A b) (A c) (A d) := by
    intro a b c d hdisj t₁ t₂ ht10 ht11 ht20 ht21 heq
    apply hdisj t₁ t₂ ht10 ht11 ht20 ht21
    apply hA_inj
    have h_aff : ∀ p q t, A (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) =
        ((A p).1 + t * ((A q).1 - (A p).1), (A p).2 + t * ((A q).2 - (A p).2)) := by
      intro p q t; ext <;> dsimp [A] <;> ring
    rw [h_aff, h_aff]
    exact heq
  have hA_on_open : ∀ z a b, OnOpenSegment (A z) (A a) (A b) → OnOpenSegment z a b := by
    intro z a b ⟨t, ht0, ht1, hz⟩
    refine ⟨t, ht0, ht1, hA_inj ?_⟩
    have h_aff : A (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2)) =
        ((A a).1 + t * ((A b).1 - (A a).1), (A a).2 + t * ((A b).2 - (A a).2)) := by
      ext <;> dsimp [A] <;> ring
    rw [h_aff]; exact hz
  have hA_in_closed : ∀ z a b c, InClosedTriangle (A z) (A a) (A b) (A c) → InClosedTriangle z a b c := by
    intro z a b c ⟨h1, h2, h3⟩
    rw [hA_or] at h1 h2 h3
    exact ⟨nonneg_of_mul_nonneg_right h1 hdet, nonneg_of_mul_nonneg_right h2 hdet,
      nonneg_of_mul_nonneg_right h3 hdet⟩
  -- Helper: any `V_ext`-edge not in `{x,y,z}` cannot enter `InClosedTriangle x y z`
  have h_ext_edge_out : ∀ (u v : V) (huE : u ∈ V_ext) (hvE : v ∈ V_ext),
      T_ext.G.Adj ⟨u, huE⟩ ⟨v, hvE⟩ →
      ¬ (u ∈ ({x, y, z} : Finset V) ∧ v ∈ ({x, y, z} : Finset V)) →
      ∀ t, 0 < t → t < 1 →
        ¬ InClosedTriangle ((pos u).1 + t * ((pos v).1 - (pos u).1),
          (pos u).2 + t * ((pos v).2 - (pos u).2))
          (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
    intro u v huE hvE hadj h_not_both t ht0 ht1
    -- Swap `u, v` if `u ∈ {x, y, z}` so the first endpoint is outside `InClosedTriangle x y z`
    have h_cases : u ∉ ({x, y, z} : Finset V) ∨ v ∉ ({x, y, z} : Finset V) := by
      by_contra h; push Not at h; exact h_not_both h
    have h_no_enter : ∀ (a b : V) (haE : a ∈ V_ext) (hbE : b ∈ V_ext),
        T_ext.G.Adj ⟨a, haE⟩ ⟨b, hbE⟩ → a ∉ ({x, y, z} : Finset V) →
        ∀ s, 0 < s → s < 1 →
          ¬ InClosedTriangle ((pos a).1 + s * ((pos b).1 - (pos a).1),
            (pos a).2 + s * ((pos b).2 - (pos a).2))
            (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
      intro a b haE hbE hab ha_out s hs0 hs1
      have h_adj_xy : T_ext.G.Adj ⟨x, hxE⟩ ⟨y, hyE⟩ := (T_ext.faces_valid _ h_xyz_face).2.2.2.1
      have h_adj_yz : T_ext.G.Adj ⟨y, hyE⟩ ⟨z, hzE⟩ := (T_ext.faces_valid _ h_xyz_face).2.2.2.2.1
      have h_adj_zx : T_ext.G.Adj ⟨z, hzE⟩ ⟨x, hxE⟩ := (T_ext.faces_valid _ h_xyz_face).2.2.2.2.2
      have hne_xy : s((⟨a, haE⟩ : V_ext), ⟨b, hbE⟩) ≠ s(⟨x, hxE⟩, ⟨y, hyE⟩) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have heq : a = x := Subtype.ext_iff.mp h1; rw [heq] at ha_out; exact ha_out (by simp)
        · have heq : a = y := Subtype.ext_iff.mp h1; rw [heq] at ha_out; exact ha_out (by simp)
      have hne_yz : s((⟨a, haE⟩ : V_ext), ⟨b, hbE⟩) ≠ s(⟨y, hyE⟩, ⟨z, hzE⟩) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have heq : a = y := Subtype.ext_iff.mp h1; rw [heq] at ha_out; exact ha_out (by simp)
        · have heq : a = z := Subtype.ext_iff.mp h1; rw [heq] at ha_out; exact ha_out (by simp)
      have hne_zx : s((⟨a, haE⟩ : V_ext), ⟨b, hbE⟩) ≠ s(⟨z, hzE⟩, ⟨x, hxE⟩) := by
        intro h; rw [Sym2.eq_iff] at h
        rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have heq : a = z := Subtype.ext_iff.mp h1; rw [heq] at ha_out; exact ha_out (by simp)
        · have heq : a = x := Subtype.ext_iff.mp h1; rw [heq] at ha_out; exact ha_out (by simp)
      have hx_ne_a : (⟨x, hxE⟩ : V_ext) ≠ ⟨a, haE⟩ := fun h =>
        ha_out (by have heq : x = a := Subtype.ext_iff.mp h; rw [← heq]; simp)
      have hy_ne_a : (⟨y, hyE⟩ : V_ext) ≠ ⟨a, haE⟩ := fun h =>
        ha_out (by have heq : y = a := Subtype.ext_iff.mp h; rw [← heq]; simp)
      have hz_ne_a : (⟨z, hzE⟩ : V_ext) ≠ ⟨a, haE⟩ := fun h =>
        ha_out (by have heq : z = a := Subtype.ext_iff.mp h; rw [← heq]; simp)
      simp only [pos, haE, hbE, ↓reduceDIte]
      apply openSegment_not_enter_triangle h_or_ext (h_draw_ext.empty_faces _ h_xyz_face ⟨a, haE⟩ (by
          intro hmem; apply ha_out
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
          simpa using hmem))
        (h_draw_ext.disj _ _ _ _ hab h_adj_xy hne_xy)
        (h_draw_ext.disj _ _ _ _ hab h_adj_yz hne_yz)
        (h_draw_ext.disj _ _ _ _ hab h_adj_zx hne_zx)
      · by_cases hxb : (⟨x, hxE⟩ : V_ext) = ⟨b, hbE⟩
        · rw [hxb]; intro ⟨r, hr0, hr1, hr⟩
          have h_eq : pos_ext ⟨b, hbE⟩ = pos_ext ⟨a, haE⟩ := by
            have h_mul1 : (1 - r) * ((pos_ext ⟨b, hbE⟩).1 - (pos_ext ⟨a, haE⟩).1) = 0 := by
              linear_combination (Prod.ext_iff.mp hr).1
            have h_mul2 : (1 - r) * ((pos_ext ⟨b, hbE⟩).2 - (pos_ext ⟨a, haE⟩).2) = 0 := by
              linear_combination (Prod.ext_iff.mp hr).2
            have h1 : (pos_ext ⟨b, hbE⟩).1 - (pos_ext ⟨a, haE⟩).1 = 0 :=
              (mul_eq_zero.mp h_mul1).resolve_left (by linarith)
            have h2 : (pos_ext ⟨b, hbE⟩).2 - (pos_ext ⟨a, haE⟩).2 = 0 :=
              (mul_eq_zero.mp h_mul2).resolve_left (by linarith)
            ext <;> linarith
          exact hab.ne (h_draw_ext.inj h_eq).symm
        · exact h_draw_ext.no_vertex_on_edge _ _ _ hab hx_ne_a hxb
      · by_cases hyb : (⟨y, hyE⟩ : V_ext) = ⟨b, hbE⟩
        · rw [hyb]; intro ⟨r, hr0, hr1, hr⟩
          have h_eq : pos_ext ⟨b, hbE⟩ = pos_ext ⟨a, haE⟩ := by
            have h_mul1 : (1 - r) * ((pos_ext ⟨b, hbE⟩).1 - (pos_ext ⟨a, haE⟩).1) = 0 := by
              linear_combination (Prod.ext_iff.mp hr).1
            have h_mul2 : (1 - r) * ((pos_ext ⟨b, hbE⟩).2 - (pos_ext ⟨a, haE⟩).2) = 0 := by
              linear_combination (Prod.ext_iff.mp hr).2
            have h1 : (pos_ext ⟨b, hbE⟩).1 - (pos_ext ⟨a, haE⟩).1 = 0 :=
              (mul_eq_zero.mp h_mul1).resolve_left (by linarith)
            have h2 : (pos_ext ⟨b, hbE⟩).2 - (pos_ext ⟨a, haE⟩).2 = 0 :=
              (mul_eq_zero.mp h_mul2).resolve_left (by linarith)
            ext <;> linarith
          exact hab.ne (h_draw_ext.inj h_eq).symm
        · exact h_draw_ext.no_vertex_on_edge _ _ _ hab hy_ne_a hyb
      · by_cases hzb : (⟨z, hzE⟩ : V_ext) = ⟨b, hbE⟩
        · rw [hzb]; intro ⟨r, hr0, hr1, hr⟩
          have h_eq : pos_ext ⟨b, hbE⟩ = pos_ext ⟨a, haE⟩ := by
            have h_mul1 : (1 - r) * ((pos_ext ⟨b, hbE⟩).1 - (pos_ext ⟨a, haE⟩).1) = 0 := by
              linear_combination (Prod.ext_iff.mp hr).1
            have h_mul2 : (1 - r) * ((pos_ext ⟨b, hbE⟩).2 - (pos_ext ⟨a, haE⟩).2) = 0 := by
              linear_combination (Prod.ext_iff.mp hr).2
            have h1 : (pos_ext ⟨b, hbE⟩).1 - (pos_ext ⟨a, haE⟩).1 = 0 :=
              (mul_eq_zero.mp h_mul1).resolve_left (by linarith)
            have h2 : (pos_ext ⟨b, hbE⟩).2 - (pos_ext ⟨a, haE⟩).2 = 0 :=
              (mul_eq_zero.mp h_mul2).resolve_left (by linarith)
            ext <;> linarith
          exact hab.ne (h_draw_ext.inj h_eq).symm
        · exact h_draw_ext.no_vertex_on_edge _ _ _ hab hz_ne_a hzb
      · exact hs0
      · exact hs1
    rcases h_cases with hu_out | hv_out
    · exact h_no_enter u v huE hvE hadj hu_out t ht0 ht1
    · have h_swap : ((pos u).1 + t * ((pos v).1 - (pos u).1),
          (pos u).2 + t * ((pos v).2 - (pos u).2)) =
          ((pos v).1 + (1 - t) * ((pos u).1 - (pos v).1),
          (pos v).2 + (1 - t) * ((pos u).2 - (pos v).2)) := by ext <;> ring
      rw [h_swap]
      exact h_no_enter v u hvE huE hadj.symm hv_out (1 - t) (by linarith) (by linarith)
  refine ⟨pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `inj`
    intro u v huv
    by_cases huE : u ∈ V_ext <;> by_cases hvE : v ∈ V_ext
    · simp only [pos, huE, hvE, ↓reduceDIte] at huv
      exact Subtype.ext_iff.mp (h_draw_ext.inj huv)
    · exfalso
      have hvI : v ∈ V_int := ((Finset.mem_union.mp (h_union ▸ Finset.mem_univ v)).resolve_right hvE)
      have hv_in := h_int_open v hvI hvE
      have hu_out : u ∉ ({x, y, z} : Finset V) := by
        intro hmem
        have h_in_xyz : InClosedTriangle (pos u) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) → False := by
          intro _; exact False.elim (by
            rw [← huv] at hv_in
            simp only [pos, huE, ↓reduceDIte] at hv_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · have := hv_in.1; simp [orient] at this
            · have := hv_in.2.1; simp [orient] at this
            · have := hv_in.2.2; simp [orient] at this)
        exact h_in_xyz ⟨le_of_lt (huv ▸ hv_in.1), le_of_lt (huv ▸ hv_in.2.1), le_of_lt (huv ▸ hv_in.2.2)⟩
      exact h_ext_not u huE hu_out ⟨le_of_lt (huv ▸ hv_in.1), le_of_lt (huv ▸ hv_in.2.1), le_of_lt (huv ▸ hv_in.2.2)⟩
    · exfalso
      have huI : u ∈ V_int := ((Finset.mem_union.mp (h_union ▸ Finset.mem_univ u)).resolve_right huE)
      have hu_in := h_int_open u huI huE
      have hv_out : v ∉ ({x, y, z} : Finset V) := by
        intro hmem
        rw [huv] at hu_in
        simp only [pos, hvE, ↓reduceDIte] at hu_in
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl
        · have := hu_in.1; simp [orient] at this
        · have := hu_in.2.1; simp [orient] at this
        · have := hu_in.2.2; simp [orient] at this
      exact h_ext_not v hvE hv_out ⟨le_of_lt (huv ▸ hu_in.1), le_of_lt (huv ▸ hu_in.2.1), le_of_lt (huv ▸ hu_in.2.2)⟩
    · have huI : u ∈ V_int := ((Finset.mem_union.mp (h_union ▸ Finset.mem_univ u)).resolve_right huE)
      have hvI : v ∈ V_int := ((Finset.mem_union.mp (h_union ▸ Finset.mem_univ v)).resolve_right hvE)
      rw [h_pos_int u huI, h_pos_int v hvI] at huv
      exact Subtype.ext_iff.mp (h_draw_int.inj (hA_inj huv))
  · -- `disj`
    intro u₁ v₁ u₂ v₂ h12 h34 hne
    rcases h_edges u₁ v₁ h12 with ⟨h1I, h2I, h_int1⟩ | ⟨h1E, h2E, h_ext1⟩ <;>
      rcases h_edges u₂ v₂ h34 with ⟨h3I, h4I, h_int2⟩ | ⟨h3E, h4E, h_ext2⟩
    · rw [h_pos_int u₁ h1I, h_pos_int v₁ h2I, h_pos_int u₂ h3I, h_pos_int v₂ h4I]
      exact hA_seg _ _ _ _ (h_draw_int.disj _ _ _ _ h_int1 h_int2 (by
        intro h; apply hne; rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩
        · right; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩))
    · by_cases h_both : u₂ ∈ ({x, y, z} : Finset V) ∧ v₂ ∈ ({x, y, z} : Finset V)
      · have h3I' : u₂ ∈ V_int := (Finset.mem_inter.mp (h_inter ▸ h_both.1)).1
        have h4I' : v₂ ∈ V_int := (Finset.mem_inter.mp (h_inter ▸ h_both.2)).1
        have h_int2' : T_int.G.Adj ⟨u₂, h3I'⟩ ⟨v₂, h4I'⟩ := by
          rcases (by simpa using h_both.1 : u₂ = x ∨ u₂ = y ∨ u₂ = z) with hux | huy | huz <;>
            rcases (by simpa using h_both.2 : v₂ = x ∨ v₂ = y ∨ v₂ = z) with hvx | hvy | hvz
          · exact absurd (Subtype.ext (hux.trans hvx.symm)) h_ext2.ne
          · have ha : (⟨u₂, h3I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hux.trans hx_int.symm)
            have hb : (⟨v₂, h4I'⟩ : V_int) = T_int.b₀ := Subtype.ext (hvy.trans hy_int.symm)
            rw [ha, hb]; exact T_int.hadj_ab
          · have ha : (⟨u₂, h3I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hux.trans hx_int.symm)
            have hc : (⟨v₂, h4I'⟩ : V_int) = T_int.c₀ := Subtype.ext (hvz.trans hz_int.symm)
            rw [ha, hc]; exact T_int.hadj_ca.symm
          · have ha : (⟨v₂, h4I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hvx.trans hx_int.symm)
            have hb : (⟨u₂, h3I'⟩ : V_int) = T_int.b₀ := Subtype.ext (huy.trans hy_int.symm)
            rw [hb, ha]; exact T_int.hadj_ab.symm
          · exact absurd (Subtype.ext (huy.trans hvy.symm)) h_ext2.ne
          · have hb : (⟨u₂, h3I'⟩ : V_int) = T_int.b₀ := Subtype.ext (huy.trans hy_int.symm)
            have hc : (⟨v₂, h4I'⟩ : V_int) = T_int.c₀ := Subtype.ext (hvz.trans hz_int.symm)
            rw [hb, hc]; exact T_int.hadj_bc
          · have ha : (⟨v₂, h4I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hvx.trans hx_int.symm)
            have hc : (⟨u₂, h3I'⟩ : V_int) = T_int.c₀ := Subtype.ext (huz.trans hz_int.symm)
            rw [hc, ha]; exact T_int.hadj_ca
          · have hb : (⟨v₂, h4I'⟩ : V_int) = T_int.b₀ := Subtype.ext (hvy.trans hy_int.symm)
            have hc : (⟨u₂, h3I'⟩ : V_int) = T_int.c₀ := Subtype.ext (huz.trans hz_int.symm)
            rw [hc, hb]; exact T_int.hadj_bc.symm
          · exact absurd (Subtype.ext (huz.trans hvz.symm)) h_ext2.ne
        rw [h_pos_int u₁ h1I, h_pos_int v₁ h2I, h_pos_int u₂ h3I', h_pos_int v₂ h4I']
        exact hA_seg _ _ _ _ (h_draw_int.disj _ _ _ _ h_int1 h_int2' (by
          intro h; apply hne; rw [Sym2.eq_iff] at h ⊢
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩
          · right; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩))
      · intro t₁ t₂ ht10 ht11 ht20 ht21 heq
        have h_in_tri : InClosedTriangle ((pos u₁).1 + t₁ * ((pos v₁).1 - (pos u₁).1),
            (pos u₁).2 + t₁ * ((pos v₁).2 - (pos u₁).2))
            (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          rw [h_pos_int u₁ h1I, h_pos_int v₁ h2I]
          have h_cl := fun (w : V_int) => h_draw_int.inside_outer w
          have h_c1 : InClosedTriangle (pos_int ⟨u₁, h1I⟩) (pos_int T_int.a₀) (pos_int T_int.b₀) (pos_int T_int.c₀) := by
            by_cases hmem : (⟨u₁, h1I⟩ : V_int) ∈ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h <;> rw [h]
              · exact ⟨by simp [orient], le_of_lt h_draw_int.outer_orient, by simp [orient]⟩
              · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_int.outer_orient)⟩
              · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_int.outer_orient), by simp [orient], by simp [orient]⟩
            · have hi := h_draw_int.inside_outer _ (by convert hmem)
              exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
          have h_c2 : InClosedTriangle (pos_int ⟨v₁, h2I⟩) (pos_int T_int.a₀) (pos_int T_int.b₀) (pos_int T_int.c₀) := by
            by_cases hmem : (⟨v₁, h2I⟩ : V_int) ∈ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h <;> rw [h]
              · exact ⟨by simp [orient], le_of_lt h_draw_int.outer_orient, by simp [orient]⟩
              · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_int.outer_orient)⟩
              · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_int.outer_orient), by simp [orient], by simp [orient]⟩
            · have hi := h_draw_int.inside_outer _ (by convert hmem)
              exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
          have hax' : (⟨x, hxI⟩ : V_int) = T_int.a₀ := Subtype.ext hx_int.symm
          have hby' : (⟨y, hyI⟩ : V_int) = T_int.b₀ := Subtype.ext hy_int.symm
          have hcz' : (⟨z, hzI⟩ : V_int) = T_int.c₀ := Subtype.ext hz_int.symm
          have ha : pos_ext ⟨x, hxE⟩ = A (pos_int T_int.a₀) := by rw [← hAx, hax']
          have hb : pos_ext ⟨y, hyE⟩ = A (pos_int T_int.b₀) := by rw [← hAy, hby']
          have hc : pos_ext ⟨z, hzE⟩ = A (pos_int T_int.c₀) := by rw [← hAz, hcz']
          rw [ha, hb, hc]
          have h_aff : ((A (pos_int ⟨u₁, h1I⟩)).1 + t₁ * ((A (pos_int ⟨v₁, h2I⟩)).1 - (A (pos_int ⟨u₁, h1I⟩)).1),
              (A (pos_int ⟨u₁, h1I⟩)).2 + t₁ * ((A (pos_int ⟨v₁, h2I⟩)).2 - (A (pos_int ⟨u₁, h1I⟩)).2)) =
              A ((pos_int ⟨u₁, h1I⟩).1 + t₁ * ((pos_int ⟨v₁, h2I⟩).1 - (pos_int ⟨u₁, h1I⟩).1),
                (pos_int ⟨u₁, h1I⟩).2 + t₁ * ((pos_int ⟨v₁, h2I⟩).2 - (pos_int ⟨u₁, h1I⟩).2)) := by
            ext <;> dsimp [A] <;> ring
          rw [h_aff]
          refine ⟨?_, ?_, ?_⟩ <;> rw [hA_or] <;> apply mul_nonneg (le_of_lt hdet) <;>
            rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) h_c1.1) (mul_nonneg (by linarith) h_c2.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_c1.2.1) (mul_nonneg (by linarith) h_c2.2.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_c1.2.2) (mul_nonneg (by linarith) h_c2.2.2)
        rw [heq] at h_in_tri
        exact h_ext_edge_out u₂ v₂ h3E h4E h_ext2 h_both t₂ ht20 ht21 h_in_tri
    · apply openSegmentsDisjoint_symm
      by_cases h_both : u₁ ∈ ({x, y, z} : Finset V) ∧ v₁ ∈ ({x, y, z} : Finset V)
      · have h1I' : u₁ ∈ V_int := (Finset.mem_inter.mp (h_inter ▸ h_both.1)).1
        have h2I' : v₁ ∈ V_int := (Finset.mem_inter.mp (h_inter ▸ h_both.2)).1
        have h_int1' : T_int.G.Adj ⟨u₁, h1I'⟩ ⟨v₁, h2I'⟩ := by
          rcases (by simpa using h_both.1 : u₁ = x ∨ u₁ = y ∨ u₁ = z) with hux | huy | huz <;>
            rcases (by simpa using h_both.2 : v₁ = x ∨ v₁ = y ∨ v₁ = z) with hvx | hvy | hvz
          · exact absurd (Subtype.ext (hux.trans hvx.symm)) h_ext1.ne
          · have ha : (⟨u₁, h1I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hux.trans hx_int.symm)
            have hb : (⟨v₁, h2I'⟩ : V_int) = T_int.b₀ := Subtype.ext (hvy.trans hy_int.symm)
            rw [ha, hb]; exact T_int.hadj_ab
          · have ha : (⟨u₁, h1I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hux.trans hx_int.symm)
            have hc : (⟨v₁, h2I'⟩ : V_int) = T_int.c₀ := Subtype.ext (hvz.trans hz_int.symm)
            rw [ha, hc]; exact T_int.hadj_ca.symm
          · have ha : (⟨v₁, h2I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hvx.trans hx_int.symm)
            have hb : (⟨u₁, h1I'⟩ : V_int) = T_int.b₀ := Subtype.ext (huy.trans hy_int.symm)
            rw [hb, ha]; exact T_int.hadj_ab.symm
          · exact absurd (Subtype.ext (huy.trans hvy.symm)) h_ext1.ne
          · have hb : (⟨u₁, h1I'⟩ : V_int) = T_int.b₀ := Subtype.ext (huy.trans hy_int.symm)
            have hc : (⟨v₁, h2I'⟩ : V_int) = T_int.c₀ := Subtype.ext (hvz.trans hz_int.symm)
            rw [hb, hc]; exact T_int.hadj_bc
          · have ha : (⟨v₁, h2I'⟩ : V_int) = T_int.a₀ := Subtype.ext (hvx.trans hx_int.symm)
            have hc : (⟨u₁, h1I'⟩ : V_int) = T_int.c₀ := Subtype.ext (huz.trans hz_int.symm)
            rw [hc, ha]; exact T_int.hadj_ca
          · have hb : (⟨v₁, h2I'⟩ : V_int) = T_int.b₀ := Subtype.ext (hvy.trans hy_int.symm)
            have hc : (⟨u₁, h1I'⟩ : V_int) = T_int.c₀ := Subtype.ext (huz.trans hz_int.symm)
            rw [hc, hb]; exact T_int.hadj_bc.symm
          · exact absurd (Subtype.ext (huz.trans hvz.symm)) h_ext1.ne
        rw [h_pos_int u₂ h3I, h_pos_int v₂ h4I, h_pos_int u₁ h1I', h_pos_int v₁ h2I']
        exact hA_seg _ _ _ _ (h_draw_int.disj _ _ _ _ h_int2 h_int1' (by
          intro h; apply hne.symm; rw [Sym2.eq_iff] at h ⊢
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩
          · right; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩))
      · intro t₂ t₁ ht20 ht21 ht10 ht11 heq
        have h_in_tri : InClosedTriangle ((pos u₂).1 + t₂ * ((pos v₂).1 - (pos u₂).1),
            (pos u₂).2 + t₂ * ((pos v₂).2 - (pos u₂).2))
            (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          rw [h_pos_int u₂ h3I, h_pos_int v₂ h4I]
          have h_c1 : InClosedTriangle (pos_int ⟨u₂, h3I⟩) (pos_int T_int.a₀) (pos_int T_int.b₀) (pos_int T_int.c₀) := by
            by_cases hmem : (⟨u₂, h3I⟩ : V_int) ∈ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h <;> rw [h]
              · exact ⟨by simp [orient], le_of_lt h_draw_int.outer_orient, by simp [orient]⟩
              · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_int.outer_orient)⟩
              · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_int.outer_orient), by simp [orient], by simp [orient]⟩
            · have hi := h_draw_int.inside_outer _ (by convert hmem)
              exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
          have h_c2 : InClosedTriangle (pos_int ⟨v₂, h4I⟩) (pos_int T_int.a₀) (pos_int T_int.b₀) (pos_int T_int.c₀) := by
            by_cases hmem : (⟨v₂, h4I⟩ : V_int) ∈ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with h | h | h <;> rw [h]
              · exact ⟨by simp [orient], le_of_lt h_draw_int.outer_orient, by simp [orient]⟩
              · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_int.outer_orient)⟩
              · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_int.outer_orient), by simp [orient], by simp [orient]⟩
            · have hi := h_draw_int.inside_outer _ (by convert hmem)
              exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
          have hax' : (⟨x, hxI⟩ : V_int) = T_int.a₀ := Subtype.ext hx_int.symm
          have hby' : (⟨y, hyI⟩ : V_int) = T_int.b₀ := Subtype.ext hy_int.symm
          have hcz' : (⟨z, hzI⟩ : V_int) = T_int.c₀ := Subtype.ext hz_int.symm
          have ha : pos_ext ⟨x, hxE⟩ = A (pos_int T_int.a₀) := by rw [← hAx, hax']
          have hb : pos_ext ⟨y, hyE⟩ = A (pos_int T_int.b₀) := by rw [← hAy, hby']
          have hc : pos_ext ⟨z, hzE⟩ = A (pos_int T_int.c₀) := by rw [← hAz, hcz']
          rw [ha, hb, hc]
          have h_aff : ((A (pos_int ⟨u₂, h3I⟩)).1 + t₂ * ((A (pos_int ⟨v₂, h4I⟩)).1 - (A (pos_int ⟨u₂, h3I⟩)).1),
              (A (pos_int ⟨u₂, h3I⟩)).2 + t₂ * ((A (pos_int ⟨v₂, h4I⟩)).2 - (A (pos_int ⟨u₂, h3I⟩)).2)) =
              A ((pos_int ⟨u₂, h3I⟩).1 + t₂ * ((pos_int ⟨v₂, h4I⟩).1 - (pos_int ⟨u₂, h3I⟩).1),
                (pos_int ⟨u₂, h3I⟩).2 + t₂ * ((pos_int ⟨v₂, h4I⟩).2 - (pos_int ⟨u₂, h3I⟩).2)) := by
            ext <;> dsimp [A] <;> ring
          rw [h_aff]
          refine ⟨?_, ?_, ?_⟩ <;> rw [hA_or] <;> apply mul_nonneg (le_of_lt hdet) <;>
            rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) h_c1.1) (mul_nonneg (by linarith) h_c2.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_c1.2.1) (mul_nonneg (by linarith) h_c2.2.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_c1.2.2) (mul_nonneg (by linarith) h_c2.2.2)
        rw [heq] at h_in_tri
        exact h_ext_edge_out u₁ v₁ h1E h2E h_ext1 h_both t₁ ht10 ht11 h_in_tri
    · simp only [pos, h1E, h2E, h3E, h4E, ↓reduceDIte]
      exact h_draw_ext.disj _ _ _ _ h_ext1 h_ext2 (by
        intro h; apply hne; rw [Sym2.eq_iff] at h ⊢
        rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · left; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩
        · right; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩)
  · -- `pos_orient`
    intro f hf
    rcases h_faces f hf with ⟨h1, h2, h3, hfI⟩ | ⟨_, h1, h2, h3, hfE⟩
    · rw [h_pos_int f.1 h1, h_pos_int f.2.1 h2, h_pos_int f.2.2 h3, hA_or]
      exact mul_pos hdet (h_draw_int.pos_orient _ hfI)
    · simp only [pos, h1, h2, h3, ↓reduceDIte]
      exact h_draw_ext.pos_orient _ hfE
  · -- `empty_faces`
    intro f hf w hw h_in
    have h_int_closed_xyz : ∀ (u : V) (hu : u ∈ V_int),
        InClosedTriangle (A (pos_int ⟨u, hu⟩)) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
      intro u hu
      have h_c1 : InClosedTriangle (pos_int ⟨u, hu⟩) (pos_int T_int.a₀) (pos_int T_int.b₀) (pos_int T_int.c₀) := by
        by_cases hmem : (⟨u, hu⟩ : V_int) ∈ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h <;> rw [h]
          · exact ⟨by simp [orient], le_of_lt h_draw_int.outer_orient, by simp [orient]⟩
          · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_int.outer_orient)⟩
          · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_int.outer_orient), by simp [orient], by simp [orient]⟩
        · have hi := h_draw_int.inside_outer _ (by convert hmem)
          exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
      have hax' : (⟨x, hxI⟩ : V_int) = T_int.a₀ := Subtype.ext hx_int.symm
      have hby' : (⟨y, hyI⟩ : V_int) = T_int.b₀ := Subtype.ext hy_int.symm
      have hcz' : (⟨z, hzI⟩ : V_int) = T_int.c₀ := Subtype.ext hz_int.symm
      have ha : pos_ext ⟨x, hxE⟩ = A (pos_int T_int.a₀) := by rw [← hAx, hax']
      have hb : pos_ext ⟨y, hyE⟩ = A (pos_int T_int.b₀) := by rw [← hAy, hby']
      have hc : pos_ext ⟨z, hzE⟩ = A (pos_int T_int.c₀) := by rw [← hAz, hcz']
      rw [ha, hb, hc]
      refine ⟨?_, ?_, ?_⟩ <;> rw [hA_or] <;> apply mul_nonneg (le_of_lt hdet)
      · exact h_c1.1
      · exact h_c1.2.1
      · exact h_c1.2.2
    rcases h_faces f hf with ⟨h1, h2, h3, hfI⟩ | ⟨hne_xyz, h1, h2, h3, hfE⟩
    · rw [h_pos_int f.1 h1, h_pos_int f.2.1 h2, h_pos_int f.2.2 h3] at h_in
      by_cases hwI : w ∈ V_int
      · rw [h_pos_int w hwI] at h_in
        exact h_draw_int.empty_faces _ hfI ⟨w, hwI⟩ (by
          intro hmem; apply hw
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
          simpa using hmem) (hA_in_closed _ _ _ _ h_in)
      · have hwE : w ∈ V_ext := (Finset.mem_union.mp (h_union ▸ Finset.mem_univ w)).resolve_left hwI
        have hw_not_xyz : w ∉ ({x, y, z} : Finset V) := fun h => hwI (Finset.mem_inter.mp (h_inter ▸ h)).1
        have h_w_not : ¬ InClosedTriangle (pos w) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          simp only [pos, hwE, ↓reduceDIte]
          exact h_draw_ext.empty_faces _ h_xyz_face ⟨w, hwE⟩ (by
            intro hmem; apply hw_not_xyz
            simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
            simpa using hmem)
        have hf_or : 0 < orient (A (pos_int ⟨f.1, h1⟩)) (A (pos_int ⟨f.2.1, h2⟩)) (A (pos_int ⟨f.2.2, h3⟩)) := by
          rw [hA_or]; exact mul_pos hdet (h_draw_int.pos_orient _ hfI)
        exact h_w_not (inClosedTriangle_mono hf_or
          (h_int_closed_xyz f.1 h1) (h_int_closed_xyz f.2.1 h2) (h_int_closed_xyz f.2.2 h3) h_in)
    · simp only [pos, h1, h2, h3, ↓reduceDIte] at h_in
      by_cases hwE : w ∈ V_ext
      · simp only [hwE, ↓reduceDIte] at h_in
        exact h_draw_ext.empty_faces _ hfE ⟨w, hwE⟩ (by
          intro hmem; apply hw
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
          convert hmem; simp) h_in
      · have hwI : w ∈ V_int := (Finset.mem_union.mp (h_union ▸ Finset.mem_univ w)).resolve_right hwE
        have hw_open_xyz : InOpenTriangle (pos w) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) :=
          h_int_open w hwI hwE
        have hf_or : 0 < orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) :=
          h_draw_ext.pos_orient _ hfE
        have h_f_ne12 : f.1 ≠ f.2.1 := fun h => by
          have h_eq : (⟨f.1, h1⟩ : V_ext) = ⟨f.2.1, h2⟩ := Subtype.ext h
          rw [h_eq] at hf_or
          have h0 : orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) = 0 := by simp [orient]
          linarith
        have h_f_ne23 : f.2.1 ≠ f.2.2 := fun h => by
          have h_eq : (⟨f.2.1, h2⟩ : V_ext) = ⟨f.2.2, h3⟩ := Subtype.ext h
          rw [h_eq] at hf_or
          have h0 : orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.2.2, h3⟩) = 0 := by simp [orient]; ring
          linarith
        have h_f_ne31 : f.2.2 ≠ f.1 := fun h => by
          have h_eq : (⟨f.2.2, h3⟩ : V_ext) = ⟨f.1, h1⟩ := Subtype.ext h
          rw [h_eq] at hf_or
          have h0 : orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.1, h1⟩) = 0 := by simp [orient]
          linarith
        -- `w` cannot lie on a vertex or open edge of `f`
        have h_not_vtx : ∀ u : V, ∀ hu : u ∈ V_ext, u ∈ ({f.1, f.2.1, f.2.2} : Finset V) →
            pos w ≠ pos_ext ⟨u, hu⟩ := by
          intro u hu _ h_eq
          by_cases hu_xyz : u ∈ ({x, y, z} : Finset V)
          · rw [h_eq] at hw_open_xyz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_xyz
            rcases hu_xyz with hux | huy | huz
            · have : (⟨u, hu⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hux
              rw [this] at hw_open_xyz
              have : orient (pos_ext ⟨x, hxE⟩) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) = 0 := by simp [orient]
              linarith [hw_open_xyz.1]
            · have : (⟨u, hu⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext huy
              rw [this] at hw_open_xyz
              have : orient (pos_ext ⟨y, hyE⟩) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) = 0 := by simp [orient]
              linarith [hw_open_xyz.1]
            · have : (⟨u, hu⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext huz
              rw [this] at hw_open_xyz
              have : orient (pos_ext ⟨z, hzE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) = 0 := by simp [orient]
              linarith [hw_open_xyz.2.1]
          · have h_out := h_draw_ext.empty_faces _ h_xyz_face ⟨u, hu⟩ (by
              intro hmem; apply hu_xyz
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
              simpa using hmem)
            rw [← h_eq] at h_out
            exact h_out ⟨le_of_lt hw_open_xyz.1, le_of_lt hw_open_xyz.2.1, le_of_lt hw_open_xyz.2.2⟩
        have h_not_edge : ∀ u₁ u₂ : V, ∀ hu₁ : u₁ ∈ V_ext, ∀ hu₂ : u₂ ∈ V_ext,
            T_ext.G.Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ →
            ¬ OnOpenSegment (pos w) (pos_ext ⟨u₁, hu₁⟩) (pos_ext ⟨u₂, hu₂⟩) := by
          intro u₁ u₂ hu₁ hu₂ hadj hseg
          by_cases hboth : u₁ ∈ ({x, y, z} : Finset V) ∧ u₂ ∈ ({x, y, z} : Finset V)
          · have h_or0 : orient (pos w) (pos_ext ⟨u₁, hu₁⟩) (pos_ext ⟨u₂, hu₂⟩) = 0 := by
              rcases hseg with ⟨t, _, _, ht⟩; rw [ht]; simp only [orient]; ring
            rcases (by simpa using hboth.1 : u₁ = x ∨ u₁ = y ∨ u₁ = z) with hu1x | hu1y | hu1z <;>
              rcases (by simpa using hboth.2 : u₂ = x ∨ u₂ = y ∨ u₂ = z) with hu2x | hu2y | hu2z
            · exact absurd (Subtype.ext (hu1x.trans hu2x.symm)) hadj.ne
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu1x
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu2y
              rw [h1, h2] at h_or0; linarith [hw_open_xyz.1]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu1x
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu2z
              rw [h1, h2, orient_swap] at h_or0; linarith [hw_open_xyz.2.2]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu1y
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu2x
              rw [h1, h2, orient_swap] at h_or0; linarith [hw_open_xyz.1]
            · exact absurd (Subtype.ext (hu1y.trans hu2y.symm)) hadj.ne
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu1y
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu2z
              rw [h1, h2] at h_or0; linarith [hw_open_xyz.2.1]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu1z
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu2x
              rw [h1, h2] at h_or0; linarith [hw_open_xyz.2.2]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu1z
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu2y
              rw [h1, h2, orient_swap] at h_or0; linarith [hw_open_xyz.2.1]
            · exact absurd (Subtype.ext (hu1z.trans hu2z.symm)) hadj.ne
          · rcases hseg with ⟨t, ht0, ht1, ht⟩
            have h_in_cl : InClosedTriangle ((pos u₁).1 + t * ((pos u₂).1 - (pos u₁).1),
                (pos u₁).2 + t * ((pos u₂).2 - (pos u₁).2))
                (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
              simp only [pos, hu₁, hu₂, ↓reduceDIte]
              rw [← ht]
              exact ⟨le_of_lt hw_open_xyz.1, le_of_lt hw_open_xyz.2.1, le_of_lt hw_open_xyz.2.2⟩
            exact h_ext_edge_out u₁ u₂ hu₁ hu₂ hadj hboth t ht0 ht1 h_in_cl
        have hw_open_f : InOpenTriangle (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) := by
          refine ⟨lt_of_le_of_ne h_in.1 ?_, lt_of_le_of_ne h_in.2.1 ?_, lt_of_le_of_ne h_in.2.2 ?_⟩
          · intro h0; have h0' := h0.symm
            have h_sum : orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) +
                orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) =
                orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) := by
              have : orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) +
                  orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) +
                  orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) =
                  orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) := by
                simp only [orient]; ring
              linarith
            let t' := orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) /
              orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩)
            have ht'0 : 0 ≤ t' := div_nonneg h_in.2.2 (le_of_lt hf_or)
            have ht'1 : t' ≤ 1 := by
              dsimp only [t']
              rw [div_le_one hf_or]
              linarith [h_in.2.1]
            have hw_eq : pos w = ((pos_ext ⟨f.1, h1⟩).1 + t' * ((pos_ext ⟨f.2.1, h2⟩).1 - (pos_ext ⟨f.1, h1⟩).1),
                (pos_ext ⟨f.1, h1⟩).2 + t' * ((pos_ext ⟨f.2.1, h2⟩).2 - (pos_ext ⟨f.1, h1⟩).2)) := by
              ext
              · have hx : ((pos w).1 - (pos_ext ⟨f.1, h1⟩).1) * orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) =
                    orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) * ((pos_ext ⟨f.2.1, h2⟩).1 - (pos_ext ⟨f.1, h1⟩).1) := by
                  have : ((pos w).1 - (pos_ext ⟨f.1, h1⟩).1) * orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) -
                      orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) * ((pos_ext ⟨f.2.1, h2⟩).1 - (pos_ext ⟨f.1, h1⟩).1) =
                      ((pos_ext ⟨f.2.2, h3⟩).1 - (pos_ext ⟨f.1, h1⟩).1) * orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) := by
                    simp only [orient]; ring
                  rw [h0', mul_zero] at this; linarith
                simp only [t']; field_simp [hf_or.ne']; linarith
              · have hy : ((pos w).2 - (pos_ext ⟨f.1, h1⟩).2) * orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) =
                    orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) * ((pos_ext ⟨f.2.1, h2⟩).2 - (pos_ext ⟨f.1, h1⟩).2) := by
                  have : ((pos w).2 - (pos_ext ⟨f.1, h1⟩).2) * orient (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) -
                      orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) * ((pos_ext ⟨f.2.1, h2⟩).2 - (pos_ext ⟨f.1, h1⟩).2) =
                      ((pos_ext ⟨f.2.2, h3⟩).2 - (pos_ext ⟨f.1, h1⟩).2) * orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) := by
                    simp only [orient]; ring
                  rw [h0', mul_zero] at this; linarith
                simp only [t']; field_simp [hf_or.ne']; linarith
            by_cases ht0 : t' = 0
            · exact h_not_vtx f.1 h1 (by simp) (by rw [hw_eq, ht0]; simp)
            · by_cases ht1 : t' = 1
              · exact h_not_vtx f.2.1 h2 (by simp) (by rw [hw_eq, ht1]; simp)
              · exact h_not_edge f.1 f.2.1 h1 h2 (T_ext.faces_valid _ hfE).2.2.2.1
                  ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0), lt_of_le_of_ne ht'1 ht1, hw_eq⟩
          · intro h0; have h0' := h0.symm
            have hf_or' : 0 < orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) := by
              rw [← orient_cyclic]; exact hf_or
            have h_sum : orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) +
                orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) =
                orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) := by
              have : orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) +
                  orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) +
                  orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) =
                  orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) := by
                simp only [orient]; ring
              linarith
            let t' := orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) /
              orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩)
            have ht'0 : 0 ≤ t' := div_nonneg h_in.1 (le_of_lt hf_or')
            have ht'1 : t' ≤ 1 := by
              dsimp only [t']
              rw [div_le_one hf_or']
              linarith [h_in.2.2]
            have hw_eq : pos w = ((pos_ext ⟨f.2.1, h2⟩).1 + t' * ((pos_ext ⟨f.2.2, h3⟩).1 - (pos_ext ⟨f.2.1, h2⟩).1),
                (pos_ext ⟨f.2.1, h2⟩).2 + t' * ((pos_ext ⟨f.2.2, h3⟩).2 - (pos_ext ⟨f.2.1, h2⟩).2)) := by
              ext
              · have hx : ((pos w).1 - (pos_ext ⟨f.2.1, h2⟩).1) * orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) =
                    orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) * ((pos_ext ⟨f.2.2, h3⟩).1 - (pos_ext ⟨f.2.1, h2⟩).1) := by
                  have : ((pos w).1 - (pos_ext ⟨f.2.1, h2⟩).1) * orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) -
                      orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) * ((pos_ext ⟨f.2.2, h3⟩).1 - (pos_ext ⟨f.2.1, h2⟩).1) =
                      ((pos_ext ⟨f.1, h1⟩).1 - (pos_ext ⟨f.2.1, h2⟩).1) * orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) := by
                    simp only [orient]; ring
                  rw [h0', mul_zero] at this; linarith
                simp only [t']; field_simp [hf_or'.ne']; linarith
              · have hy : ((pos w).2 - (pos_ext ⟨f.2.1, h2⟩).2) * orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) =
                    orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) * ((pos_ext ⟨f.2.2, h3⟩).2 - (pos_ext ⟨f.2.1, h2⟩).2) := by
                  have : ((pos w).2 - (pos_ext ⟨f.2.1, h2⟩).2) * orient (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) -
                      orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) * ((pos_ext ⟨f.2.2, h3⟩).2 - (pos_ext ⟨f.2.1, h2⟩).2) =
                      ((pos_ext ⟨f.1, h1⟩).2 - (pos_ext ⟨f.2.1, h2⟩).2) * orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) := by
                    simp only [orient]; ring
                  rw [h0', mul_zero] at this; linarith
                simp only [t']; field_simp [hf_or'.ne']; linarith
            by_cases ht0 : t' = 0
            · exact h_not_vtx f.2.1 h2 (by simp) (by rw [hw_eq, ht0]; simp)
            · by_cases ht1 : t' = 1
              · exact h_not_vtx f.2.2 h3 (by simp) (by rw [hw_eq, ht1]; simp)
              · exact h_not_edge f.2.1 f.2.2 h2 h3 (T_ext.faces_valid _ hfE).2.2.2.2.1
                  ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0), lt_of_le_of_ne ht'1 ht1, hw_eq⟩
          · intro h0; have h0' := h0.symm
            have hf_or' : 0 < orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) := by
              rw [orient_cyclic]; exact hf_or
            have h_sum : orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) +
                orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) =
                orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) := by
              have : orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) +
                  orient (pos w) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) +
                  orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) =
                  orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) := by
                simp only [orient]; ring
              linarith
            let t' := orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) /
              orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩)
            have ht'0 : 0 ≤ t' := div_nonneg h_in.2.1 (le_of_lt hf_or')
            have ht'1 : t' ≤ 1 := by
              dsimp only [t']
              rw [div_le_one hf_or']
              linarith [h_in.1]
            have hw_eq : pos w = ((pos_ext ⟨f.2.2, h3⟩).1 + t' * ((pos_ext ⟨f.1, h1⟩).1 - (pos_ext ⟨f.2.2, h3⟩).1),
                (pos_ext ⟨f.2.2, h3⟩).2 + t' * ((pos_ext ⟨f.1, h1⟩).2 - (pos_ext ⟨f.2.2, h3⟩).2)) := by
              ext
              · have hx : ((pos w).1 - (pos_ext ⟨f.2.2, h3⟩).1) * orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) =
                    orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) * ((pos_ext ⟨f.1, h1⟩).1 - (pos_ext ⟨f.2.2, h3⟩).1) := by
                  have : ((pos w).1 - (pos_ext ⟨f.2.2, h3⟩).1) * orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) -
                      orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) * ((pos_ext ⟨f.1, h1⟩).1 - (pos_ext ⟨f.2.2, h3⟩).1) =
                      ((pos_ext ⟨f.2.1, h2⟩).1 - (pos_ext ⟨f.2.2, h3⟩).1) * orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) := by
                    simp only [orient]; ring
                  rw [h0', mul_zero] at this; linarith
                simp only [t']; field_simp [hf_or'.ne']; linarith
              · have hy : ((pos w).2 - (pos_ext ⟨f.2.2, h3⟩).2) * orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) =
                    orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) * ((pos_ext ⟨f.1, h1⟩).2 - (pos_ext ⟨f.2.2, h3⟩).2) := by
                  have : ((pos w).2 - (pos_ext ⟨f.2.2, h3⟩).2) * orient (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) -
                      orient (pos w) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) * ((pos_ext ⟨f.1, h1⟩).2 - (pos_ext ⟨f.2.2, h3⟩).2) =
                      ((pos_ext ⟨f.2.1, h2⟩).2 - (pos_ext ⟨f.2.2, h3⟩).2) * orient (pos w) (pos_ext ⟨f.2.2, h3⟩) (pos_ext ⟨f.1, h1⟩) := by
                    simp only [orient]; ring
                  rw [h0', mul_zero] at this; linarith
                simp only [t']; field_simp [hf_or'.ne']; linarith
            by_cases ht0 : t' = 0
            · exact h_not_vtx f.2.2 h3 (by simp) (by rw [hw_eq, ht0]; simp)
            · by_cases ht1 : t' = 1
              · exact h_not_vtx f.1 h1 (by simp) (by rw [hw_eq, ht1]; simp)
              · exact h_not_edge f.2.2 f.1 h3 h1 (T_ext.faces_valid _ hfE).2.2.2.2.2
                  ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0), lt_of_le_of_ne ht'1 ht1, hw_eq⟩
        -- Pick a vertex `v_out ∈ {x, y, z}` not in `{f.1, f.2.1, f.2.2}`
        have h_exists_vout : ∃ v_out ∈ ({x, y, z} : Finset V), v_out ∉ ({f.1, f.2.1, f.2.2} : Finset V) := by
          by_contra h_none
          push Not at h_none
          have hsub : ({x, y, z} : Finset V) ⊆ ({f.1, f.2.1, f.2.2} : Finset V) := by
            intro u hu; exact h_none u hu
          have hx_ne_y : x ≠ y := fun h => by
            have h_eq : (⟨x, hxE⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext h
            rw [h_eq] at h_or_ext
            have h0 : orient (pos_ext ⟨y, hyE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) = 0 := by simp [orient]
            linarith
          have hy_ne_z : y ≠ z := fun h => by
            have h_eq : (⟨y, hyE⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext h
            rw [h_eq] at h_or_ext
            have h0 : orient (pos_ext ⟨x, hxE⟩) (pos_ext ⟨z, hzE⟩) (pos_ext ⟨z, hzE⟩) = 0 := by simp [orient]; ring
            linarith
          have hz_ne_x : z ≠ x := fun h => by
            have h_eq : (⟨z, hzE⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext h
            rw [h_eq] at h_or_ext
            have h0 : orient (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨x, hxE⟩) = 0 := by simp [orient]
            linarith
          have hcard1 : ({x, y, z} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hx_ne_y, hz_ne_x.symm]),
                Finset.card_insert_of_notMem (by simp [hy_ne_z]), Finset.card_singleton]
          have hcard2 : ({f.1, f.2.1, f.2.2} : Finset V).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          exact hne_xyz (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨v_out, hv_xyz, hv_not_f⟩ := h_exists_vout
        have hv_E : v_out ∈ V_ext := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_xyz
          rcases hv_xyz with hvx | hvy | hvz
          · rw [hvx]; exact hxE
          · rw [hvy]; exact hyE
          · rw [hvz]; exact hzE
        have hv_not_in : ¬ InClosedTriangle (pos_ext ⟨v_out, hv_E⟩)
            (pos_ext ⟨f.1, h1⟩) (pos_ext ⟨f.2.1, h2⟩) (pos_ext ⟨f.2.2, h3⟩) :=
          h_draw_ext.empty_faces _ hfE ⟨v_out, hv_E⟩ (by
            intro hmem; apply hv_not_f
            simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
            simpa using hmem)
        obtain ⟨t, ht0, ht1, hm_bdry⟩ := boundary_point_on_segment_of_inside_outside hf_or hw_open_f hv_not_in
        let m := ((pos w).1 + t * ((pos_ext ⟨v_out, hv_E⟩).1 - (pos w).1),
          (pos w).2 + t * ((pos_ext ⟨v_out, hv_E⟩).2 - (pos w).2))
        have hv_cl_xyz : InClosedTriangle (pos_ext ⟨v_out, hv_E⟩)
            (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_xyz
          rcases hv_xyz with hvx | hvy | hvz
          · have : (⟨v_out, hv_E⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hvx
            rw [this]; exact ⟨by simp [orient], le_of_lt h_or_ext, by simp [orient]⟩
          · have : (⟨v_out, hv_E⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hvy
            rw [this]; exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_or_ext)⟩
          · have : (⟨v_out, hv_E⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hvz
            rw [this]; exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_or_ext), by simp [orient], by simp [orient]⟩
        have hm_open_xyz : InOpenTriangle m (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          have hm_lin : ∀ a b, orient m a b = (1 - t) * orient (pos w) a b +
              t * orient (pos_ext ⟨v_out, hv_E⟩) a b := by
            intro a b; simp only [m, orient]; ring
          refine ⟨?_, ?_, ?_⟩ <;> rw [hm_lin]
          · linarith [mul_pos (by linarith : 0 < 1 - t) hw_open_xyz.1, mul_nonneg (le_of_lt ht0) hv_cl_xyz.1]
          · linarith [mul_pos (by linarith : 0 < 1 - t) hw_open_xyz.2.1, mul_nonneg (le_of_lt ht0) hv_cl_xyz.2.1]
          · linarith [mul_pos (by linarith : 0 < 1 - t) hw_open_xyz.2.2, mul_nonneg (le_of_lt ht0) hv_cl_xyz.2.2]
        have h_m_not_vtx : ∀ u : V, ∀ hu : u ∈ V_ext, m ≠ pos_ext ⟨u, hu⟩ := by
          intro u hu h_eq
          by_cases hu_xyz : u ∈ ({x, y, z} : Finset V)
          · rw [h_eq] at hm_open_xyz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu_xyz
            rcases hu_xyz with hux | huy | huz
            · have : (⟨u, hu⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hux
              rw [this] at hm_open_xyz
              have : orient (pos_ext ⟨x, hxE⟩) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) = 0 := by simp [orient]
              linarith [hm_open_xyz.1]
            · have : (⟨u, hu⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext huy
              rw [this] at hm_open_xyz
              have : orient (pos_ext ⟨y, hyE⟩) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) = 0 := by simp [orient]
              linarith [hm_open_xyz.1]
            · have : (⟨u, hu⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext huz
              rw [this] at hm_open_xyz
              have : orient (pos_ext ⟨z, hzE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) = 0 := by simp [orient]
              linarith [hm_open_xyz.2.1]
          · have h_out := h_draw_ext.empty_faces _ h_xyz_face ⟨u, hu⟩ (by
              intro hmem; apply hu_xyz
              simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
              simpa using hmem)
            rw [← h_eq] at h_out
            exact h_out ⟨le_of_lt hm_open_xyz.1, le_of_lt hm_open_xyz.2.1, le_of_lt hm_open_xyz.2.2⟩
        have h_m_not_edge : ∀ u₁ u₂ : V, ∀ hu₁ : u₁ ∈ V_ext, ∀ hu₂ : u₂ ∈ V_ext,
            T_ext.G.Adj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ →
            ¬ OnOpenSegment m (pos_ext ⟨u₁, hu₁⟩) (pos_ext ⟨u₂, hu₂⟩) := by
          intro u₁ u₂ hu₁ hu₂ hadj hseg
          by_cases hboth : u₁ ∈ ({x, y, z} : Finset V) ∧ u₂ ∈ ({x, y, z} : Finset V)
          · have h_or0 : orient m (pos_ext ⟨u₁, hu₁⟩) (pos_ext ⟨u₂, hu₂⟩) = 0 := by
              rcases hseg with ⟨s, _, _, hs⟩; rw [hs]; simp only [orient]; ring
            rcases (by simpa using hboth.1 : u₁ = x ∨ u₁ = y ∨ u₁ = z) with hu1x | hu1y | hu1z <;>
              rcases (by simpa using hboth.2 : u₂ = x ∨ u₂ = y ∨ u₂ = z) with hu2x | hu2y | hu2z
            · exact absurd (Subtype.ext (hu1x.trans hu2x.symm)) hadj.ne
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu1x
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu2y
              rw [h1, h2] at h_or0; linarith [hm_open_xyz.1]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu1x
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu2z
              rw [h1, h2, orient_swap] at h_or0; linarith [hm_open_xyz.2.2]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu1y
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu2x
              rw [h1, h2, orient_swap] at h_or0; linarith [hm_open_xyz.1]
            · exact absurd (Subtype.ext (hu1y.trans hu2y.symm)) hadj.ne
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu1y
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu2z
              rw [h1, h2] at h_or0; linarith [hm_open_xyz.2.1]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu1z
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hu2x
              rw [h1, h2] at h_or0; linarith [hm_open_xyz.2.2]
            · have h1 : (⟨u₁, hu₁⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hu1z
              have h2 : (⟨u₂, hu₂⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hu2y
              rw [h1, h2, orient_swap] at h_or0; linarith [hm_open_xyz.2.1]
            · exact absurd (Subtype.ext (hu1z.trans hu2z.symm)) hadj.ne
          · rcases hseg with ⟨s, hs0, hs1, hs⟩
            have h_in_cl : InClosedTriangle ((pos u₁).1 + s * ((pos u₂).1 - (pos u₁).1),
                (pos u₁).2 + s * ((pos u₂).2 - (pos u₁).2))
                (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
              simp only [pos, hu₁, hu₂, ↓reduceDIte]
              rw [← hs]
              exact ⟨le_of_lt hm_open_xyz.1, le_of_lt hm_open_xyz.2.1, le_of_lt hm_open_xyz.2.2⟩
            exact h_ext_edge_out u₁ u₂ hu₁ hu₂ hadj hboth s hs0 hs1 h_in_cl
        rcases hm_bdry with hmp | hmq | hmr | hseg1 | hseg2 | hseg3
        · exact h_m_not_vtx f.1 h1 hmp
        · exact h_m_not_vtx f.2.1 h2 hmq
        · exact h_m_not_vtx f.2.2 h3 hmr
        · exact h_m_not_edge f.1 f.2.1 h1 h2 (T_ext.faces_valid _ hfE).2.2.2.1 hseg1
        · exact h_m_not_edge f.2.1 f.2.2 h2 h3 (T_ext.faces_valid _ hfE).2.2.2.2.1 hseg2
        · exact h_m_not_edge f.2.2 f.1 h3 h1 (T_ext.faces_valid _ hfE).2.2.2.2.2 hseg3
  · -- `outer_orient`
    have haE : T.a₀ ∈ V_ext := ha_ext ▸ T_ext.a₀.2
    have hbE : T.b₀ ∈ V_ext := hb_ext ▸ T_ext.b₀.2
    have hcE : T.c₀ ∈ V_ext := hc_ext ▸ T_ext.c₀.2
    simp only [pos, haE, hbE, hcE, ↓reduceDIte]
    have ha' : (⟨T.a₀, haE⟩ : V_ext) = T_ext.a₀ := Subtype.ext ha_ext.symm
    have hb' : (⟨T.b₀, hbE⟩ : V_ext) = T_ext.b₀ := Subtype.ext hb_ext.symm
    have hc' : (⟨T.c₀, hcE⟩ : V_ext) = T_ext.c₀ := Subtype.ext hc_ext.symm
    rw [ha', hb', hc']; exact h_draw_ext.outer_orient
  · -- `inside_outer`
    intro w hw
    by_cases hwE : w ∈ V_ext
    · simp only [pos, hwE, ↓reduceDIte]
      have haE : T.a₀ ∈ V_ext := ha_ext ▸ T_ext.a₀.2
      have hbE : T.b₀ ∈ V_ext := hb_ext ▸ T_ext.b₀.2
      have hcE : T.c₀ ∈ V_ext := hc_ext ▸ T_ext.c₀.2
      simp only [haE, hbE, hcE, ↓reduceDIte]
      have ha' : (⟨T.a₀, haE⟩ : V_ext) = T_ext.a₀ := Subtype.ext ha_ext.symm
      have hb' : (⟨T.b₀, hbE⟩ : V_ext) = T_ext.b₀ := Subtype.ext hb_ext.symm
      have hc' : (⟨T.c₀, hcE⟩ : V_ext) = T_ext.c₀ := Subtype.ext hc_ext.symm
      rw [ha', hb', hc']
      exact h_draw_ext.inside_outer ⟨w, hwE⟩ (by
        intro hmem; apply hw
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ha_ext, hb_ext, hc_ext] at hmem
        simpa using hmem)
    · have hwI : w ∈ V_int := (Finset.mem_union.mp (h_union ▸ Finset.mem_univ w)).resolve_right hwE
      have hw_open_xyz := h_int_open w hwI hwE
      have haE : T.a₀ ∈ V_ext := ha_ext ▸ T_ext.a₀.2
      have hbE : T.b₀ ∈ V_ext := hb_ext ▸ T_ext.b₀.2
      have hcE : T.c₀ ∈ V_ext := hc_ext ▸ T_ext.c₀.2
      dsimp only [pos]
      simp only [haE, hbE, hcE, ↓reduceDIte]
      have ha' : (⟨T.a₀, haE⟩ : V_ext) = T_ext.a₀ := Subtype.ext ha_ext.symm
      have hb' : (⟨T.b₀, hbE⟩ : V_ext) = T_ext.b₀ := Subtype.ext hb_ext.symm
      have hc' : (⟨T.c₀, hcE⟩ : V_ext) = T_ext.c₀ := Subtype.ext hc_ext.symm
      rw [ha', hb', hc']
      have h_cl_outer : ∀ u : V_ext,
          InClosedTriangle (pos_ext u) (pos_ext T_ext.a₀) (pos_ext T_ext.b₀) (pos_ext T_ext.c₀) := by
        intro u
        by_cases hmem : u ∈ ({T_ext.a₀, T_ext.b₀, T_ext.c₀} : Finset V_ext)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h <;> rw [h]
          · exact ⟨by simp [orient], le_of_lt h_draw_ext.outer_orient, by simp [orient]⟩
          · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_ext.outer_orient)⟩
          · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_ext.outer_orient), by simp [orient], by simp [orient]⟩
        · have hi := h_draw_ext.inside_outer u (by convert hmem)
          exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
      exact inOpenTriangle_mono h_or_ext h_draw_ext.outer_orient
        (h_cl_outer ⟨x, hxE⟩) (h_cl_outer ⟨y, hyE⟩) (h_cl_outer ⟨z, hzE⟩) hw_open_xyz
  · -- `no_vertex_on_edge`
    intro u v w huv hwu hwv h_on
    rcases h_edges u v huv with ⟨huI, hvI, h_int⟩ | ⟨huE, hvE, h_ext⟩
    · rw [h_pos_int u huI, h_pos_int v hvI] at h_on
      by_cases hwI : w ∈ V_int
      · rw [h_pos_int w hwI] at h_on
        rcases h_on with ⟨t, ht0, ht1, ht⟩
        have h_eq_A : A (pos_int ⟨w, hwI⟩) =
            A ((pos_int ⟨u, huI⟩).1 + t * ((pos_int ⟨v, hvI⟩).1 - (pos_int ⟨u, huI⟩).1),
              (pos_int ⟨u, huI⟩).2 + t * ((pos_int ⟨v, hvI⟩).2 - (pos_int ⟨u, huI⟩).2)) := by
          rw [ht]; ext <;> dsimp [A] <;> ring
        exact h_draw_int.no_vertex_on_edge _ _ _ h_int
          (fun h => hwu (Subtype.ext_iff.mp h)) (fun h => hwv (Subtype.ext_iff.mp h))
          ⟨t, ht0, ht1, hA_inj h_eq_A⟩
      · have hwE : w ∈ V_ext := (Finset.mem_union.mp (h_union ▸ Finset.mem_univ w)).resolve_left hwI
        have hw_not_xyz : w ∉ ({x, y, z} : Finset V) := fun h => hwI (Finset.mem_inter.mp (h_inter ▸ h)).1
        have h_w_not : ¬ InClosedTriangle (pos w) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          simp only [pos, hwE, ↓reduceDIte]
          exact h_draw_ext.empty_faces _ h_xyz_face ⟨w, hwE⟩ (by
            intro hmem; apply hw_not_xyz
            simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
            simpa using hmem)
        have h_cl_int : ∀ a : V_int,
            InClosedTriangle (pos_int a) (pos_int T_int.a₀) (pos_int T_int.b₀) (pos_int T_int.c₀) := by
          intro a
          by_cases hmem : a ∈ ({T_int.a₀, T_int.b₀, T_int.c₀} : Finset V_int)
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h <;> rw [h]
            · exact ⟨by simp [orient], le_of_lt h_draw_int.outer_orient, by simp [orient]⟩
            · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw_int.outer_orient)⟩
            · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw_int.outer_orient), by simp [orient], by simp [orient]⟩
          · have hi := h_draw_int.inside_outer a (by convert hmem)
            exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
        rcases h_on with ⟨t, ht0, ht1, ht⟩
        have hax' : (⟨x, hxI⟩ : V_int) = T_int.a₀ := Subtype.ext hx_int.symm
        have hby' : (⟨y, hyI⟩ : V_int) = T_int.b₀ := Subtype.ext hy_int.symm
        have hcz' : (⟨z, hzI⟩ : V_int) = T_int.c₀ := Subtype.ext hz_int.symm
        have ha : pos_ext ⟨x, hxE⟩ = A (pos_int T_int.a₀) := by rw [← hAx, hax']
        have hb : pos_ext ⟨y, hyE⟩ = A (pos_int T_int.b₀) := by rw [← hAy, hby']
        have hc : pos_ext ⟨z, hzE⟩ = A (pos_int T_int.c₀) := by rw [← hAz, hcz']
        have h_in_tri : InClosedTriangle (pos w) (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
          simp only [pos, hwE, ↓reduceDIte] at ht ⊢
          rw [ht, ha, hb, hc]
          have h_aff : ((A (pos_int ⟨u, huI⟩)).1 + t * ((A (pos_int ⟨v, hvI⟩)).1 - (A (pos_int ⟨u, huI⟩)).1),
              (A (pos_int ⟨u, huI⟩)).2 + t * ((A (pos_int ⟨v, hvI⟩)).2 - (A (pos_int ⟨u, huI⟩)).2)) =
              A ((pos_int ⟨u, huI⟩).1 + t * ((pos_int ⟨v, hvI⟩).1 - (pos_int ⟨u, huI⟩).1),
                (pos_int ⟨u, huI⟩).2 + t * ((pos_int ⟨v, hvI⟩).2 - (pos_int ⟨u, huI⟩).2)) := by
            ext <;> dsimp [A] <;> ring
          rw [h_aff]
          refine ⟨?_, ?_, ?_⟩ <;> rw [hA_or] <;> apply mul_nonneg (le_of_lt hdet) <;>
            rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) (h_cl_int _).1) (mul_nonneg (by linarith) (h_cl_int _).1)
          · exact add_nonneg (mul_nonneg (by linarith) (h_cl_int _).2.1) (mul_nonneg (by linarith) (h_cl_int _).2.1)
          · exact add_nonneg (mul_nonneg (by linarith) (h_cl_int _).2.2) (mul_nonneg (by linarith) (h_cl_int _).2.2)
        exact h_w_not h_in_tri
    · simp only [pos, huE, hvE, ↓reduceDIte] at h_on
      by_cases hwE : w ∈ V_ext
      · simp only [hwE, ↓reduceDIte] at h_on
        exact h_draw_ext.no_vertex_on_edge _ _ _ h_ext
          (fun h => hwu (Subtype.ext_iff.mp h)) (fun h => hwv (Subtype.ext_iff.mp h)) h_on
      · have hwI : w ∈ V_int := (Finset.mem_union.mp (h_union ▸ Finset.mem_univ w)).resolve_right hwE
        have hw_open_xyz := h_int_open w hwI hwE
        by_cases hboth : u ∈ ({x, y, z} : Finset V) ∧ v ∈ ({x, y, z} : Finset V)
        · have h_or0 : orient (pos w) (pos_ext ⟨u, huE⟩) (pos_ext ⟨v, hvE⟩) = 0 := by
            rcases h_on with ⟨t, _, _, ht⟩; dsimp only [pos]; rw [ht]; simp only [orient]; ring
          rcases (by simpa using hboth.1 : u = x ∨ u = y ∨ u = z) with hux | huy | huz <;>
            rcases (by simpa using hboth.2 : v = x ∨ v = y ∨ v = z) with hvx | hvy | hvz
          · exact absurd (Subtype.ext (hux.trans hvx.symm)) h_ext.ne
          · have : (⟨u, huE⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hux
            have : (⟨v, hvE⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hvy
            simp_all only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
            linarith [hw_open_xyz.1]
          · have : (⟨u, huE⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hux
            have : (⟨v, hvE⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hvz
            simp_all only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
            rw [orient_swap] at h_or0; linarith [hw_open_xyz.2.2]
          · have : (⟨u, huE⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext huy
            have : (⟨v, hvE⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hvx
            simp_all only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
            rw [orient_swap] at h_or0; linarith [hw_open_xyz.1]
          · exact absurd (Subtype.ext (huy.trans hvy.symm)) h_ext.ne
          · have : (⟨u, huE⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext huy
            have : (⟨v, hvE⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext hvz
            simp_all only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
            linarith [hw_open_xyz.2.1]
          · have : (⟨u, huE⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext huz
            have : (⟨v, hvE⟩ : V_ext) = ⟨x, hxE⟩ := Subtype.ext hvx
            simp_all only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
            linarith [hw_open_xyz.2.2]
          · have : (⟨u, huE⟩ : V_ext) = ⟨z, hzE⟩ := Subtype.ext huz
            have : (⟨v, hvE⟩ : V_ext) = ⟨y, hyE⟩ := Subtype.ext hvy
            simp_all only [Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]
            rw [orient_swap] at h_or0; linarith [hw_open_xyz.2.1]
          · exact absurd (Subtype.ext (huz.trans hvz.symm)) h_ext.ne
        · rcases h_on with ⟨t, ht0, ht1, ht⟩
          have h_in_cl : InClosedTriangle ((pos u).1 + t * ((pos v).1 - (pos u).1),
              (pos u).2 + t * ((pos v).2 - (pos u).2))
              (pos_ext ⟨x, hxE⟩) (pos_ext ⟨y, hyE⟩) (pos_ext ⟨z, hzE⟩) := by
            simp only [pos, huE, hvE, ↓reduceDIte]
            rw [← ht]
            exact ⟨le_of_lt hw_open_xyz.1, le_of_lt hw_open_xyz.2.1, le_of_lt hw_open_xyz.2.2⟩
          exact h_ext_edge_out u v huE hvE h_ext hboth t ht0 ht1 h_in_cl

private lemma edge_not_in_face {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} {a₀' b₀' c₀' : V'} {faces' : Finset (V' × V' × V')}
    {pos' : V' → ℝ × ℝ} (h_draw' : IsPlaneDrawing G' a₀' b₀' c₀' faces' pos')
    (a b c y : V') (h_tri_or : 0 < orient (pos' a) (pos' b) (pos' c))
    (hab_adj : G'.Adj a b) (hbc_adj : G'.Adj b c) (hca_adj : G'.Adj c a)
    (h_empty : ∀ z : V', z ∉ ({a, b, c} : Finset V') →
      ¬ InClosedTriangle (pos' z) (pos' a) (pos' b) (pos' c))
    (hay : G'.Adj a y) (hy_not : y ∉ ({a, b, c} : Finset V'))
    (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ¬ InClosedTriangle ((pos' a).1 + t * ((pos' y).1 - (pos' a).1),
      (pos' a).2 + t * ((pos' y).2 - (pos' a).2)) (pos' a) (pos' b) (pos' c) := by
  intro h_in
  have hne_sy_ab : s(a, y) ≠ s(a, b) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hy_not (by simp [h2])
    · exact hy_not (by simp [h2])
  have hne_sy_bc : s(a, y) ≠ s(b, c) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hy_not (by simp [h2])
    · exact hy_not (by simp [h2])
  have hne_sy_ca : s(a, y) ≠ s(c, a) := by
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact hy_not (by simp [h2])
    · exact hy_not (by simp [h2])
  by_cases ht_eq : t = 1
  · rw [ht_eq] at h_in
    have h_eq : ((pos' a).1 + 1 * ((pos' y).1 - (pos' a).1),
        (pos' a).2 + 1 * ((pos' y).2 - (pos' a).2)) = pos' y := by ext <;> ring
    rw [h_eq] at h_in
    exact h_empty y hy_not h_in
  · have ht_lt : t < 1 := lt_of_le_of_ne ht1 ht_eq
    let q := ((pos' a).1 + t * ((pos' y).1 - (pos' a).1),
      (pos' a).2 + t * ((pos' y).2 - (pos' a).2))
    have hq_seg : OnOpenSegment q (pos' a) (pos' y) := ⟨t, ht0, ht_lt, rfl⟩
    have h_not_vtx : ∀ u ∈ ({a, b, c} : Finset V'), q ≠ pos' u := by
      intro u hu heq
      by_cases hua : u = a
      · rw [hua] at heq
        have : t * ((pos' y).1 - (pos' a).1) = 0 := by
          have := (Prod.ext_iff.mp heq).1; dsimp [q] at this; linarith
        have : t * ((pos' y).2 - (pos' a).2) = 0 := by
          have := (Prod.ext_iff.mp heq).2; dsimp [q] at this; linarith
        have h1 : (pos' y).1 - (pos' a).1 = 0 := (mul_eq_zero.mp ‹_›).resolve_left ht0.ne'
        have h2 : (pos' y).2 - (pos' a).2 = 0 := (mul_eq_zero.mp ‹_›).resolve_left ht0.ne'
        exact hay.ne (h_draw'.inj (Prod.ext (by linarith) (by linarith))).symm
      · have huy : u ≠ y := fun h => hy_not (h ▸ hu)
        exact h_draw'.no_vertex_on_edge a y u hay hua huy ⟨t, ht0, ht_lt, heq.symm⟩
    have h_not_bdry_edge : ∀ u₁ u₂ : V', G'.Adj u₁ u₂ → s(a, y) ≠ s(u₁, u₂) →
        ¬ OnOpenSegment q (pos' u₁) (pos' u₂) := by
      intro u₁ u₂ hadj hne hseg
      exact (openSegmentsDisjoint_iff_no_common_point _ _ _ _).mp
        (h_draw'.disj _ _ _ _ hay hadj hne) ⟨q, hq_seg, hseg⟩
    have hq_open : InOpenTriangle q (pos' a) (pos' b) (pos' c) := by
      refine ⟨lt_of_le_of_ne h_in.1 ?_, lt_of_le_of_ne h_in.2.1 ?_, lt_of_le_of_ne h_in.2.2 ?_⟩
      · intro h0
        have h_sum : orient q (pos' b) (pos' c) + orient q (pos' c) (pos' a) =
            orient (pos' a) (pos' b) (pos' c) := by
          have : orient q (pos' a) (pos' b) + orient q (pos' b) (pos' c) + orient q (pos' c) (pos' a) =
              orient (pos' a) (pos' b) (pos' c) := by simp only [orient]; ring
          linarith
        let s := orient q (pos' c) (pos' a) / orient (pos' a) (pos' b) (pos' c)
        have hs0 : 0 ≤ s := div_nonneg h_in.2.2 (le_of_lt h_tri_or)
        have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one h_tri_or]; linarith [h_in.2.1]
        have hq_eq : q = ((pos' a).1 + s * ((pos' b).1 - (pos' a).1),
            (pos' a).2 + s * ((pos' b).2 - (pos' a).2)) := by
          ext
          · have hx : (q.1 - (pos' a).1) * orient (pos' a) (pos' b) (pos' c) =
                orient q (pos' c) (pos' a) * ((pos' b).1 - (pos' a).1) := by
              have : (q.1 - (pos' a).1) * orient (pos' a) (pos' b) (pos' c) -
                  orient q (pos' c) (pos' a) * ((pos' b).1 - (pos' a).1) =
                  ((pos' c).1 - (pos' a).1) * orient q (pos' a) (pos' b) := by simp only [orient]; ring
              rw [← h0, mul_zero] at this; linarith
            dsimp [s]; field_simp [h_tri_or.ne']; linarith
          · have hy : (q.2 - (pos' a).2) * orient (pos' a) (pos' b) (pos' c) =
                orient q (pos' c) (pos' a) * ((pos' b).2 - (pos' a).2) := by
              have : (q.2 - (pos' a).2) * orient (pos' a) (pos' b) (pos' c) -
                  orient q (pos' c) (pos' a) * ((pos' b).2 - (pos' a).2) =
                  ((pos' c).2 - (pos' a).2) * orient q (pos' a) (pos' b) := by simp only [orient]; ring
              rw [← h0, mul_zero] at this; linarith
            dsimp [s]; field_simp [h_tri_or.ne']; linarith
        by_cases hs_0 : s = 0
        · exact h_not_vtx a (by simp) (by rw [hq_eq, hs_0]; simp)
        · by_cases hs_1 : s = 1
          · exact h_not_vtx b (by simp) (by rw [hq_eq, hs_1]; simp)
          · exact h_not_bdry_edge a b hab_adj hne_sy_ab
              ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs_0), lt_of_le_of_ne hs1 hs_1, hq_eq⟩
      · intro h0
        have h_or' : 0 < orient (pos' b) (pos' c) (pos' a) := by rw [← orient_cyclic]; exact h_tri_or
        have h_sum : orient q (pos' c) (pos' a) + orient q (pos' a) (pos' b) =
            orient (pos' b) (pos' c) (pos' a) := by
          have : orient q (pos' b) (pos' c) + orient q (pos' c) (pos' a) + orient q (pos' a) (pos' b) =
              orient (pos' b) (pos' c) (pos' a) := by simp only [orient]; ring
          linarith
        let s := orient q (pos' a) (pos' b) / orient (pos' b) (pos' c) (pos' a)
        have hs0 : 0 ≤ s := div_nonneg h_in.1 (le_of_lt h_or')
        have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one h_or']; linarith [h_in.2.2]
        have hq_eq : q = ((pos' b).1 + s * ((pos' c).1 - (pos' b).1),
            (pos' b).2 + s * ((pos' c).2 - (pos' b).2)) := by
          ext
          · have hx : (q.1 - (pos' b).1) * orient (pos' b) (pos' c) (pos' a) =
                orient q (pos' a) (pos' b) * ((pos' c).1 - (pos' b).1) := by
              have : (q.1 - (pos' b).1) * orient (pos' b) (pos' c) (pos' a) -
                  orient q (pos' a) (pos' b) * ((pos' c).1 - (pos' b).1) =
                  ((pos' a).1 - (pos' b).1) * orient q (pos' b) (pos' c) := by simp only [orient]; ring
              rw [← h0, mul_zero] at this; linarith
            dsimp [s]; field_simp [h_or'.ne']; linarith
          · have hy : (q.2 - (pos' b).2) * orient (pos' b) (pos' c) (pos' a) =
                orient q (pos' a) (pos' b) * ((pos' c).2 - (pos' b).2) := by
              have : (q.2 - (pos' b).2) * orient (pos' b) (pos' c) (pos' a) -
                  orient q (pos' a) (pos' b) * ((pos' c).2 - (pos' b).2) =
                  ((pos' a).2 - (pos' b).2) * orient q (pos' b) (pos' c) := by simp only [orient]; ring
              rw [← h0, mul_zero] at this; linarith
            dsimp [s]; field_simp [h_or'.ne']; linarith
        by_cases hs_0 : s = 0
        · exact h_not_vtx b (by simp) (by rw [hq_eq, hs_0]; simp)
        · by_cases hs_1 : s = 1
          · exact h_not_vtx c (by simp) (by rw [hq_eq, hs_1]; simp)
          · exact h_not_bdry_edge b c hbc_adj hne_sy_bc
              ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs_0), lt_of_le_of_ne hs1 hs_1, hq_eq⟩
      · intro h0
        have h_or' : 0 < orient (pos' c) (pos' a) (pos' b) := by rw [orient_cyclic]; exact h_tri_or
        have h_sum : orient q (pos' a) (pos' b) + orient q (pos' b) (pos' c) =
            orient (pos' c) (pos' a) (pos' b) := by
          have : orient q (pos' c) (pos' a) + orient q (pos' a) (pos' b) + orient q (pos' b) (pos' c) =
              orient (pos' c) (pos' a) (pos' b) := by simp only [orient]; ring
          linarith
        let s := orient q (pos' b) (pos' c) / orient (pos' c) (pos' a) (pos' b)
        have hs0 : 0 ≤ s := div_nonneg h_in.2.1 (le_of_lt h_or')
        have hs1 : s ≤ 1 := by dsimp [s]; rw [div_le_one h_or']; linarith [h_in.1]
        have hq_eq : q = ((pos' c).1 + s * ((pos' a).1 - (pos' c).1),
            (pos' c).2 + s * ((pos' a).2 - (pos' c).2)) := by
          ext
          · have hx : (q.1 - (pos' c).1) * orient (pos' c) (pos' a) (pos' b) =
                orient q (pos' b) (pos' c) * ((pos' a).1 - (pos' c).1) := by
              have : (q.1 - (pos' c).1) * orient (pos' c) (pos' a) (pos' b) -
                  orient q (pos' b) (pos' c) * ((pos' a).1 - (pos' c).1) =
                  ((pos' b).1 - (pos' c).1) * orient q (pos' c) (pos' a) := by simp only [orient]; ring
              rw [← h0, mul_zero] at this; linarith
            dsimp [s]; field_simp [h_or'.ne']; linarith
          · have hy : (q.2 - (pos' c).2) * orient (pos' c) (pos' a) (pos' b) =
                orient q (pos' b) (pos' c) * ((pos' a).2 - (pos' c).2) := by
              have : (q.2 - (pos' c).2) * orient (pos' c) (pos' a) (pos' b) -
                  orient q (pos' b) (pos' c) * ((pos' a).2 - (pos' c).2) =
                  ((pos' b).2 - (pos' c).2) * orient q (pos' c) (pos' a) := by simp only [orient]; ring
              rw [← h0, mul_zero] at this; linarith
            dsimp [s]; field_simp [h_or'.ne']; linarith
        by_cases hs_0 : s = 0
        · exact h_not_vtx c (by simp) (by rw [hq_eq, hs_0]; simp)
        · by_cases hs_1 : s = 1
          · exact h_not_vtx a (by simp) (by rw [hq_eq, hs_1]; simp)
          · exact h_not_bdry_edge c a hca_adj hne_sy_ca
              ⟨s, lt_of_le_of_ne hs0 (Ne.symm hs_0), lt_of_le_of_ne hs1 hs_1, hq_eq⟩
    have hy_not_in : ¬ InClosedTriangle (pos' y) (pos' a) (pos' b) (pos' c) :=
      h_empty y hy_not
    obtain ⟨r, hr0, hr1, hm_bdry⟩ := boundary_point_on_segment_of_inside_outside h_tri_or hq_open hy_not_in
    let m := (q.1 + r * ((pos' y).1 - q.1), q.2 + r * ((pos' y).2 - q.2))
    have hm_seg : OnOpenSegment m (pos' a) (pos' y) := by
      refine ⟨t + r * (1 - t), by nlinarith, by nlinarith, ?_⟩
      ext <;> dsimp [m, q] <;> ring
    have h_m_not_vtx : ∀ u ∈ ({a, b, c} : Finset V'), m ≠ pos' u := by
      intro u hu heq
      by_cases hua : u = a
      · rw [hua] at heq
        rcases hm_seg with ⟨s, hs0, _, hs_eq⟩
        have h1 : (pos' y).1 - (pos' a).1 = 0 := by
          have := (Prod.ext_iff.mp (heq.symm.trans hs_eq)).1
          have : s * ((pos' y).1 - (pos' a).1) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hs0.ne'
        have h2 : (pos' y).2 - (pos' a).2 = 0 := by
          have := (Prod.ext_iff.mp (heq.symm.trans hs_eq)).2
          have : s * ((pos' y).2 - (pos' a).2) = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_left hs0.ne'
        exact hay.ne (h_draw'.inj (Prod.ext (by linarith) (by linarith))).symm
      · exact h_draw'.no_vertex_on_edge a y u hay hua (fun h => hy_not (h ▸ hu))
          (by rcases hm_seg with ⟨s, hs0, hs1, hs⟩; exact ⟨s, hs0, hs1, heq.symm.trans hs⟩)
    have h_m_not_bdry : ∀ u₁ u₂ : V', G'.Adj u₁ u₂ → s(a, y) ≠ s(u₁, u₂) →
        ¬ OnOpenSegment m (pos' u₁) (pos' u₂) := by
      intro u₁ u₂ hadj hne hseg
      exact (openSegmentsDisjoint_iff_no_common_point _ _ _ _).mp
        (h_draw'.disj _ _ _ _ hay hadj hne) ⟨m, hm_seg, hseg⟩
    rcases hm_bdry with hma | hmb | hmc | hseg1 | hseg2 | hseg3
    · exact h_m_not_vtx a (by simp) hma
    · exact h_m_not_vtx b (by simp) hmb
    · exact h_m_not_vtx c (by simp) hmc
    · exact h_m_not_bdry a b hab_adj hne_sy_ab hseg1
    · exact h_m_not_bdry b c hbc_adj hne_sy_bc hseg2
    · exact h_m_not_bdry c a hca_adj hne_sy_ca hseg3

private lemma fan_faces_disj {V' : Type*} [Fintype V'] [DecidableEq V']
    {G' : SimpleGraph V'} {a₀' b₀' c₀' : V'} {faces' : Finset (V' × V' × V')}
    {pos' : V' → ℝ × ℝ} (h_draw' : IsPlaneDrawing G' a₀' b₀' c₀' faces' pos')
    {d : ℕ} (hd3 : 3 ≤ d) (w : Fin d → V') (hw_inj : Function.Injective w)
    (h_fan_edges : ∀ i : Fin d, i.1 ≠ 0 → G'.Adj (w ⟨0, by omega⟩) (w i))
    (h_fan_faces : ∀ i : ℕ, ∀ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
      (w ⟨0, by omega⟩, w ⟨i, by omega⟩, w ⟨i + 1, by omega⟩) ∈ faces')
    (h_tri : ∀ (i : ℕ), 1 ≤ i → ∀ (h2 : i + 1 < d),
      0 < orient (pos' (w ⟨0, by omega⟩)) (pos' (w ⟨i, by omega⟩)) (pos' (w ⟨i + 1, h2⟩)))
    (h_fv : ∀ f ∈ faces', G'.Adj f.1 f.2.1 ∧ G'.Adj f.2.1 f.2.2 ∧ G'.Adj f.2.2 f.1)
    (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a + 1 < d) (hb1 : 1 ≤ b) (hb2 : b + 1 < d)
    (hab : a ≠ b) (q : ℝ × ℝ)
    (hqa : InOpenTriangle q (pos' (w ⟨0, by omega⟩)) (pos' (w ⟨a, by omega⟩)) (pos' (w ⟨a + 1, by omega⟩)))
    (hqb : InOpenTriangle q (pos' (w ⟨0, by omega⟩)) (pos' (w ⟨b, by omega⟩)) (pos' (w ⟨b + 1, by omega⟩))) :
    False := by
  let w₀ := w ⟨0, by omega⟩
  let p : Fin d → ℝ × ℝ := fun i => pos' (w i)
  let p₀ := p ⟨0, by omega⟩
  have h_ex : ∃ u ∈ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V'),
      u ∉ ({w₀, w ⟨b, by omega⟩, w ⟨b + 1, by omega⟩} : Finset V') := by
    by_cases hmem : w ⟨a, by omega⟩ ∈ ({w₀, w ⟨b, by omega⟩, w ⟨b + 1, by omega⟩} : Finset V')
    · refine ⟨w ⟨a + 1, by omega⟩, by simp, fun h => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem h
      rcases hmem with h1 | h1 | h1 <;> rcases h with h2 | h2 | h2 <;>
        (have e1 := Fin.mk.inj (hw_inj h1); have e2 := Fin.mk.inj (hw_inj h2); omega)
    · exact ⟨w ⟨a, by omega⟩, by simp, hmem⟩
  obtain ⟨u, hu_a, hu_not_b⟩ := h_ex
  have hu_not_in_b : ¬ InClosedTriangle (pos' u) p₀ (p ⟨b, by omega⟩) (p ⟨b + 1, by omega⟩) :=
    h_draw'.empty_faces _ (h_fan_faces b hb1 hb2) u (by convert hu_not_b)
  obtain ⟨t, ht0, ht1, hm_bdry⟩ := boundary_point_on_segment_of_inside_outside
    (h_tri b hb1 hb2) hqb hu_not_in_b
  let m := (q.1 + t * ((pos' u).1 - q.1), q.2 + t * ((pos' u).2 - q.2))
  have hu_cl_a : InClosedTriangle (pos' u) p₀ (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_a
    rcases hu_a with rfl | rfl | rfl
    · exact ⟨by simp only [orient, p₀, p, w₀]; ring_nf; exact le_rfl,
        le_of_lt (h_tri a ha1 ha2), by simp only [orient, p₀, p, w₀]; ring_nf; exact le_rfl⟩
    · exact ⟨by simp only [orient, p₀, p]; ring_nf; exact le_rfl,
        by simp only [orient, p]; ring_nf; exact le_rfl,
        le_of_lt (by rw [← orient_cyclic]; exact h_tri a ha1 ha2)⟩
    · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_tri a ha1 ha2),
        by simp only [orient, p]; ring_nf; exact le_rfl,
        by simp only [orient, p₀, p]; ring_nf; exact le_rfl⟩
  have hm_open_a : InOpenTriangle m p₀ (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) := by
    have hm_lin : ∀ x y, orient m x y = (1 - t) * orient q x y + t * orient (pos' u) x y := by
      intro x y; simp only [m, orient]; ring
    refine ⟨?_, ?_, ?_⟩ <;> rw [hm_lin]
    · linarith [mul_pos (by linarith : 0 < 1 - t) hqa.1, mul_nonneg (le_of_lt ht0) hu_cl_a.1]
    · linarith [mul_pos (by linarith : 0 < 1 - t) hqa.2.1, mul_nonneg (le_of_lt ht0) hu_cl_a.2.1]
    · linarith [mul_pos (by linarith : 0 < 1 - t) hqa.2.2, mul_nonneg (le_of_lt ht0) hu_cl_a.2.2]
  have hm_not_vtx : ∀ x : V', m ≠ pos' x := by
    intro x heq
    by_cases hx : x ∈ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V')
    · rw [heq] at hm_open_a
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · have : orient (pos' w₀) p₀ (p ⟨a, by omega⟩) = 0 := by simp only [orient, p₀, p, w₀]; ring
        linarith [hm_open_a.1]
      · have : orient (pos' (w ⟨a, by omega⟩)) p₀ (p ⟨a, by omega⟩) = 0 := by
          simp only [orient, p₀, p]; ring
        linarith [hm_open_a.1]
      · have : orient (pos' (w ⟨a + 1, by omega⟩)) (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) = 0 := by
          simp only [orient, p]; ring
        linarith [hm_open_a.2.1]
    · have h_out := h_draw'.empty_faces _ (h_fan_faces a ha1 ha2) x (by convert hx)
      rw [← heq] at h_out
      exact h_out ⟨le_of_lt hm_open_a.1, le_of_lt hm_open_a.2.1, le_of_lt hm_open_a.2.2⟩
  have hm_not_edge : ∀ x₁ x₂ : V', G'.Adj x₁ x₂ → ¬ OnOpenSegment m (pos' x₁) (pos' x₂) := by
    intro x₁ x₂ hadj hseg
    by_cases hboth : x₁ ∈ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V') ∧
        x₂ ∈ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V')
    · have h_or0 : orient m (pos' x₁) (pos' x₂) = 0 := by
        rcases hseg with ⟨s, _, _, hs⟩; rw [hs]; simp only [orient]; ring
      simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
      rcases hboth.1 with rfl | rfl | rfl <;> rcases hboth.2 with rfl | rfl | rfl
      · exact absurd rfl hadj.ne
      · linarith [hm_open_a.1]
      · rw [orient_swap] at h_or0; linarith [hm_open_a.2.2]
      · rw [orient_swap] at h_or0; linarith [hm_open_a.1]
      · exact absurd rfl hadj.ne
      · linarith [hm_open_a.2.1]
      · linarith [hm_open_a.2.2]
      · rw [orient_swap] at h_or0; linarith [hm_open_a.2.1]
      · exact absurd rfl hadj.ne
    · rcases hseg with ⟨s, hs0, hs1, hs⟩
      have h_cl : InClosedTriangle ((pos' x₁).1 + s * ((pos' x₂).1 - (pos' x₁).1),
          (pos' x₁).2 + s * ((pos' x₂).2 - (pos' x₁).2)) p₀ (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) := by
        rw [← hs]
        exact ⟨le_of_lt hm_open_a.1, le_of_lt hm_open_a.2.1, le_of_lt hm_open_a.2.2⟩
      by_cases hx1 : x₁ ∈ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V')
      · have hx2 : x₂ ∉ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V') :=
          fun h => hboth ⟨hx1, h⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
        have hfa := h_fan_faces a ha1 ha2
        have hfv := h_fv _ hfa
        have hor_a := h_tri a ha1 ha2
        rcases hx1 with rfl | rfl | rfl
        · exact edge_not_in_face h_draw' w₀ (w ⟨a, by omega⟩) (w ⟨a + 1, by omega⟩) x₂
            hor_a hfv.1 hfv.2.1 hfv.2.2 (fun z hz => h_draw'.empty_faces _ hfa z (by convert hz))
            hadj hx2 s hs0 (le_of_lt hs1) h_cl
        · exact edge_not_in_face h_draw' (w ⟨a, by omega⟩) (w ⟨a + 1, by omega⟩) w₀ x₂
            (by rw [← orient_cyclic]; exact hor_a) hfv.2.1 hfv.2.2 hfv.1
            (fun z hz h_in => h_draw'.empty_faces _ hfa z (by
              intro hmem; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              rcases hmem with h | h | h <;> simp [h, w₀]) ⟨h_in.2.2, h_in.1, h_in.2.1⟩)
            hadj (by
              intro hmem; apply hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              rcases hmem with h | h | h <;> simp [h, w₀])
            s hs0 (le_of_lt hs1) ⟨h_cl.2.1, h_cl.2.2, h_cl.1⟩
        · exact edge_not_in_face h_draw' (w ⟨a + 1, by omega⟩) w₀ (w ⟨a, by omega⟩) x₂
            (by rw [orient_cyclic]; exact hor_a) hfv.2.2 hfv.1 hfv.2.1
            (fun z hz h_in => h_draw'.empty_faces _ hfa z (by
              intro hmem; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              rcases hmem with h | h | h <;> simp [h, w₀]) ⟨h_in.2.1, h_in.2.2, h_in.1⟩)
            hadj (by
              intro hmem; apply hx2; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
              rcases hmem with h | h | h <;> simp [h, w₀])
            s hs0 (le_of_lt hs1) ⟨h_cl.2.2, h_cl.1, h_cl.2.1⟩
      · by_cases hx2 : x₂ ∈ ({w₀, w ⟨a, by omega⟩, w ⟨a + 1, by omega⟩} : Finset V')
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
          have hfa := h_fan_faces a ha1 ha2
          have hfv := h_fv _ hfa
          have hor_a := h_tri a ha1 ha2
          have h_cl' : InClosedTriangle ((pos' x₂).1 + (1 - s) * ((pos' x₁).1 - (pos' x₂).1),
              (pos' x₂).2 + (1 - s) * ((pos' x₁).2 - (pos' x₂).2)) p₀ (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) := by
            have h_pt : ((pos' x₂).1 + (1 - s) * ((pos' x₁).1 - (pos' x₂).1),
                (pos' x₂).2 + (1 - s) * ((pos' x₁).2 - (pos' x₂).2)) =
                ((pos' x₁).1 + s * ((pos' x₂).1 - (pos' x₁).1),
                (pos' x₁).2 + s * ((pos' x₂).2 - (pos' x₁).2)) := by ext <;> ring
            rw [h_pt]; exact h_cl
          rcases hx2 with rfl | rfl | rfl
          · exact edge_not_in_face h_draw' w₀ (w ⟨a, by omega⟩) (w ⟨a + 1, by omega⟩) x₁
              hor_a hfv.1 hfv.2.1 hfv.2.2 (fun z hz => h_draw'.empty_faces _ hfa z (by convert hz))
              hadj.symm hx1 (1 - s) (by linarith) (by linarith) h_cl'
          · exact edge_not_in_face h_draw' (w ⟨a, by omega⟩) (w ⟨a + 1, by omega⟩) w₀ x₁
              (by rw [← orient_cyclic]; exact hor_a) hfv.2.1 hfv.2.2 hfv.1
              (fun z hz h_in => h_draw'.empty_faces _ hfa z (by
                intro hmem; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with h | h | h <;> simp [h, w₀]) ⟨h_in.2.2, h_in.1, h_in.2.1⟩)
              hadj.symm (by
                intro hmem; apply hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with h | h | h <;> simp [h, w₀])
              (1 - s) (by linarith) (by linarith) ⟨h_cl'.2.1, h_cl'.2.2, h_cl'.1⟩
          · exact edge_not_in_face h_draw' (w ⟨a + 1, by omega⟩) w₀ (w ⟨a, by omega⟩) x₁
              (by rw [orient_cyclic]; exact hor_a) hfv.2.2 hfv.1 hfv.2.1
              (fun z hz h_in => h_draw'.empty_faces _ hfa z (by
                intro hmem; apply hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with h | h | h <;> simp [h, w₀]) ⟨h_in.2.1, h_in.2.2, h_in.1⟩)
              hadj.symm (by
                intro hmem; apply hx1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                rcases hmem with h | h | h <;> simp [h, w₀])
              (1 - s) (by linarith) (by linarith) ⟨h_cl'.2.2, h_cl'.1, h_cl'.2.1⟩
        · exact openSegment_not_enter_triangle (h_tri a ha1 ha2)
            (h_draw'.empty_faces _ (h_fan_faces a ha1 ha2) x₁ (by convert hx1))
            (h_draw'.disj _ _ _ _ hadj (h_fan_edges ⟨a, by omega⟩ (by simp; omega)) (by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hx1 (by simp [h1, w₀])
              · exact hx2 (by simp [h2, w₀])))
            (h_draw'.disj _ _ _ _ hadj (h_fv _ (h_fan_faces a ha1 ha2)).2.1 (by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hx1 (by simp [h1, w₀])
              · exact hx2 (by simp [h2, w₀])))
            (h_draw'.disj _ _ _ _ hadj (h_fv _ (h_fan_faces a ha1 ha2)).2.2 (by
              intro h; rw [Sym2.eq_iff] at h
              rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hx1 (by simp [h1, w₀])
              · exact hx2 (by simp [h2, w₀])))
            (h_draw'.no_vertex_on_edge _ _ _ hadj (fun h => hx1 (by simp [h, w₀])) (fun h => hx2 (by simp [h, w₀])))
            (h_draw'.no_vertex_on_edge _ _ _ hadj (fun h => hx1 (by simp [h, w₀])) (fun h => hx2 (by simp [h, w₀])))
            (h_draw'.no_vertex_on_edge _ _ _ hadj (fun h => hx1 (by simp [h, w₀])) (fun h => hx2 (by simp [h, w₀])))
            s hs0 hs1 h_cl
  rcases hm_bdry with hmp | hmq | hmr | hseg1 | hseg2 | hseg3
  · exact hm_not_vtx w₀ hmp
  · exact hm_not_vtx (w ⟨b, by omega⟩) hmq
  · exact hm_not_vtx (w ⟨b + 1, by omega⟩) hmr
  · exact hm_not_edge w₀ (w ⟨b, by omega⟩) (h_fan_edges ⟨b, by omega⟩ (by simp; omega)) hseg1
  · exact hm_not_edge (w ⟨b, by omega⟩) (w ⟨b + 1, by omega⟩)
      (h_fv _ (h_fan_faces b hb1 hb2)).2.1 hseg2
  · exact hm_not_edge (w ⟨b + 1, by omega⟩) w₀
      (h_fv _ (h_fan_faces b hb1 hb2)).2.2 hseg3

private lemma fan_seg_up {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℝ × ℝ)
    (h_tri : ∀ (i : ℕ), 1 ≤ i → ∀ (h2 : i + 1 < d),
      0 < orient (p ⟨0, by omega⟩) (p ⟨i, by omega⟩) (p ⟨i + 1, h2⟩))
    (pᵥ : ℝ × ℝ) (hpᵥ_ker : ∀ i : Fin d, 0 < orient pᵥ (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩))
    (j₀ : ℕ) (hj₀1 : 1 ≤ j₀) (hj₀2 : j₀ + 1 < d)
    (hpᵥ_in_j₀ : InOpenTriangle pᵥ (p ⟨0, by omega⟩) (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩))
    (h_sign_up : ∀ k : ℕ, j₀ < k → ∀ (_hk2 : k < d), orient pᵥ (p ⟨0, by omega⟩) (p ⟨k, by omega⟩) < 0)
    (k : ℕ) (hk1 : j₀ + 1 ≤ k) (hk2 : k < d) (q : ℝ × ℝ)
    (hq_seg : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ q = ((p ⟨0, by omega⟩).1 + r * ((p ⟨k, by omega⟩).1 - (p ⟨0, by omega⟩).1),
      (p ⟨0, by omega⟩).2 + r * ((p ⟨k, by omega⟩).2 - (p ⟨0, by omega⟩).2)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ m : ℕ, ∃ (_hm1 : 1 ≤ m) (hm2 : m + 1 < d),
      InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2))
        (p ⟨0, by omega⟩) (p ⟨m, by omega⟩) (p ⟨m + 1, hm2⟩) := by
  let p₀ := p ⟨0, by omega⟩
  have h_main : ∀ k : ℕ, j₀ + 1 ≤ k → ∀ (hk2 : k < d) (q : ℝ × ℝ),
      (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ q = (p₀.1 + r * ((p ⟨k, hk2⟩).1 - p₀.1),
        p₀.2 + r * ((p ⟨k, hk2⟩).2 - p₀.2))) →
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      ∃ m : ℕ, ∃ (_hm1 : 1 ≤ m) (hm2 : m + 1 < d),
        InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2))
          p₀ (p ⟨m, by omega⟩) (p ⟨m + 1, hm2⟩) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k' ih =>
      intro hk1 hk2 q hq_seg s hs0 hs1
      by_cases hk'eq : k' = j₀
      · have hk'_j : k' = j₀ := hk'eq
        refine ⟨j₀, hj₀1, hj₀2, ?_⟩
        have h_eq_k : p ⟨k' + 1, hk2⟩ = p ⟨j₀ + 1, hj₀2⟩ := by congr 1; exact Fin.ext (by simp [hk'_j])
        rw [h_eq_k] at hq_seg
        have h_cl_pᵥ : InClosedTriangle pᵥ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
          ⟨le_of_lt hpᵥ_in_j₀.1, le_of_lt hpᵥ_in_j₀.2.1, le_of_lt hpᵥ_in_j₀.2.2⟩
        rcases hq_seg with ⟨r, hr0, hr1, rfl⟩
        have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
          ⟨by simp [orient], le_of_lt (h_tri j₀ hj₀1 hj₀2), by simp [orient]⟩
        have h_cl_k : InClosedTriangle (p ⟨j₀ + 1, hj₀2⟩) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
          ⟨le_of_lt (by rw [orient_cyclic]; exact h_tri j₀ hj₀1 hj₀2), by simp [orient], by simp [orient]⟩
        have h_cl_q : InClosedTriangle (p₀.1 + r * ((p ⟨j₀ + 1, hj₀2⟩).1 - p₀.1),
            p₀.2 + r * ((p ⟨j₀ + 1, hj₀2⟩).2 - p₀.2)) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) := by
          refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.1) (mul_nonneg hr0 h_cl_k.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.1) (mul_nonneg hr0 h_cl_k.2.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.2) (mul_nonneg hr0 h_cl_k.2.2)
        refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.1) (mul_nonneg hs0 h_cl_q.1)
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.1) (mul_nonneg hs0 h_cl_q.2.1)
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.2) (mul_nonneg hs0 h_cl_q.2.2)
      · rcases hq_seg with ⟨r, hr0, hr1, rfl⟩
        by_cases hr0' : r = 0
        · rw [hr0']
          have h_eq : (p₀.1 + 0 * ((p ⟨k' + 1, hk2⟩).1 - p₀.1),
              p₀.2 + 0 * ((p ⟨k' + 1, hk2⟩).2 - p₀.2)) = p₀ := by ext <;> ring
          refine ⟨j₀, hj₀1, hj₀2, ?_⟩
          rw [h_eq]
          have h_cl_pᵥ : InClosedTriangle pᵥ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
            ⟨le_of_lt hpᵥ_in_j₀.1, le_of_lt hpᵥ_in_j₀.2.1, le_of_lt hpᵥ_in_j₀.2.2⟩
          have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
            ⟨by simp [orient], le_of_lt (h_tri j₀ hj₀1 hj₀2), by simp [orient]⟩
          refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.1) (mul_nonneg hs0 h_cl_0.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.1) (mul_nonneg hs0 h_cl_0.2.1)
          · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.2) (mul_nonneg hs0 h_cl_0.2.2)
        · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
          let q := (p₀.1 + r * ((p ⟨k' + 1, hk2⟩).1 - p₀.1),
            p₀.2 + r * ((p ⟨k' + 1, hk2⟩).2 - p₀.2))
          have hk'_j : j₀ + 1 ≤ k' := by omega
          have hk'_1 : 1 ≤ k' := by omega
          have hq_pos : 0 < orient q p₀ (p ⟨k', by omega⟩) := by
            rw [orient_linear_comb]
            have h0 : orient p₀ p₀ (p ⟨k', by omega⟩) = 0 := by simp [orient]
            have h1 : 0 < orient (p ⟨k' + 1, hk2⟩) p₀ (p ⟨k', by omega⟩) := by
              rw [orient_cyclic]; exact h_tri k' hk'_1 hk2
            rw [h0, mul_zero, zero_add]; exact mul_pos hr_pos h1
          have hpᵥ_neg : orient pᵥ p₀ (p ⟨k', by omega⟩) < 0 := h_sign_up k' (by omega) (by omega)
          let u := (-orient pᵥ p₀ (p ⟨k', by omega⟩)) /
            (orient q p₀ (p ⟨k', by omega⟩) - orient pᵥ p₀ (p ⟨k', by omega⟩))
          have hu0 : 0 < u := div_pos (by linarith) (by linarith)
          have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
          let m := (pᵥ.1 + u * (q.1 - pᵥ.1), pᵥ.2 + u * (q.2 - pᵥ.2))
          have hm_or0 : orient m p₀ (p ⟨k', by omega⟩) = 0 := by
            rw [orient_linear_comb]
            have h_alg : ∀ a b : ℝ, b - a ≠ 0 → (1 - (-a) / (b - a)) * a + ((-a) / (b - a)) * b = 0 :=
              fun a b h => by field_simp [h]; ring
            exact h_alg _ _ (by linarith)
          have hm_in_tri : InClosedTriangle m p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := by
            have hk_ker := hpᵥ_ker ⟨k', by omega⟩
            have h_next : (⟨(k' + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k' + 1, hk2⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hk2)
            rw [h_next] at hk_ker
            have hq1 : 0 ≤ orient q (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := by
              rw [orient_linear_comb]
              have h0 : 0 < orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := h_tri k' hk'_1 hk2
              have h1 : orient (p ⟨k' + 1, hk2⟩) (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) = 0 := by simp [orient]
              rw [h1, mul_zero, add_zero]; exact mul_nonneg (by linarith) (le_of_lt h0)
            have hpᵥ_or3 : 0 < orient pᵥ (p ⟨k' + 1, hk2⟩) p₀ := by
              have := h_sign_up (k' + 1) (by omega) hk2
              rw [orient_swap]; linarith
            have hq2 : orient q (p ⟨k' + 1, hk2⟩) p₀ = 0 := by
              rw [orient_linear_comb]
              have h0 : orient p₀ (p ⟨k' + 1, hk2⟩) p₀ = 0 := by simp [orient]
              have h1 : orient (p ⟨k' + 1, hk2⟩) (p ⟨k' + 1, hk2⟩) p₀ = 0 := by simp [orient]
              rw [h0, h1, mul_zero, mul_zero, add_zero]
            refine ⟨le_of_eq hm_or0.symm, ?_, ?_⟩ <;> rw [orient_linear_comb]
            · exact add_nonneg (mul_nonneg (by linarith) (le_of_lt hk_ker)) (mul_nonneg (le_of_lt hu0) hq1)
            · exact add_nonneg (mul_nonneg (by linarith) (le_of_lt hpᵥ_or3)) (mul_nonneg (le_of_lt hu0) (le_of_eq hq2.symm))
          have hm_seg_k' : ∃ r' : ℝ, 0 ≤ r' ∧ r' ≤ 1 ∧ m = (p₀.1 + r' * ((p ⟨k', by omega⟩).1 - p₀.1),
              p₀.2 + r' * ((p ⟨k', by omega⟩).2 - p₀.2)) := by
            have hk_or : 0 < orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := h_tri k' hk'_1 hk2
            have h_sum : orient m (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) +
                orient m (p ⟨k' + 1, hk2⟩) p₀ = orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := by
              have : orient m p₀ (p ⟨k', by omega⟩) + orient m (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) +
                  orient m (p ⟨k' + 1, hk2⟩) p₀ = orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := by
                simp only [orient]; ring
              linarith
            let r' := orient m (p ⟨k' + 1, hk2⟩) p₀ / orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩)
            refine ⟨r', div_nonneg hm_in_tri.2.2 (le_of_lt hk_or), by dsimp [r']; rw [div_le_one hk_or]; linarith [hm_in_tri.2.1], ?_⟩
            ext
            · have hx : (m.1 - p₀.1) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) =
                  orient m (p ⟨k' + 1, hk2⟩) p₀ * ((p ⟨k', by omega⟩).1 - p₀.1) := by
                have : (m.1 - p₀.1) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) -
                    orient m (p ⟨k' + 1, hk2⟩) p₀ * ((p ⟨k', by omega⟩).1 - p₀.1) =
                    ((p ⟨k' + 1, hk2⟩).1 - p₀.1) * orient m p₀ (p ⟨k', by omega⟩) := by simp only [orient]; ring
                rw [hm_or0, mul_zero] at this; linarith
              dsimp [r']; field_simp [hk_or.ne']; linarith
            · have hy : (m.2 - p₀.2) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) =
                  orient m (p ⟨k' + 1, hk2⟩) p₀ * ((p ⟨k', by omega⟩).2 - p₀.2) := by
                have : (m.2 - p₀.2) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) -
                    orient m (p ⟨k' + 1, hk2⟩) p₀ * ((p ⟨k', by omega⟩).2 - p₀.2) =
                    ((p ⟨k' + 1, hk2⟩).2 - p₀.2) * orient m p₀ (p ⟨k', by omega⟩) := by simp only [orient]; ring
                rw [hm_or0, mul_zero] at this; linarith
              dsimp [r']; field_simp [hk_or.ne']; linarith
          by_cases hs_le : s ≤ u
          · have hz_eq : (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) =
                (pᵥ.1 + (s / u) * (m.1 - pᵥ.1), pᵥ.2 + (s / u) * (m.2 - pᵥ.2)) := by
              ext <;> (dsimp [m]; field_simp [hu0.ne']; ring)
            change ∃ m₁, ∃ (_hm1 : 1 ≤ m₁) (hm2 : m₁ + 1 < d),
              InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) p₀ (p ⟨m₁, by omega⟩) (p ⟨m₁ + 1, hm2⟩)
            rw [hz_eq]
            exact ih hk'_j (by omega) m hm_seg_k' (s / u)
              (div_nonneg hs0 (le_of_lt hu0)) (by rw [div_le_one hu0]; exact hs_le)
          · have hu_lt : u < s := lt_of_not_ge hs_le
            let t' := (s - u) / (1 - u)
            have ht'0 : 0 ≤ t' := div_nonneg (by linarith) (by linarith)
            have ht'1 : t' ≤ 1 := by dsimp [t']; rw [div_le_one (by linarith)]; linarith
            have hz_eq : (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) =
                (m.1 + t' * (q.1 - m.1), m.2 + t' * (q.2 - m.2)) := by
              ext <;> (dsimp [m, t']; field_simp [(by linarith : 1 - u ≠ 0)]; ring)
            have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) :=
              ⟨by simp [orient], le_of_lt (h_tri k' hk'_1 hk2), by simp [orient]⟩
            have h_cl_k : InClosedTriangle (p ⟨k' + 1, hk2⟩) p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) :=
              ⟨le_of_lt (by rw [orient_cyclic]; exact h_tri k' hk'_1 hk2), by simp [orient], by simp [orient]⟩
            have h_cl_q : InClosedTriangle q p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩) := by
              refine ⟨?_, ?_, ?_⟩ <;> dsimp [q] <;> rw [orient_linear_comb]
              · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.1) (mul_nonneg hr0 h_cl_k.1)
              · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.1) (mul_nonneg hr0 h_cl_k.2.1)
              · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.2) (mul_nonneg hr0 h_cl_k.2.2)
            refine ⟨k', hk'_1, hk2, ?_⟩
            change InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk2⟩)
            rw [hz_eq]
            refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
            · exact add_nonneg (mul_nonneg (by linarith) hm_in_tri.1) (mul_nonneg ht'0 h_cl_q.1)
            · exact add_nonneg (mul_nonneg (by linarith) hm_in_tri.2.1) (mul_nonneg ht'0 h_cl_q.2.1)
            · exact add_nonneg (mul_nonneg (by linarith) hm_in_tri.2.2) (mul_nonneg ht'0 h_cl_q.2.2)
  exact h_main k hk1 hk2 q hq_seg s hs0 hs1

private lemma fan_seg_down {d : ℕ} (hd3 : 3 ≤ d) (p : Fin d → ℝ × ℝ)
    (h_tri : ∀ (i : ℕ), 1 ≤ i → ∀ (h2 : i + 1 < d),
      0 < orient (p ⟨0, by omega⟩) (p ⟨i, by omega⟩) (p ⟨i + 1, h2⟩))
    (pᵥ : ℝ × ℝ) (hpᵥ_ker : ∀ i : Fin d, 0 < orient pᵥ (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩))
    (j₀ : ℕ) (hj₀1 : 1 ≤ j₀) (hj₀2 : j₀ + 1 < d)
    (hpᵥ_in_j₀ : InOpenTriangle pᵥ (p ⟨0, by omega⟩) (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩))
    (h_sign_down : ∀ k : ℕ, 1 ≤ k → ∀ (_hk2 : k ≤ j₀), 0 < orient pᵥ (p ⟨0, by omega⟩) (p ⟨k, by omega⟩))
    (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ j₀) (q : ℝ × ℝ)
    (hq_seg : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ q = ((p ⟨0, by omega⟩).1 + r * ((p ⟨k, by omega⟩).1 - (p ⟨0, by omega⟩).1),
      (p ⟨0, by omega⟩).2 + r * ((p ⟨k, by omega⟩).2 - (p ⟨0, by omega⟩).2)))
    (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ m : ℕ, ∃ (_hm1 : 1 ≤ m) (hm2 : m + 1 < d),
      InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2))
        (p ⟨0, by omega⟩) (p ⟨m, by omega⟩) (p ⟨m + 1, hm2⟩) := by
  let p₀ := p ⟨0, by omega⟩
  have h_diff : ∀ dist : ℕ, ∀ k' : ℕ, k' + dist = j₀ → 1 ≤ k' →
      ∀ (q : ℝ × ℝ), (∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ q = (p₀.1 + r * ((p ⟨k' % d, Nat.mod_lt _ (by omega)⟩).1 - p₀.1),
        p₀.2 + r * ((p ⟨k' % d, Nat.mod_lt _ (by omega)⟩).2 - p₀.2))) →
      ∀ (s : ℝ), 0 ≤ s → s ≤ 1 →
      ∃ m : ℕ, ∃ (_hm1 : 1 ≤ m) (hm2 : m + 1 < d),
        InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2))
          p₀ (p ⟨m, by omega⟩) (p ⟨m + 1, hm2⟩) := by
    intro dist
    induction dist with
    | zero =>
      intro k' hk'eq _ q hq_seg s hs0 hs1
      have hk'_j : k' = j₀ := by omega
      rw [hk'_j] at hq_seg
      have h_mod_j : (⟨j₀ % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨j₀, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h_mod_j] at hq_seg
      refine ⟨j₀, hj₀1, hj₀2, ?_⟩
      have h_cl_pᵥ : InClosedTriangle pᵥ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
        ⟨le_of_lt hpᵥ_in_j₀.1, le_of_lt hpᵥ_in_j₀.2.1, le_of_lt hpᵥ_in_j₀.2.2⟩
      rcases hq_seg with ⟨r, hr0, hr1, rfl⟩
      have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
        ⟨by simp [orient], le_of_lt (h_tri j₀ hj₀1 hj₀2), by simp [orient]⟩
      have h_cl_k : InClosedTriangle (p ⟨j₀, by omega⟩) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
        ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_tri j₀ hj₀1 hj₀2)⟩
      have h_cl_q : InClosedTriangle (p₀.1 + r * ((p ⟨j₀, by omega⟩).1 - p₀.1),
          p₀.2 + r * ((p ⟨j₀, by omega⟩).2 - p₀.2)) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) := by
        refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.1) (mul_nonneg hr0 h_cl_k.1)
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.1) (mul_nonneg hr0 h_cl_k.2.1)
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.2) (mul_nonneg hr0 h_cl_k.2.2)
      refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
      · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.1) (mul_nonneg hs0 h_cl_q.1)
      · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.1) (mul_nonneg hs0 h_cl_q.2.1)
      · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.2) (mul_nonneg hs0 h_cl_q.2.2)
    | succ dist' ih =>
      intro k' hk'eq hk'1 q hq_seg s hs0 hs1
      have h_mod_k' : (⟨k' % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k', by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h_mod_k'] at hq_seg
      rcases hq_seg with ⟨r, hr0, hr1, rfl⟩
      by_cases hr0' : r = 0
      · rw [hr0']
        have h_eq : (p₀.1 + 0 * ((p ⟨k', by omega⟩).1 - p₀.1),
            p₀.2 + 0 * ((p ⟨k', by omega⟩).2 - p₀.2)) = p₀ := by ext <;> ring
        refine ⟨j₀, hj₀1, hj₀2, ?_⟩
        rw [h_eq]
        have h_cl_pᵥ : InClosedTriangle pᵥ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
          ⟨le_of_lt hpᵥ_in_j₀.1, le_of_lt hpᵥ_in_j₀.2.1, le_of_lt hpᵥ_in_j₀.2.2⟩
        have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, hj₀2⟩) :=
          ⟨by simp [orient], le_of_lt (h_tri j₀ hj₀1 hj₀2), by simp [orient]⟩
        refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.1) (mul_nonneg hs0 h_cl_0.1)
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.1) (mul_nonneg hs0 h_cl_0.2.1)
        · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.2) (mul_nonneg hs0 h_cl_0.2.2)
      · have hr_pos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr0')
        let q := (p₀.1 + r * ((p ⟨k', by omega⟩).1 - p₀.1),
          p₀.2 + r * ((p ⟨k', by omega⟩).2 - p₀.2))
        have hk'_lt : k' + 1 < d := by omega
        have hq_neg : orient q p₀ (p ⟨k' + 1, hk'_lt⟩) < 0 := by
          rw [orient_linear_comb]
          have h0 : orient p₀ p₀ (p ⟨k' + 1, hk'_lt⟩) = 0 := by simp [orient]
          have h1 : orient (p ⟨k', by omega⟩) p₀ (p ⟨k' + 1, hk'_lt⟩) < 0 := by
            have h_tri' := h_tri k' hk'1 hk'_lt
            dsimp [p₀]; simp only [orient] at h_tri' ⊢; linarith
          rw [h0, mul_zero, zero_add]; exact mul_neg_of_pos_of_neg hr_pos h1
        have hpᵥ_pos : 0 < orient pᵥ p₀ (p ⟨k' + 1, hk'_lt⟩) := h_sign_down (k' + 1) (by omega) (by omega)
        let u := orient pᵥ p₀ (p ⟨k' + 1, hk'_lt⟩) /
          (orient pᵥ p₀ (p ⟨k' + 1, hk'_lt⟩) - orient q p₀ (p ⟨k' + 1, hk'_lt⟩))
        have hu0 : 0 < u := div_pos hpᵥ_pos (by linarith)
        have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
        let m := (pᵥ.1 + u * (q.1 - pᵥ.1), pᵥ.2 + u * (q.2 - pᵥ.2))
        have hm_or0 : orient m p₀ (p ⟨k' + 1, hk'_lt⟩) = 0 := by
          rw [orient_linear_comb]
          have h_alg : ∀ a b : ℝ, a - b ≠ 0 → (1 - a / (a - b)) * a + (a / (a - b)) * b = 0 :=
            fun a b h => by field_simp [h]; ring
          exact h_alg _ _ (by linarith)
        have hm_in_tri : InClosedTriangle m p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := by
          have hk_ker := hpᵥ_ker ⟨k', by omega⟩
          have h_next : (⟨(k' + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k' + 1, hk'_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk'_lt)
          rw [h_next] at hk_ker
          have hq1 : 0 ≤ orient q (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := by
            rw [orient_linear_comb]
            have h0 : 0 < orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := h_tri k' hk'1 hk'_lt
            have h1 : orient (p ⟨k', by omega⟩) (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) = 0 := by simp [orient]
            rw [h1, mul_zero, add_zero]; exact mul_nonneg (by linarith) (le_of_lt h0)
          have hpᵥ_or1 : 0 < orient pᵥ p₀ (p ⟨k', by omega⟩) := h_sign_down k' hk'1 (by omega)
          have hq2 : orient q p₀ (p ⟨k', by omega⟩) = 0 := by
            rw [orient_linear_comb]
            have h0 : orient p₀ p₀ (p ⟨k', by omega⟩) = 0 := by simp [orient]
            have h1 : orient (p ⟨k', by omega⟩) p₀ (p ⟨k', by omega⟩) = 0 := by simp [orient]
            rw [h0, h1, mul_zero, mul_zero, add_zero]
          have hm_or3 : orient m (p ⟨k' + 1, hk'_lt⟩) p₀ = 0 := by rw [orient_swap, hm_or0, neg_zero]
          refine ⟨?_, ?_, le_of_eq hm_or3.symm⟩ <;> rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) (le_of_lt hpᵥ_or1)) (mul_nonneg (le_of_lt hu0) (le_of_eq hq2.symm))
          · exact add_nonneg (mul_nonneg (by linarith) (le_of_lt hk_ker)) (mul_nonneg (le_of_lt hu0) hq1)
        have hm_seg_k' : ∃ r' : ℝ, 0 ≤ r' ∧ r' ≤ 1 ∧ m = (p₀.1 + r' * ((p ⟨k' + 1, hk'_lt⟩).1 - p₀.1),
            p₀.2 + r' * ((p ⟨k' + 1, hk'_lt⟩).2 - p₀.2)) := by
          have hk_or : 0 < orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := h_tri k' hk'1 hk'_lt
          have h_sum : orient m p₀ (p ⟨k', by omega⟩) + orient m (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) =
              orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := by
            have : orient m p₀ (p ⟨k', by omega⟩) + orient m (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) +
                orient m (p ⟨k' + 1, hk'_lt⟩) p₀ = orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := by
              simp only [orient]; ring
            linarith [hm_in_tri.2.2, (by rw [orient_swap, hm_or0]; ring : orient m (p ⟨k' + 1, hk'_lt⟩) p₀ = 0)]
          let r' := orient m p₀ (p ⟨k', by omega⟩) / orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩)
          refine ⟨r', div_nonneg hm_in_tri.1 (le_of_lt hk_or), by dsimp [r']; rw [div_le_one hk_or]; linarith [hm_in_tri.2.1], ?_⟩
          ext
          · have hx : (m.1 - p₀.1) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) =
                orient m p₀ (p ⟨k', by omega⟩) * ((p ⟨k' + 1, hk'_lt⟩).1 - p₀.1) := by
              have : (m.1 - p₀.1) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) -
                  orient m p₀ (p ⟨k', by omega⟩) * ((p ⟨k' + 1, hk'_lt⟩).1 - p₀.1) =
                  -((p ⟨k', by omega⟩).1 - p₀.1) * orient m p₀ (p ⟨k' + 1, hk'_lt⟩) := by simp only [orient]; ring
              rw [hm_or0, mul_zero] at this; linarith
            dsimp [r']; field_simp [hk_or.ne']; linarith
          · have hy : (m.2 - p₀.2) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) =
                orient m p₀ (p ⟨k', by omega⟩) * ((p ⟨k' + 1, hk'_lt⟩).2 - p₀.2) := by
              have : (m.2 - p₀.2) * orient p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) -
                  orient m p₀ (p ⟨k', by omega⟩) * ((p ⟨k' + 1, hk'_lt⟩).2 - p₀.2) =
                  -((p ⟨k', by omega⟩).2 - p₀.2) * orient m p₀ (p ⟨k' + 1, hk'_lt⟩) := by simp only [orient]; ring
              rw [hm_or0, mul_zero] at this; linarith
            dsimp [r']; field_simp [hk_or.ne']; linarith
        by_cases hs_le : s ≤ u
        · have hz_eq : (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) =
              (pᵥ.1 + (s / u) * (m.1 - pᵥ.1), pᵥ.2 + (s / u) * (m.2 - pᵥ.2)) := by
            ext <;> (dsimp [m]; field_simp [hu0.ne']; ring)
          change ∃ m₁, ∃ (_hm1 : 1 ≤ m₁) (hm2 : m₁ + 1 < d),
            InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) p₀ (p ⟨m₁, by omega⟩) (p ⟨m₁ + 1, hm2⟩)
          rw [hz_eq]
          have h_mod_k1 : (⟨(k' + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k' + 1, hk'_lt⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hk'_lt)
          exact ih (k' + 1) (by omega) (by omega) m (by rw [h_mod_k1]; exact hm_seg_k') (s / u)
            (div_nonneg hs0 (le_of_lt hu0)) (by rw [div_le_one hu0]; exact hs_le)
        · have hu_lt : u < s := lt_of_not_ge hs_le
          let t' := (s - u) / (1 - u)
          have ht'0 : 0 ≤ t' := div_nonneg (by linarith) (by linarith)
          have ht'1 : t' ≤ 1 := by dsimp [t']; rw [div_le_one (by linarith)]; linarith
          have hz_eq : (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) =
              (m.1 + t' * (q.1 - m.1), m.2 + t' * (q.2 - m.2)) := by
            ext <;> (dsimp [m, t']; field_simp [(by linarith : 1 - u ≠ 0)]; ring)
          have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) :=
            ⟨by simp [orient], le_of_lt (h_tri k' hk'1 hk'_lt), by simp [orient]⟩
          have h_cl_k : InClosedTriangle (p ⟨k', by omega⟩) p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) :=
            ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_tri k' hk'1 hk'_lt)⟩
          have h_cl_q : InClosedTriangle q p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩) := by
            refine ⟨?_, ?_, ?_⟩ <;> dsimp [q] <;> rw [orient_linear_comb]
            · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.1) (mul_nonneg hr0 h_cl_k.1)
            · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.1) (mul_nonneg hr0 h_cl_k.2.1)
            · exact add_nonneg (mul_nonneg (by linarith) h_cl_0.2.2) (mul_nonneg hr0 h_cl_k.2.2)
          refine ⟨k', hk'1, hk'_lt, ?_⟩
          change InClosedTriangle (pᵥ.1 + s * (q.1 - pᵥ.1), pᵥ.2 + s * (q.2 - pᵥ.2)) p₀ (p ⟨k', by omega⟩) (p ⟨k' + 1, hk'_lt⟩)
          rw [hz_eq]
          refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
          · exact add_nonneg (mul_nonneg (by linarith) hm_in_tri.1) (mul_nonneg ht'0 h_cl_q.1)
          · exact add_nonneg (mul_nonneg (by linarith) hm_in_tri.2.1) (mul_nonneg ht'0 h_cl_q.2.1)
          · exact add_nonneg (mul_nonneg (by linarith) hm_in_tri.2.2) (mul_nonneg ht'0 h_cl_q.2.2)
  have h_mod_k : (⟨k % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k, by omega⟩ :=
    Fin.ext (Nat.mod_eq_of_lt (by omega))
  exact h_diff (j₀ - k) k (by omega) hk1 q (by rw [h_mod_k]; exact hq_seg) s hs0 hs1

set_option maxHeartbeats 800000 in
/-- Low-degree vertex insertion step of Fáry's theorem (`3 ≤ d ≤ 5`). -/
lemma fary_theorem_low_deg {V : Type*} [Fintype V] [DecidableEq V]
    (T : PlaneTriangulation V)
    (v : V) (_hv : v ∉ ({T.a₀, T.b₀, T.c₀} : Finset V))
    (d : ℕ) (hd3 : 3 ≤ d) (hd5 : d ≤ 5) (w : Fin d → {u : V // u ≠ v})
    (T' : PlaneTriangulation {u : V // u ≠ v})
    (ha' : T'.a₀.1 = T.a₀) (hb' : T'.b₀.1 = T.b₀) (hc' : T'.c₀.1 = T.c₀)
    (hw_inj : Function.Injective w)
    (h_nbr : T.G.neighborFinset v = Finset.univ.image (fun i => (w i).1))
    (h_faces_v : ∀ f ∈ T.faces, v ∈ ({f.1, f.2.1, f.2.2} : Finset V) →
      ∃ i : Fin d, f = (v, (w i).1, (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1))
    (h_faces_not_v : ∀ f ∈ T.faces, v ∉ ({f.1, f.2.1, f.2.2} : Finset V) →
      (¬ ∃ i : ℕ, ∃ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
        ({f.1, f.2.1, f.2.2} : Finset V) =
          {(w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1, (w ⟨i + 1, by omega⟩).1}) ∧
      ∃ h1 h2 h3, (⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩) ∈ T'.faces)
    (h_edges' : ∀ u₁ u₂ : {u : V // u ≠ v}, T.G.Adj u₁.1 u₂.1 → T'.G.Adj u₁ u₂)
    (h_fan_edges : ∀ i : Fin d, i.1 ≠ 0 → T'.G.Adj (w ⟨0, by omega⟩) (w i))
    (h_fan_faces : ∀ i : ℕ, ∀ (_h1 : 1 ≤ i) (_h2 : i + 1 < d),
      (w ⟨0, by omega⟩, w ⟨i, by omega⟩, w ⟨i + 1, by omega⟩) ∈ T'.faces)
    (h_no_diag : ∀ i : ℕ, ∀ (_h1 : 2 ≤ i) (_h2 : i + 1 < d), ¬ T.G.Adj (w ⟨0, by omega⟩).1 (w ⟨i, by omega⟩).1)
    (pos' : {u : V // u ≠ v} → ℝ × ℝ)
    (h_draw' : IsPlaneDrawing T'.G T'.a₀ T'.b₀ T'.c₀ T'.faces pos') :
    ∃ pos : V → ℝ × ℝ, IsPlaneDrawing T.G T.a₀ T.b₀ T.c₀ T.faces pos := by
  let p : Fin d → ℝ × ℝ := fun i => pos' (w i)
  have hp_inj : Function.Injective p := fun i j hij => hw_inj (h_draw'.inj hij)
  have h_tri : ∀ i : ℕ, ∀ (h1 : 1 ≤ i) (h2 : i + 1 < d),
      0 < orient (p ⟨0, by omega⟩) (p ⟨i, by omega⟩) (p ⟨i + 1, by omega⟩) :=
    fun i h1 h2 => h_draw'.pos_orient _ (h_fan_faces i h1 h2)
  have h_disj : OpenSegmentsDisjoint (p ⟨0, by omega⟩) (p ⟨1, by omega⟩)
      (p ⟨0, by omega⟩) (p ⟨d - 1, by omega⟩) := by
    apply h_draw'.disj _ _ _ _ (h_fan_edges ⟨1, by omega⟩ (by simp))
      (h_fan_edges ⟨d - 1, by omega⟩ (by simp; omega))
    intro h; rw [Sym2.eq_iff] at h
    rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
    · have : (⟨1, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := hw_inj h2
      have : 1 = d - 1 := congr_arg Fin.val this
      omega
    · have : (⟨0, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := hw_inj h1
      have : 0 = d - 1 := congr_arg Fin.val this
      omega
  obtain ⟨u, ε₀, hε₀, _, h_dir_fan⟩ := exists_kernel_dir_of_fan hd3 p h_tri h_disj
  let w₀ := w ⟨0, by omega⟩
  let p₀ := p ⟨0, by omega⟩
  -- Build finite list `L` of strict linear inequalities `α * q.1 + β * q.2 + γ > 0` satisfied at `p₀`
  -- 1. Separating lines for `p₀` vs `T'`-edges `(a, b)` not incident to `w₀`
  have h_sep_pt : ∀ e : {u : V // u ≠ v} × {u : V // u ≠ v},
      T'.G.Adj e.1 e.2 ∧ e.1 ≠ w₀ ∧ e.2 ≠ w₀ →
      ∃ α β γ : ℝ, 0 < α * p₀.1 + β * p₀.2 + γ ∧
        α * (pos' e.1).1 + β * (pos' e.1).2 + γ < 0 ∧
        α * (pos' e.2).1 + β * (pos' e.2).2 + γ < 0 := by
    rintro ⟨a, b⟩ ⟨hab, haw, hbw⟩
    exact exists_separating_line_point_segment
      (fun h => hab.ne (h_draw'.inj h))
      (fun h => haw.symm (h_draw'.inj h))
      (fun h => hbw.symm (h_draw'.inj h))
      (h_draw'.no_vertex_on_edge a b w₀ hab haw.symm hbw.symm)
  -- 2. Separating lines for `[p₀, p i]` vs `T'`-edges `(a, b)` with `a, b ∉ {w₀, w i}` (`i ≠ 0`)
  have h_sep_seg : ∀ (i : Fin d) (e : {u : V // u ≠ v} × {u : V // u ≠ v}),
      i.1 ≠ 0 ∧ T'.G.Adj e.1 e.2 ∧ e.1 ≠ w₀ ∧ e.2 ≠ w₀ ∧ e.1 ≠ w i ∧ e.2 ≠ w i →
      ∃ α β γ : ℝ, 0 < α * p₀.1 + β * p₀.2 + γ ∧
        0 < α * (p i).1 + β * (p i).2 + γ ∧
        α * (pos' e.1).1 + β * (pos' e.1).2 + γ < 0 ∧
        α * (pos' e.2).1 + β * (pos' e.2).2 + γ < 0 := by
    rintro i ⟨a, b⟩ ⟨hi0, hab, haw, hbw, hai, hbi⟩
    have hwi_ne : w₀ ≠ w i := fun h => hi0 (congr_arg Fin.val (hw_inj h)).symm
    have h_disj_e : OpenSegmentsDisjoint p₀ (p i) (pos' a) (pos' b) := by
      apply h_draw'.disj _ _ _ _ (h_fan_edges i hi0) hab
      intro h; rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact haw h1.symm
      · exact hbw h1.symm
    exact exists_separating_line_of_disjoint_segments
      (fun h => hwi_ne (h_draw'.inj h))
      (fun h => hab.ne (h_draw'.inj h))
      (fun h => haw.symm (h_draw'.inj h))
      (fun h => hbw.symm (h_draw'.inj h))
      (fun h => hai.symm (h_draw'.inj h))
      (fun h => hbi.symm (h_draw'.inj h))
      h_disj_e
      (h_draw'.no_vertex_on_edge _ _ _ hab haw.symm hbw.symm)
      (h_draw'.no_vertex_on_edge _ _ _ hab hai.symm hbi.symm)
      (h_draw'.no_vertex_on_edge _ _ _ (h_fan_edges i hi0) haw hai)
      (h_draw'.no_vertex_on_edge _ _ _ (h_fan_edges i hi0) hbw hbi)
  -- Helper: convert a `Finset` of witnesses into a `List` of linear functionals positive at `p₀`
  have h_list_of_finset : ∀ {α : Type _} (F : Finset α) (P : α → (ℝ × ℝ × ℝ) → Prop),
      (∀ x ∈ F, ∃ l, 0 < l.1 * p₀.1 + l.2.1 * p₀.2 + l.2.2 ∧ P x l) →
      ∃ L : List (ℝ × ℝ × ℝ), (∀ l ∈ L, 0 < l.1 * p₀.1 + l.2.1 * p₀.2 + l.2.2) ∧
        (∀ x ∈ F, ∃ l ∈ L, P x l) := by
    intro α F P hF
    induction F using Finset.induction_on with
    | empty => exact ⟨[], by simp, by simp⟩
    | insert x s hxs ih =>
      obtain ⟨l, hl0, hPl⟩ := hF x (Finset.mem_insert_self _ _)
      obtain ⟨L, hL0, hPL⟩ := ih (fun y hy => hF y (Finset.mem_insert_of_mem hy))
      refine ⟨l :: L, ?_, ?_⟩
      · intro l' hl'; rcases List.mem_cons.mp hl' with rfl | hlL
        · exact hl0
        · exact hL0 l' hlL
      · intro y hy; rcases Finset.mem_insert.mp hy with rfl | hys
        · exact ⟨l, List.mem_cons_self, hPl⟩
        · obtain ⟨l', hl'L, hPy⟩ := hPL y hys; exact ⟨l', List.mem_cons_of_mem _ hl'L, hPy⟩
  let F₁ := Finset.univ.filter (fun e : {u : V // u ≠ v} × {u : V // u ≠ v} =>
    T'.G.Adj e.1 e.2 ∧ e.1 ≠ w₀ ∧ e.2 ≠ w₀)
  obtain ⟨L₁, hL₁_pos, hL₁⟩ := h_list_of_finset F₁
    (fun (e : {u : V // u ≠ v} × {u : V // u ≠ v}) (l : ℝ × ℝ × ℝ) =>
      l.1 * (pos' e.1).1 + l.2.1 * (pos' e.1).2 + l.2.2 < 0 ∧
      l.1 * (pos' e.2).1 + l.2.1 * (pos' e.2).2 + l.2.2 < 0)
    (fun e he => by
      obtain ⟨α, β, γ, h0, h1, h2⟩ := h_sep_pt e (Finset.mem_filter.mp he).2
      exact ⟨(α, β, γ), h0, h1, h2⟩)
  let F₂ := Finset.univ.filter (fun p_e : Fin d × ({u : V // u ≠ v} × {u : V // u ≠ v}) =>
    p_e.1.1 ≠ 0 ∧ T'.G.Adj p_e.2.1 p_e.2.2 ∧
      p_e.2.1 ≠ w₀ ∧ p_e.2.2 ≠ w₀ ∧ p_e.2.1 ≠ w p_e.1 ∧ p_e.2.2 ≠ w p_e.1)
  obtain ⟨L₂, hL₂_pos, hL₂⟩ := h_list_of_finset F₂
    (fun (p_e : Fin d × ({u : V // u ≠ v} × {u : V // u ≠ v})) (l : ℝ × ℝ × ℝ) =>
      0 < l.1 * (p p_e.1).1 + l.2.1 * (p p_e.1).2 + l.2.2 ∧
      l.1 * (pos' p_e.2.1).1 + l.2.1 * (pos' p_e.2.1).2 + l.2.2 < 0 ∧
      l.1 * (pos' p_e.2.2).1 + l.2.1 * (pos' p_e.2.2).2 + l.2.2 < 0)
    (fun p_e he => by
      obtain ⟨α, β, γ, h0, h1, h2, h3⟩ := h_sep_seg p_e.1 p_e.2 (Finset.mem_filter.mp he).2
      exact ⟨(α, β, γ), h0, h1, h2, h3⟩)
  -- 3. Empty-face inequalities for `(v, w j, w (j+1))` (`1 ≤ j, j + 1 < d`, `z ≠ w₀`)
  let F₃ := Finset.univ.filter (fun jz : Fin d × {u : V // u ≠ v} =>
    1 ≤ jz.1.1 ∧ jz.1.1 + 1 < d ∧
      jz.2 ∉ ({w₀, w jz.1, w ⟨(jz.1.1 + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset {u : V // u ≠ v}))
  obtain ⟨L₃, hL₃_pos, hL₃⟩ := h_list_of_finset F₃
    (fun jz l => ∀ q : ℝ × ℝ, 0 < l.1 * q.1 + l.2.1 * q.2 + l.2.2 →
      ¬ InClosedTriangle (pos' jz.2) q (p jz.1) (p ⟨(jz.1.1 + 1) % d, Nat.mod_lt _ (by omega)⟩))
    (fun ⟨j, z⟩ hjz => by
      have hmem := (Finset.mem_filter.mp hjz).2
      dsimp only at hmem
      have h_mod : (⟨(j.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨j.1 + 1, hmem.2.1⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hmem.2.1)
      have h_face : (w₀, w j, w ⟨j.1 + 1, hmem.2.1⟩) ∈ T'.faces := h_fan_faces j.1 hmem.1 hmem.2.1
      have h_out : ¬ InClosedTriangle (pos' z) p₀ (p j) (p ⟨j.1 + 1, hmem.2.1⟩) := by
        apply h_draw'.empty_faces _ h_face z
        intro hz_in
        apply hmem.2.2
        rw [h_mod]
        convert hz_in
      simp only [InClosedTriangle] at h_out
      push Not at h_out
      by_cases h1 : orient (pos' z) p₀ (p j) < 0
      · refine ⟨(-((p j).2 - (pos' z).2), (p j).1 - (pos' z).1,
            (pos' z).1 * (p j).2 - (pos' z).2 * (p j).1), ?_, ?_⟩
        · have : (-((p j).2 - (pos' z).2)) * p₀.1 + ((p j).1 - (pos' z).1) * p₀.2 +
              ((pos' z).1 * (p j).2 - (pos' z).2 * (p j).1) = -orient (pos' z) p₀ (p j) := by
            simp only [orient]; ring
          linarith
        · intro q hq h_in
          have h_neg : orient (pos' z) q (p j) < 0 := by
            have : (-((p j).2 - (pos' z).2)) * q.1 + ((p j).1 - (pos' z).1) * q.2 +
                ((pos' z).1 * (p j).2 - (pos' z).2 * (p j).1) = -orient (pos' z) q (p j) := by
              simp only [orient]; ring
            linarith
          linarith [h_in.1]
      · by_cases h2 : orient (pos' z) (p j) (p ⟨j.1 + 1, hmem.2.1⟩) < 0
        · refine ⟨(0, 0, 1), by norm_num, fun q _ h_in => by rw [h_mod] at h_in; linarith [h_in.2.1]⟩
        · have h3 : orient (pos' z) (p ⟨j.1 + 1, hmem.2.1⟩) p₀ < 0 := h_out (by linarith) (by linarith)
          refine ⟨((p ⟨j.1 + 1, hmem.2.1⟩).2 - (pos' z).2,
              -((p ⟨j.1 + 1, hmem.2.1⟩).1 - (pos' z).1),
              -((pos' z).1 * (p ⟨j.1 + 1, hmem.2.1⟩).2 - (pos' z).2 * (p ⟨j.1 + 1, hmem.2.1⟩).1)), ?_, ?_⟩
          · have : ((p ⟨j.1 + 1, hmem.2.1⟩).2 - (pos' z).2) * p₀.1 +
                (-((p ⟨j.1 + 1, hmem.2.1⟩).1 - (pos' z).1)) * p₀.2 +
                (-((pos' z).1 * (p ⟨j.1 + 1, hmem.2.1⟩).2 - (pos' z).2 * (p ⟨j.1 + 1, hmem.2.1⟩).1)) =
                -orient (pos' z) (p ⟨j.1 + 1, hmem.2.1⟩) p₀ := by
              simp only [orient]; ring
            linarith
          · intro q hq h_in
            rw [h_mod] at h_in
            have h_neg : orient (pos' z) (p ⟨j.1 + 1, hmem.2.1⟩) q < 0 := by
              have : ((p ⟨j.1 + 1, hmem.2.1⟩).2 - (pos' z).2) * q.1 +
                  (-((p ⟨j.1 + 1, hmem.2.1⟩).1 - (pos' z).1)) * q.2 +
                  (-((pos' z).1 * (p ⟨j.1 + 1, hmem.2.1⟩).2 - (pos' z).2 * (p ⟨j.1 + 1, hmem.2.1⟩).1)) =
                  -orient (pos' z) (p ⟨j.1 + 1, hmem.2.1⟩) q := by
                simp only [orient]; ring
              linarith
            linarith [h_in.2.2])
  -- 4. Empty-face inequalities for `(v, w₀, w₁)` and `(v, w (d-1), w₀)`
  let p₁ := p ⟨1, by omega⟩
  let w₁ := w ⟨1, by omega⟩
  let F₄ := Finset.univ.filter (fun z : {u : V // u ≠ v} => z ≠ w₀ ∧ z ≠ w₁)
  obtain ⟨L₄, hL₄_pos, hL₄⟩ := h_list_of_finset F₄
    (fun z l => ∀ q : ℝ × ℝ, 0 < l.1 * q.1 + l.2.1 * q.2 + l.2.2 → 0 < orient q p₀ p₁ →
      ¬ InClosedTriangle (pos' z) q p₀ p₁)
    (fun z hz => by
      obtain ⟨hzw0, hzw1⟩ := (Finset.mem_filter.mp hz).2
      have h_not_seg : ¬ OnOpenSegment (pos' z) p₀ p₁ :=
        h_draw'.no_vertex_on_edge w₀ w₁ z (h_fan_edges ⟨1, by omega⟩ (by simp)) hzw0 hzw1
      by_cases hneg : orient (pos' z) p₀ p₁ < 0
      · exact ⟨(0, 0, 1), by norm_num, fun q _ _ h_in => by linarith [h_in.2.1]⟩
      · by_cases hpos : 0 < orient (pos' z) p₀ p₁
        · have h_rev : orient (pos' z) p₁ p₀ < 0 := by rw [orient_swap]; linarith
          refine ⟨(p₁.2 - (pos' z).2, -(p₁.1 - (pos' z).1),
              -((pos' z).1 * p₁.2 - (pos' z).2 * p₁.1)), ?_, ?_⟩
          · have : (p₁.2 - (pos' z).2) * p₀.1 + (-(p₁.1 - (pos' z).1)) * p₀.2 +
                (-((pos' z).1 * p₁.2 - (pos' z).2 * p₁.1)) = -orient (pos' z) p₁ p₀ := by
              simp only [orient]; ring
            linarith
          · intro q hq _ h_in
            have h_neg : orient (pos' z) p₁ q < 0 := by
              have : (p₁.2 - (pos' z).2) * q.1 + (-(p₁.1 - (pos' z).1)) * q.2 +
                  (-((pos' z).1 * p₁.2 - (pos' z).2 * p₁.1)) = -orient (pos' z) p₁ q := by
                simp only [orient]; ring
              linarith
            linarith [h_in.2.2]
        · have hor0 : orient (pos' z) p₀ p₁ = 0 := by linarith
          refine ⟨(0, 0, 1), by norm_num, fun q _ hq_or h_in => ?_⟩
          have h_sum : orient (pos' z) q p₀ + orient (pos' z) p₀ p₁ + orient (pos' z) p₁ q =
              orient q p₀ p₁ := by
            simp only [orient]; ring
          -- Since `pos' z` is on line `p₀ p₁` outside `[p₀, p₁]`, `orient (pos' z) q p₀ < 0 ∨ orient (pos' z) p₁ q < 0`
          have h_ne0 : pos' z ≠ p₀ := fun h => hzw0 (h_draw'.inj h)
          have h_ne1 : pos' z ≠ p₁ := fun h => hzw1 (h_draw'.inj h)
          have hp01_ne : p₀ ≠ p₁ := fun h =>
            (h_fan_edges ⟨1, by omega⟩ (by simp)).ne (h_draw'.inj h)
          obtain ⟨α, β, γ, ha, hb, hc⟩ := exists_separating_line_point_segment hp01_ne h_ne0 h_ne1 h_not_seg
          -- Actually, `orient (pos' z) q p₀` and `orient (pos' z) p₁ q` cannot both be `≥ 0`!
          -- Because `pos' z = p₀ + t (p₁ - p₀)` with `t < 0` or `t > 1`:
          let dx := p₁.1 - p₀.1
          let dy := p₁.2 - p₀.2
          have h_sq : 0 < dx * dx + dy * dy := by
            by_contra h
            have h1 : dx = 0 := by nlinarith
            have h2 : dy = 0 := by nlinarith
            exact hp01_ne (Prod.ext (by dsimp [dx] at h1; linarith) (by dsimp [dy] at h2; linarith))
          let t := (((pos' z).1 - p₀.1) * dx + ((pos' z).2 - p₀.2) * dy) / (dx * dx + dy * dy)
          have ht_mul : t * (dx * dx + dy * dy) = ((pos' z).1 - p₀.1) * dx + ((pos' z).2 - p₀.2) * dy :=
            div_mul_cancel₀ _ h_sq.ne'
          have hz_eq : pos' z = (p₀.1 + t * dx, p₀.2 + t * dy) := by
            ext
            · have hx : ((pos' z).1 - p₀.1) * (dx * dx + dy * dy) =
                  (((pos' z).1 - p₀.1) * dx + ((pos' z).2 - p₀.2) * dy) * dx := by
                have h_id : ((pos' z).1 - p₀.1) * (dx * dx + dy * dy) -
                    (((pos' z).1 - p₀.1) * dx + ((pos' z).2 - p₀.2) * dy) * dx =
                    -dy * orient (pos' z) p₀ p₁ := by simp only [orient, dx, dy]; ring
                rw [hor0, mul_zero] at h_id; linarith
              exact mul_right_cancel₀ h_sq.ne' (by linear_combination hx - dx * ht_mul)
            · have hy : ((pos' z).2 - p₀.2) * (dx * dx + dy * dy) =
                  (((pos' z).1 - p₀.1) * dx + ((pos' z).2 - p₀.2) * dy) * dy := by
                have h_id : ((pos' z).2 - p₀.2) * (dx * dx + dy * dy) -
                    (((pos' z).1 - p₀.1) * dx + ((pos' z).2 - p₀.2) * dy) * dy =
                    dx * orient (pos' z) p₀ p₁ := by simp only [orient, dx, dy]; ring
                rw [hor0, mul_zero] at h_id; linarith
              exact mul_right_cancel₀ h_sq.ne' (by linear_combination hy - dy * ht_mul)
          have h_or_q0 : orient (pos' z) q p₀ = t * orient q p₀ p₁ := by
            rw [hz_eq]; simp only [orient, dx, dy]; ring
          have h_or_1q : orient (pos' z) p₁ q = (1 - t) * orient q p₀ p₁ := by
            rw [hz_eq]; simp only [orient, dx, dy]; ring
          by_cases ht0 : t ≤ 0
          · have ht_lt : t < 0 := lt_of_le_of_ne ht0 (fun h => h_ne0 (by rw [hz_eq, h]; simp))
            have : orient (pos' z) q p₀ < 0 := by rw [h_or_q0]; exact mul_neg_of_neg_of_pos ht_lt hq_or
            linarith [h_in.1]
          · have ht1 : 1 ≤ t := by
              by_contra hlt
              exact h_not_seg ⟨t, lt_of_not_ge ht0, lt_of_not_ge hlt, hz_eq⟩
            have ht_gt : 1 < t := lt_of_le_of_ne ht1 (fun h => h_ne1 (by rw [hz_eq, ← h]; simp [dx, dy]))
            have : orient (pos' z) p₁ q < 0 := by
              rw [h_or_1q]; exact mul_neg_of_neg_of_pos (by linarith) hq_or
            linarith [h_in.2.2])
  let p_last := p ⟨d - 1, by omega⟩
  let w_last := w ⟨d - 1, by omega⟩
  let F₅ := Finset.univ.filter (fun z : {u : V // u ≠ v} => z ≠ w_last ∧ z ≠ w₀)
  obtain ⟨L₅, hL₅_pos, hL₅⟩ := h_list_of_finset F₅
    (fun z l => ∀ q : ℝ × ℝ, 0 < l.1 * q.1 + l.2.1 * q.2 + l.2.2 → 0 < orient q p_last p₀ →
      ¬ InClosedTriangle (pos' z) q p_last p₀)
    (fun z hz => by
      obtain ⟨hzw_last, hzw0⟩ := (Finset.mem_filter.mp hz).2
      have h_not_seg : ¬ OnOpenSegment (pos' z) p_last p₀ := by
        intro hseg
        apply h_draw'.no_vertex_on_edge w₀ w_last z (h_fan_edges ⟨d - 1, by omega⟩ (by simp; omega)) hzw0 hzw_last
        rcases hseg with ⟨t, ht0, ht1, ht⟩
        exact ⟨1 - t, by linarith, by linarith, by rw [ht]; ext <;> ring⟩
      by_cases hneg : orient (pos' z) p_last p₀ < 0
      · exact ⟨(0, 0, 1), by norm_num, fun q _ _ h_in => by linarith [h_in.2.1]⟩
      · by_cases hpos : 0 < orient (pos' z) p_last p₀
        · have h_rev : orient (pos' z) p₀ p_last < 0 := by rw [orient_swap]; linarith
          refine ⟨(-(p_last.2 - (pos' z).2), p_last.1 - (pos' z).1,
              (pos' z).1 * p_last.2 - (pos' z).2 * p_last.1), ?_, ?_⟩
          · have : (-(p_last.2 - (pos' z).2)) * p₀.1 + (p_last.1 - (pos' z).1) * p₀.2 +
                ((pos' z).1 * p_last.2 - (pos' z).2 * p_last.1) = -orient (pos' z) p₀ p_last := by
              simp only [orient]; ring
            linarith
          · intro q hq _ h_in
            have h_neg : orient (pos' z) q p_last < 0 := by
              have : (-(p_last.2 - (pos' z).2)) * q.1 + (p_last.1 - (pos' z).1) * q.2 +
                  ((pos' z).1 * p_last.2 - (pos' z).2 * p_last.1) = -orient (pos' z) q p_last := by
                simp only [orient]; ring
              linarith
            linarith [h_in.1]
        · have hor0 : orient (pos' z) p_last p₀ = 0 := by linarith
          refine ⟨(0, 0, 1), by norm_num, fun q _ hq_or h_in => ?_⟩
          have h_ne0 : pos' z ≠ p₀ := fun h => hzw0 (h_draw'.inj h)
          have h_ne1 : pos' z ≠ p_last := fun h => hzw_last (h_draw'.inj h)
          have hp01_ne : p_last ≠ p₀ := fun h =>
            (h_fan_edges ⟨d - 1, by omega⟩ (by simp; omega)).ne (h_draw'.inj h).symm
          let dx := p₀.1 - p_last.1
          let dy := p₀.2 - p_last.2
          have h_sq : 0 < dx * dx + dy * dy := by
            by_contra h
            have h1 : dx = 0 := by nlinarith
            have h2 : dy = 0 := by nlinarith
            exact hp01_ne (Prod.ext (by dsimp [dx] at h1; linarith) (by dsimp [dy] at h2; linarith))
          let t := (((pos' z).1 - p_last.1) * dx + ((pos' z).2 - p_last.2) * dy) / (dx * dx + dy * dy)
          have ht_mul : t * (dx * dx + dy * dy) = ((pos' z).1 - p_last.1) * dx + ((pos' z).2 - p_last.2) * dy :=
            div_mul_cancel₀ _ h_sq.ne'
          have hz_eq : pos' z = (p_last.1 + t * dx, p_last.2 + t * dy) := by
            ext
            · have hx : ((pos' z).1 - p_last.1) * (dx * dx + dy * dy) =
                  (((pos' z).1 - p_last.1) * dx + ((pos' z).2 - p_last.2) * dy) * dx := by
                have h_id : ((pos' z).1 - p_last.1) * (dx * dx + dy * dy) -
                    (((pos' z).1 - p_last.1) * dx + ((pos' z).2 - p_last.2) * dy) * dx =
                    -dy * orient (pos' z) p_last p₀ := by simp only [orient, dx, dy]; ring
                rw [hor0, mul_zero] at h_id; linarith
              exact mul_right_cancel₀ h_sq.ne' (by linear_combination hx - dx * ht_mul)
            · have hy : ((pos' z).2 - p_last.2) * (dx * dx + dy * dy) =
                  (((pos' z).1 - p_last.1) * dx + ((pos' z).2 - p_last.2) * dy) * dy := by
                have h_id : ((pos' z).2 - p_last.2) * (dx * dx + dy * dy) -
                    (((pos' z).1 - p_last.1) * dx + ((pos' z).2 - p_last.2) * dy) * dy =
                    dx * orient (pos' z) p_last p₀ := by simp only [orient, dx, dy]; ring
                rw [hor0, mul_zero] at h_id; linarith
              exact mul_right_cancel₀ h_sq.ne' (by linear_combination hy - dy * ht_mul)
          have h_or_ql : orient (pos' z) q p_last = t * orient q p_last p₀ := by
            rw [hz_eq]; simp only [orient, dx, dy]; ring
          have h_or_0q : orient (pos' z) p₀ q = (1 - t) * orient q p_last p₀ := by
            rw [hz_eq]; simp only [orient, dx, dy]; ring
          by_cases ht0 : t ≤ 0
          · have ht_lt : t < 0 := lt_of_le_of_ne ht0 (fun h => h_ne1 (by rw [hz_eq, h]; simp))
            have : orient (pos' z) q p_last < 0 := by
              rw [h_or_ql]; exact mul_neg_of_neg_of_pos ht_lt hq_or
            linarith [h_in.1]
          · have ht1 : 1 ≤ t := by
              by_contra hlt
              exact h_not_seg ⟨t, lt_of_not_ge ht0, lt_of_not_ge hlt, hz_eq⟩
            have ht_gt : 1 < t := lt_of_le_of_ne ht1 (fun h => h_ne0 (by rw [hz_eq, ← h]; simp [dx, dy]))
            have : orient (pos' z) p₀ q < 0 := by
              rw [h_or_0q]; exact mul_neg_of_neg_of_pos (by linarith) hq_or
            linarith [h_in.2.2])
  -- 5. Distinctness from `pos' z` for all `z ≠ w₀`
  let F₆ := Finset.univ.filter (fun z : {u : V // u ≠ v} => z ≠ w₀)
  obtain ⟨L₆, hL₆_pos, hL₆⟩ := h_list_of_finset F₆
    (fun z l => l.1 * (pos' z).1 + l.2.1 * (pos' z).2 + l.2.2 = 0)
    (fun z hz => by
      have hne : p₀ ≠ pos' z := fun h => (Finset.mem_filter.mp hz).2 (h_draw'.inj h).symm
      by_cases hx : p₀.1 ≠ (pos' z).1
      · rcases lt_or_gt_of_ne hx with hlt | hgt
        · exact ⟨(-1, 0, (pos' z).1), by linarith, by ring⟩
        · exact ⟨(1, 0, -(pos' z).1), by linarith, by ring⟩
      · have hy : p₀.2 ≠ (pos' z).2 := fun h => hne (Prod.ext (not_ne_iff.mp hx) h)
        rcases lt_or_gt_of_ne hy with hlt | hgt
        · exact ⟨(0, -1, (pos' z).2), by linarith, by ring⟩
        · exact ⟨(0, 1, -(pos' z).2), by linarith, by ring⟩)
  let L := L₁ ++ L₂ ++ L₃ ++ L₄ ++ L₅ ++ L₆
  have hL : ∀ l ∈ L, 0 < l.1 * p₀.1 + l.2.1 * p₀.2 + l.2.2 := by
    intro l hl
    simp only [L, List.mem_append] at hl
    rcases hl with ((((h | h) | h) | h) | h) | h
    · exact hL₁_pos l h
    · exact hL₂_pos l h
    · exact hL₃_pos l h
    · exact hL₄_pos l h
    · exact hL₅_pos l h
    · exact hL₆_pos l h
  obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁⟩ := exists_eps_of_linear_pos p₀ u ε₀ hε₀ L hL
  let ε := ε₁ / 2
  have hε_pos : 0 < ε := half_pos hε₁_pos
  have hε_lt1 : ε < ε₁ := half_lt_self hε₁_pos
  have hε_lt0 : ε < ε₀ := lt_of_lt_of_le hε_lt1 hε₁_le
  let q₀ := (p₀.1 + ε * u.1, p₀.2 + ε * u.2)
  have hq₀_L : ∀ l ∈ L, 0 < l.1 * q₀.1 + l.2.1 * q₀.2 + l.2.2 := hε₁ ε hε_pos hε_lt1
  have hq₀_ker : ∀ i : Fin d, 0 < orient q₀ (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) :=
    fun i => h_dir_fan ε hε_pos hε_lt0.le i
  obtain ⟨L_ker, hL_ker_pos, hL_ker⟩ :
      ∃ L_ker : List (ℝ × ℝ × ℝ),
        (∀ l ∈ L_ker, 0 < l.1 * q₀.1 + l.2.1 * q₀.2 + l.2.2) ∧
        (∀ i : Fin d, ∃ l ∈ L_ker, ∀ q : ℝ × ℝ,
          0 < l.1 * q.1 + l.2.1 * q.2 + l.2.2 →
          0 < orient q (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩)) := by
    have h_ker_pt : ∀ i : Fin d,
        ∃ l : ℝ × ℝ × ℝ, 0 < l.1 * q₀.1 + l.2.1 * q₀.2 + l.2.2 ∧
          ∀ q : ℝ × ℝ, 0 < l.1 * q.1 + l.2.1 * q.2 + l.2.2 →
            0 < orient q (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
      intro i
      let a := p i
      let b := p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩
      refine ⟨(-(b.2 - a.2), b.1 - a.1, a.1 * b.2 - a.2 * b.1), ?_, ?_⟩
      · have : (-(b.2 - a.2)) * q₀.1 + (b.1 - a.1) * q₀.2 + (a.1 * b.2 - a.2 * b.1) =
            orient q₀ a b := by simp only [orient]; ring
        rw [this]; exact hq₀_ker i
      · intro q hq
        have : (-(b.2 - a.2)) * q.1 + (b.1 - a.1) * q.2 + (a.1 * b.2 - a.2 * b.1) =
            orient q a b := by simp only [orient]; ring
        linarith
    have h_fin : ∀ s : Finset (Fin d),
        ∃ L_ker : List (ℝ × ℝ × ℝ),
          (∀ l ∈ L_ker, 0 < l.1 * q₀.1 + l.2.1 * q₀.2 + l.2.2) ∧
          (∀ i ∈ s, ∃ l ∈ L_ker, ∀ q : ℝ × ℝ,
            0 < l.1 * q.1 + l.2.1 * q.2 + l.2.2 →
            0 < orient q (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨[], by simp, by simp⟩
      | insert i s his ih =>
        obtain ⟨l, hl0, hlP⟩ := h_ker_pt i
        obtain ⟨L', hL'0, hL'P⟩ := ih
        refine ⟨l :: L', ?_, ?_⟩
        · intro l' hl'; rcases List.mem_cons.mp hl' with rfl | hlL; exact hl0; exact hL'0 l' hlL
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact ⟨l, List.mem_cons_self, hlP⟩
          · obtain ⟨l', hl'L, hl'P⟩ := hL'P j hj'
            exact ⟨l', List.mem_cons_of_mem _ hl'L, hl'P⟩
    obtain ⟨L_ker, hL_ker_pos, hL_ker⟩ := h_fin Finset.univ
    exact ⟨L_ker, hL_ker_pos, fun i => hL_ker i (Finset.mem_univ i)⟩
  let L' := L ++ L_ker
  have hL' : ∀ l ∈ L', 0 < l.1 * q₀.1 + l.2.1 * q₀.2 + l.2.2 := by
    intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact hq₀_L l h
    · exact hL_ker_pos l h
  let S := (Finset.univ.filter (fun iy : Fin d × {u : V // u ≠ v} => iy.2 ≠ w iy.1)).image
    (fun iy => (p iy.1, pos' iy.2))
  have hS : ∀ pq ∈ S, pq.1 ≠ pq.2 := by
    intro pq hpq
    rcases Finset.mem_image.mp hpq with ⟨⟨i, y⟩, hiy, rfl⟩
    exact fun h => (Finset.mem_filter.mp hiy).2 (h_draw'.inj h).symm
  obtain ⟨δ, _, hpᵥ_L', hpᵥ_S⟩ := exists_parabola_avoid_lines q₀ L' hL' S hS
  let pᵥ := (q₀.1 + δ, q₀.2 + δ ^ 2)
  have hpᵥ_L : ∀ l ∈ L, 0 < l.1 * pᵥ.1 + l.2.1 * pᵥ.2 + l.2.2 :=
    fun l hl => hpᵥ_L' l (List.mem_append_left _ hl)
  have hpᵥ_ker : ∀ i : Fin d, 0 < orient pᵥ (p i) (p ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    intro i
    obtain ⟨l, hl_mem, hlP⟩ := hL_ker i
    exact hlP pᵥ (hpᵥ_L' l (List.mem_append_right _ hl_mem))
  have hpᵥ_avoid : ∀ (i : Fin d) (y : {u : V // u ≠ v}), y ≠ w i → orient pᵥ (p i) (pos' y) ≠ 0 := by
    intro i y hy
    apply hpᵥ_S (p i, pos' y)
    exact Finset.mem_image.mpr ⟨(i, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩
  -- `pᵥ` lies in `InOpenTriangle p₀ (p j) (p (j+1))` for some `1 ≤ j, j + 1 < d`
  have hpᵥ_in_fan : ∃ j : ℕ, ∃ (_hj1 : 1 ≤ j) (_hj2 : j + 1 < d),
      InOpenTriangle pᵥ p₀ (p ⟨j, by omega⟩) (p ⟨j + 1, by omega⟩) := by
    have h1_pos : 0 < orient pᵥ p₀ p₁ := by
      have h0 := hpᵥ_ker ⟨0, by omega⟩
      have h_next : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
        Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
      rw [h_next] at h0; exact h0
    have hlast_pos : 0 < orient pᵥ p_last p₀ := by
      have h0 := hpᵥ_ker ⟨d - 1, by omega⟩
      have h_next : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
        Fin.ext (by simp [show d - 1 + 1 = d by omega])
      rw [h_next] at h0; exact h0
    have h_ind : ∀ m : ℕ, 1 ≤ m → m ≤ d - 1 →
        (∀ r, 1 ≤ r → r ≤ m → 0 < orient pᵥ p₀ (p ⟨r % d, Nat.mod_lt _ (by omega)⟩)) ∨
        (∃ j : ℕ, 1 ≤ j ∧ j + 1 ≤ m ∧
          0 < orient pᵥ p₀ (p ⟨j % d, Nat.mod_lt _ (by omega)⟩) ∧
          orient pᵥ p₀ (p ⟨(j + 1) % d, Nat.mod_lt _ (by omega)⟩) < 0) := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ m' ih =>
        by_cases hm'0 : m' = 0
        · subst hm'0
          left; intro r hr1 hr2
          have hr_eq : r = 1 := by omega
          subst hr_eq
          have h_mod : (⟨1 % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [h_mod]; exact h1_pos
        · rcases ih (by omega) (by omega) with h_all | h_ex
          · have h_ne : orient pᵥ p₀ (p ⟨(m' + 1) % d, Nat.mod_lt _ (by omega)⟩) ≠ 0 := by
              apply hpᵥ_avoid ⟨0, by omega⟩ (w ⟨(m' + 1) % d, Nat.mod_lt _ (by omega)⟩)
              intro h
              have := Fin.mk.inj (hw_inj h)
              rw [Nat.mod_eq_of_lt (by omega)] at this
              omega
            rcases lt_or_gt_of_ne h_ne with h_neg | h_pos
            · right; refine ⟨m', by omega, le_rfl, h_all m' (by omega) le_rfl, h_neg⟩
            · left; intro r hr1 hr2
              rcases eq_or_lt_of_le hr2 with rfl | hr_lt
              · exact h_pos
              · exact h_all r hr1 (by omega)
          · right; rcases h_ex with ⟨j, hj1, hj2, hjp, hjn⟩
            exact ⟨j, hj1, by omega, hjp, hjn⟩
    rcases h_ind (d - 1) (by omega) le_rfl with h_all | ⟨j, hj1, hj2, hjp, hjn⟩
    · exfalso
      have := h_all (d - 1) (by omega) le_rfl
      have h_mod : (⟨(d - 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h_mod] at this
      rw [orient_swap] at hlast_pos; linarith
    · have hj_ker := hpᵥ_ker ⟨j, by omega⟩
      have h_next : (⟨(j + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨j + 1, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      have h_mod_j : (⟨j % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨j, by omega⟩ :=
        Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h_mod_j] at hjp
      rw [h_next] at hj_ker hjn
      refine ⟨j, hj1, by omega, hjp, hj_ker, ?_⟩
      rw [orient_swap]; linarith
  have h_edge_not_in_face := edge_not_in_face h_draw'
  have h_fan_faces_disj : ∀ (a b : ℕ) (ha1 : 1 ≤ a) (ha2 : a + 1 < d) (hb1 : 1 ≤ b) (hb2 : b + 1 < d),
      a ≠ b → ∀ q : ℝ × ℝ,
      InOpenTriangle q p₀ (p ⟨a, by omega⟩) (p ⟨a + 1, by omega⟩) →
      ¬ InOpenTriangle q p₀ (p ⟨b, by omega⟩) (p ⟨b + 1, by omega⟩) :=
    fun a b ha1 ha2 hb1 hb2 hab q hqa hqb =>
      fan_faces_disj h_draw' hd3 w hw_inj h_fan_edges h_fan_faces h_tri
        (fun f hf => (T'.faces_valid f hf).2.2.2) a b ha1 ha2 hb1 hb2 hab q hqa hqb
  obtain ⟨j₀, hj₀1, hj₀2, hpᵥ_in_j₀⟩ := hpᵥ_in_fan
  -- Signs of `orient pᵥ p₀ (p k)` relative to `j₀`, and containment of `(pᵥ, p i)` in the fan
  have h_sign_up : ∀ k : ℕ, j₀ < k → ∀ (hk2 : k < d), orient pᵥ p₀ (p ⟨k, hk2⟩) < 0 := by
    intro k hk1 hk2
    have h_ne : orient pᵥ p₀ (p ⟨k, hk2⟩) ≠ 0 := by
      apply hpᵥ_avoid ⟨0, by omega⟩ (w ⟨k, hk2⟩)
      intro h; have := Fin.mk.inj (hw_inj h); omega
    rcases lt_or_gt_of_ne h_ne with h | h_pos
    · exact h
    · exfalso
      by_cases hk_j : k = j₀ + 1
      · have hk_eq : k = j₀ + 1 := hk_j
        rw [show (⟨k, hk2⟩ : Fin d) = ⟨j₀ + 1, hj₀2⟩ from Fin.ext hk_eq] at h_pos
        rw [orient_swap] at h_pos; linarith [hpᵥ_in_j₀.2.2]
      · by_cases hk_last : k = d - 1
        · have hk_eq : k = d - 1 := hk_last
          rw [show (⟨k, hk2⟩ : Fin d) = ⟨d - 1, by omega⟩ from Fin.ext hk_eq] at h_pos
          have h0 := hpᵥ_ker ⟨d - 1, by omega⟩
          have h_next : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [show d - 1 + 1 = d by omega])
          rw [h_next, orient_swap] at h0; linarith
        · have hk_d2 : k = d - 2 := by omega
          have h_in_d2 : InOpenTriangle pᵥ p₀ (p ⟨d - 2, by omega⟩) (p ⟨d - 1, by omega⟩) := by
            have h1 : 0 < orient pᵥ p₀ (p ⟨d - 2, by omega⟩) := by
              rw [show (⟨d - 2, by omega⟩ : Fin d) = ⟨k, hk2⟩ from Fin.ext hk_d2.symm]; exact h_pos
            have h2 := hpᵥ_ker ⟨d - 2, by omega⟩
            have h_next2 : (⟨(d - 2 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨d - 1, by omega⟩ :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rw [h_next2] at h2
            have h3 := hpᵥ_ker ⟨d - 1, by omega⟩
            have h_next3 : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
              Fin.ext (by simp [show d - 1 + 1 = d by omega])
            rw [h_next3] at h3
            exact ⟨h1, h2, h3⟩
          rw [show (⟨d - 1, by omega⟩ : Fin d) = ⟨d - 2 + 1, by omega⟩ from Fin.ext (by dsimp; omega)] at h_in_d2
          exact h_fan_faces_disj j₀ (d - 2) hj₀1 hj₀2 (by omega) (by omega) (by omega)
            pᵥ hpᵥ_in_j₀ h_in_d2
  have h_sign_down : ∀ k : ℕ, 1 ≤ k → ∀ (hk2 : k ≤ j₀), 0 < orient pᵥ p₀ (p ⟨k, by omega⟩) := by
    intro k hk1 hk2
    have h_ne : orient pᵥ p₀ (p ⟨k, by omega⟩) ≠ 0 := by
      apply hpᵥ_avoid ⟨0, by omega⟩ (w ⟨k, by omega⟩)
      intro h; have := Fin.mk.inj (hw_inj h); omega
    rcases lt_or_gt_of_ne h_ne with h_neg | h
    · exfalso
      by_cases hk_j : k = j₀
      · have hk_eq : k = j₀ := hk_j
        rw [show (⟨k, by omega⟩ : Fin d) = ⟨j₀, by omega⟩ from Fin.ext hk_eq] at h_neg
        linarith [hpᵥ_in_j₀.1]
      · by_cases hk_1 : k = 1
        · have hk_eq : k = 1 := hk_1
          rw [show (⟨k, by omega⟩ : Fin d) = ⟨1, by omega⟩ from Fin.ext hk_eq] at h_neg
          have h0 := hpᵥ_ker ⟨0, by omega⟩
          have h_next : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
          rw [h_next] at h0; linarith
        · have hk_2 : k = 2 := by omega
          have h_in_1 : InOpenTriangle pᵥ p₀ (p ⟨1, by omega⟩) (p ⟨2, by omega⟩) := by
            have h1 := hpᵥ_ker ⟨0, by omega⟩
            have h_next1 : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
            rw [h_next1] at h1
            have h2 := hpᵥ_ker ⟨1, by omega⟩
            have h_next2 : (⟨(1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨2, by omega⟩ :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 2 < d)])
            rw [h_next2] at h2
            have h3 : 0 < orient pᵥ (p ⟨2, by omega⟩) p₀ := by
              rw [show (⟨2, by omega⟩ : Fin d) = ⟨k, by omega⟩ from Fin.ext hk_2.symm]
              rw [orient_swap]; exact neg_pos.mpr h_neg
            exact ⟨h1, h2, h3⟩
          exact h_fan_faces_disj j₀ 1 hj₀1 hj₀2 (by omega) (by omega) (by omega)
            pᵥ hpᵥ_in_j₀ h_in_1
    · exact h
  have h_fan_seg_up := fan_seg_up hd3 p h_tri pᵥ hpᵥ_ker j₀ hj₀1 hj₀2 hpᵥ_in_j₀ h_sign_up
  have h_fan_seg_down := fan_seg_down hd3 p h_tri pᵥ hpᵥ_ker j₀ hj₀1 hj₀2 hpᵥ_in_j₀ h_sign_down
  have h_fan_seg_union : ∀ (i : Fin d) (t : ℝ), 0 < t → t < 1 →
      let q := (pᵥ.1 + t * ((p i).1 - pᵥ.1), pᵥ.2 + t * ((p i).2 - pᵥ.2))
      ∃ k : ℕ, ∃ (_hk1 : 1 ≤ k) (_hk2 : k + 1 < d),
        InClosedTriangle q p₀ (p ⟨k, by omega⟩) (p ⟨k + 1, by omega⟩) := by
    intro i t ht0 ht1
    by_cases hi0 : i.1 = 0
    · refine ⟨j₀, hj₀1, hj₀2, ?_⟩
      have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]; change InClosedTriangle _ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩)
      have h_cl_pᵥ : InClosedTriangle pᵥ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) :=
        ⟨le_of_lt hpᵥ_in_j₀.1, le_of_lt hpᵥ_in_j₀.2.1, le_of_lt hpᵥ_in_j₀.2.2⟩
      have h_cl_0 : InClosedTriangle p₀ p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) :=
        ⟨by simp [orient], le_of_lt (h_tri j₀ hj₀1 hj₀2), by simp [orient]⟩
      refine ⟨?_, ?_, ?_⟩ <;> rw [orient_linear_comb]
      · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.1) (mul_nonneg (le_of_lt ht0) h_cl_0.1)
      · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.1) (mul_nonneg (le_of_lt ht0) h_cl_0.2.1)
      · exact add_nonneg (mul_nonneg (by linarith) h_cl_pᵥ.2.2) (mul_nonneg (le_of_lt ht0) h_cl_0.2.2)
    · by_cases hi_le : i.1 ≤ j₀
      · exact h_fan_seg_down i.1 (by omega) hi_le (p i) ⟨1, zero_le_one, le_rfl, by ext <;> ring⟩
          t (le_of_lt ht0) (le_of_lt ht1)
      · exact h_fan_seg_up i.1 (by omega) i.2 (p i) ⟨1, zero_le_one, le_rfl, by ext <;> ring⟩
          t (le_of_lt ht0) (le_of_lt ht1)
  let pos : V → ℝ × ℝ := fun x => if hx : x = v then pᵥ else pos' ⟨x, hx⟩
  refine ⟨pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `inj`
    intro x y hxy
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · simp only [pos, hx, hy, ↓reduceDIte] at hxy
      exfalso
      by_cases hy0 : (⟨y, hy⟩ : {u : V // u ≠ v}) = w₀
      · rw [hy0] at hxy
        have h0 := hpᵥ_ker ⟨0, by omega⟩
        have h_next : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
        rw [h_next] at h0
        change orient pᵥ p₀ p₁ > 0 at h0
        rw [hxy] at h0; simp [orient, p₀, p, w₀] at h0
      · obtain ⟨l, hl_mem, hl0⟩ := hL₆ ⟨y, hy⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy0⟩)
        have hl_pos := hpᵥ_L l (by simp [L, hl_mem])
        rw [hxy] at hl_pos; linarith
    · simp only [pos, hx, hy, ↓reduceDIte] at hxy
      exfalso
      by_cases hx0 : (⟨x, hx⟩ : {u : V // u ≠ v}) = w₀
      · rw [hx0] at hxy
        have h0 := hpᵥ_ker ⟨0, by omega⟩
        have h_next : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
        rw [h_next] at h0
        change orient pᵥ p₀ p₁ > 0 at h0
        rw [← hxy] at h0; simp [orient, p₀, p, w₀] at h0
      · obtain ⟨l, hl_mem, hl0⟩ := hL₆ ⟨x, hx⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0⟩)
        have hl_pos := hpᵥ_L l (by simp [L, hl_mem])
        rw [← hxy] at hl_pos; linarith
    · simp only [pos, hx, hy, ↓reduceDIte] at hxy
      exact Subtype.ext_iff.mp (h_draw'.inj hxy)
  · -- `disj`
    intro u₁ v₁ u₂ v₂ h12 h34 hne
    -- Helper: `(v, w i)` vs `(a, b)` where `T.G.Adj a b` (`a, b ≠ v`)
    have h_w0_i : ∀ (j : Fin d) (y : {u : V // u ≠ v}),
        j.1 ≠ 0 → y ≠ w₀ → y ≠ w j → T.G.Adj w₀.1 y.1 →
        OpenSegmentsDisjoint pᵥ (p j) p₀ (pos' y) := by
      intro j y hj0 hy0 hyj hadj_wy
      have hadj_wy' : T'.G.Adj w₀ y := h_edges' w₀ y hadj_wy
      intro t₁ t₂ ht10 ht11 ht20 ht21 heq
      let q := (pᵥ.1 + t₁ * ((p j).1 - pᵥ.1), pᵥ.2 + t₁ * ((p j).2 - pᵥ.2))
      have hq_eq : q = (p₀.1 + t₂ * ((pos' y).1 - p₀.1),
          p₀.2 + t₂ * ((pos' y).2 - p₀.2)) := heq
      by_cases hy_fan : ∃ k : Fin d, y = w k
      · obtain ⟨k, rfl⟩ := hy_fan
        have hk0 : k.1 ≠ 0 := fun h => hy0 (by have : k = ⟨0, by omega⟩ := Fin.ext h; rw [this])
        have hkj : k ≠ j := fun h => hyj (by rw [h])
        have hk_edge : k.1 = 1 ∨ k.1 = d - 1 := by
          by_contra h_mid
          push Not at h_mid
          exact h_no_diag k.1 (by omega) (by omega) hadj_wy
        have h_closed : ∀ (a b : ℝ × ℝ),
            (∀ N : ℕ, ∃ n ≥ N,
              let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
              0 ≤ orient (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2)) a b) →
            0 ≤ orient q a b := by
          intro a b h_all
          by_contra h_neg
          push Not at h_neg
          let C := |orient (p j) a b - orient pᵥ a b| + 1
          obtain ⟨N, hN⟩ := exists_nat_gt ((1 - t₁) * C / (-orient q a b))
          obtain ⟨n, hn, h_nn⟩ := h_all N
          let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
          have hn_ge : (N : ℝ) ≤ n := by exact_mod_cast hn
          have h_lin : orient (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2)) a b =
              orient q a b + ((1 - t₁) / ((n : ℝ) + 2)) * (orient (p j) a b - orient pᵥ a b) := by
            dsimp [q, s]; rw [orient_linear_comb, orient_linear_comb]; ring
          dsimp only [s] at h_nn
          rw [h_lin] at h_nn
          have h_abs : orient (p j) a b - orient pᵥ a b ≤ C := by
            have := le_abs_self (orient (p j) a b - orient pᵥ a b); dsimp [C]; linarith
          have h_mul : ((1 - t₁) / ((n : ℝ) + 2)) * C < -orient q a b := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            have h1 : (1 - t₁) * C < (N : ℝ) * (-orient q a b) :=
              (div_lt_iff₀ (by linarith)).mp hN
            nlinarith
          have h_le : ((1 - t₁) / ((n : ℝ) + 2)) * (orient (p j) a b - orient pᵥ a b) ≤
              ((1 - t₁) / ((n : ℝ) + 2)) * C :=
            mul_le_mul_of_nonneg_left h_abs (by positivity)
          linarith
        rcases hk_edge with hk1 | hk_last
        · have hk_eq : k = ⟨1, by omega⟩ := Fin.ext hk1
          rw [hk_eq] at hq_eq
          have hpᵥ_or : 0 < orient pᵥ p₀ p₁ := by
            have h0 := hpᵥ_ker ⟨0, by omega⟩
            have h_next : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
              Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
            rw [h_next] at h0; exact h0
          have hq_or0 : orient q p₀ p₁ = 0 := by
            rw [hq_eq]; simp only [orient]; ring
          have hpi_neg : orient (p j) p₀ p₁ < 0 := by
            have : orient q p₀ p₁ = (1 - t₁) * orient pᵥ p₀ p₁ + t₁ * orient (p j) p₀ p₁ := by
              dsimp [q]; rw [orient_linear_comb]
            dsimp [p₁, p] at this
            rw [hq_or0] at this
            nlinarith
          have h_q'_in : ∀ n : ℕ, ∃ r : ℕ, ∃ (_hr2 : 2 ≤ r) (hrd : r + 1 < d),
              let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
              InClosedTriangle (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2))
                p₀ (p ⟨r, by omega⟩) (p ⟨r + 1, hrd⟩) := by
            intro n
            let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
            have hs0 : 0 < s := by
              have : 0 < (1 - t₁) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
              linarith
            have hs1 : s < 1 := by
              have : (1 - t₁) / ((n : ℝ) + 2) < 1 - t₁ := by
                rw [div_lt_iff₀ (by positivity)]
                have : (1 : ℝ) < (n : ℝ) + 2 := by linarith
                nlinarith
              linarith
            obtain ⟨r, hr1, hr2, hr_in⟩ := h_fan_seg_union j s hs0 hs1
            have hr_ne1 : r ≠ 1 := by
              intro hr1'
              subst hr1'
              have h_neg : orient (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2)) p₀ p₁ < 0 := by
                rw [orient_linear_comb]
                have h_lin : (1 - t₁) * orient pᵥ p₀ p₁ + t₁ * orient (p j) p₀ p₁ = 0 := by
                  have : orient q p₀ p₁ = (1 - t₁) * orient pᵥ p₀ p₁ + t₁ * orient (p j) p₀ p₁ := by
                    dsimp [q]; rw [orient_linear_comb]
                  linarith
                have h_diff : (1 - s) * orient pᵥ p₀ p₁ + s * orient (p j) p₀ p₁ =
                    ((1 - t₁) * orient pᵥ p₀ p₁ + t₁ * orient (p j) p₀ p₁) +
                    ((1 - t₁) / ((n : ℝ) + 2)) * (orient (p j) p₀ p₁ - orient pᵥ p₀ p₁) := by
                  dsimp [s]; ring
                rw [h_diff, h_lin, zero_add]
                exact mul_neg_of_pos_of_neg (div_pos (by linarith) (by positivity)) (by linarith)
              linarith [hr_in.1]
            exact ⟨r, by omega, hr2, hr_in⟩
          have h_q_in_r : ∃ r : ℕ, ∃ (_hr2 : 2 ≤ r) (hrd : r + 1 < d),
              InClosedTriangle q p₀ (p ⟨r, by omega⟩) (p ⟨r + 1, hrd⟩) := by
            by_cases h_inf2 : ∀ N : ℕ, ∃ n ≥ N, ∃ h2 : 2 + 1 < d,
                let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
                InClosedTriangle (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2))
                  p₀ (p ⟨2, by omega⟩) (p ⟨2 + 1, h2⟩)
            · obtain ⟨_, _, h2, _⟩ := h_inf2 0
              refine ⟨2, le_rfl, h2, ?_⟩
              exact ⟨h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf2 N; exact ⟨n, hn, h_in.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf2 N; exact ⟨n, hn, h_in.2.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf2 N; exact ⟨n, hn, h_in.2.2⟩)⟩
            · push Not at h_inf2
              obtain ⟨N₀, hN₀⟩ := h_inf2
              have h_inf3 : ∀ N : ℕ, ∃ n ≥ N, ∃ h3 : 3 + 1 < d,
                  let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
                  InClosedTriangle (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2))
                    p₀ (p ⟨3, by omega⟩) (p ⟨3 + 1, h3⟩) := by
                intro N
                obtain ⟨r, hr2, hr_lt, hr_in⟩ := h_q'_in (max N N₀)
                have hr3 : r = 3 := by
                  by_contra hr_ne
                  have : r = 2 := by omega
                  subst this
                  exact hN₀ (max N N₀) (le_max_right _ _) hr_lt hr_in
                subst hr3
                exact ⟨max N N₀, le_max_left _ _, hr_lt, hr_in⟩
              obtain ⟨_, _, h3, _⟩ := h_inf3 0
              refine ⟨3, by omega, h3, ?_⟩
              exact ⟨h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf3 N; exact ⟨n, hn, h_in.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf3 N; exact ⟨n, hn, h_in.2.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf3 N; exact ⟨n, hn, h_in.2.2⟩)⟩
          obtain ⟨r, hr2, hrd, hq_in_r⟩ := h_q_in_r
          have h1_not : w₁ ∉ ({w₀, w ⟨r, by omega⟩, w ⟨r + 1, hrd⟩} : Finset {u : V // u ≠ v}) := by
            intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · have := Fin.mk.inj (hw_inj h); omega
            · have := Fin.mk.inj (hw_inj h); omega
            · have := Fin.mk.inj (hw_inj h); omega
          have hfr := h_fan_faces r (by omega) hrd
          have hfv := (T'.faces_valid _ hfr).2.2.2
          exact h_edge_not_in_face w₀ (w ⟨r, by omega⟩) (w ⟨r + 1, hrd⟩) w₁
            (h_tri r (by omega) hrd) hfv.1 hfv.2.1 hfv.2.2
            (fun z hz => h_draw'.empty_faces _ hfr z (by convert hz))
            (h_fan_edges ⟨1, by omega⟩ (by simp)) h1_not t₂ ht20 (le_of_lt ht21)
            (by rw [← hq_eq]; exact hq_in_r)
        · have hk_eq : k = ⟨d - 1, by omega⟩ := Fin.ext hk_last
          rw [hk_eq] at hq_eq
          have hpᵥ_or : 0 < orient pᵥ p_last p₀ := by
            have h0 := hpᵥ_ker ⟨d - 1, by omega⟩
            have h_next : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
              Fin.ext (by simp [show d - 1 + 1 = d by omega])
            rw [h_next] at h0; exact h0
          have hq_or0 : orient q p_last p₀ = 0 := by
            rw [hq_eq]; simp only [orient]; ring
          have hpi_neg : orient (p j) p_last p₀ < 0 := by
            have : orient q p_last p₀ = (1 - t₁) * orient pᵥ p_last p₀ + t₁ * orient (p j) p_last p₀ := by
              dsimp [q]; rw [orient_linear_comb]
            dsimp [p₀, p_last, p] at hq_or0 this
            rw [hq_or0] at this; nlinarith
          have h_q'_in : ∀ n : ℕ, ∃ r : ℕ, ∃ (_hr1 : 1 ≤ r) (hrd : r + 1 < d - 1),
              let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
              InClosedTriangle (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2))
                p₀ (p ⟨r, by omega⟩) (p ⟨r + 1, by omega⟩) := by
            intro n
            let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
            have hs0 : 0 < s := by
              have : 0 < (1 - t₁) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
              linarith
            have hs1 : s < 1 := by
              have : (1 - t₁) / ((n : ℝ) + 2) < 1 - t₁ := by
                rw [div_lt_iff₀ (by positivity)]
                have : (1 : ℝ) < (n : ℝ) + 2 := by linarith
                nlinarith
              linarith
            obtain ⟨r, hr1, hr2, hr_in⟩ := h_fan_seg_union j s hs0 hs1
            have hr_ne_last : r + 1 ≠ d - 1 := by
              intro hr1'
              have h_neg : orient (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2)) p_last p₀ < 0 := by
                rw [orient_linear_comb]
                have h_lin : (1 - t₁) * orient pᵥ p_last p₀ + t₁ * orient (p j) p_last p₀ = 0 := by
                  have : orient q p_last p₀ = (1 - t₁) * orient pᵥ p_last p₀ + t₁ * orient (p j) p_last p₀ := by
                    dsimp [q]; rw [orient_linear_comb]
                  linarith
                have h_diff : (1 - s) * orient pᵥ p_last p₀ + s * orient (p j) p_last p₀ =
                    ((1 - t₁) * orient pᵥ p_last p₀ + t₁ * orient (p j) p_last p₀) +
                    ((1 - t₁) / ((n : ℝ) + 2)) * (orient (p j) p_last p₀ - orient pᵥ p_last p₀) := by
                  dsimp [s]; ring
                rw [h_diff, h_lin, zero_add]
                exact mul_neg_of_pos_of_neg (div_pos (by linarith) (by positivity)) (by linarith)
              have h_nonneg := hr_in.2.2
              have : p ⟨r + 1, by omega⟩ = p_last := by
                dsimp [p_last]; congr 1; exact Fin.ext hr1'
              rw [this] at h_nonneg; linarith
            exact ⟨r, hr1, by omega, hr_in⟩
          have h_q_in_r : ∃ r : ℕ, ∃ (_hr1 : 1 ≤ r) (hrd : r + 1 < d - 1),
              InClosedTriangle q p₀ (p ⟨r, by omega⟩) (p ⟨r + 1, by omega⟩) := by
            by_cases h_inf1 : ∀ N : ℕ, ∃ n ≥ N, ∃ h1 : 1 + 1 < d - 1,
                let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
                InClosedTriangle (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2))
                  p₀ (p ⟨1, by omega⟩) (p ⟨1 + 1, by omega⟩)
            · obtain ⟨_, _, h1, _⟩ := h_inf1 0
              refine ⟨1, le_rfl, h1, ?_⟩
              exact ⟨h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf1 N; exact ⟨n, hn, h_in.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf1 N; exact ⟨n, hn, h_in.2.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf1 N; exact ⟨n, hn, h_in.2.2⟩)⟩
            · push Not at h_inf1
              obtain ⟨N₀, hN₀⟩ := h_inf1
              have h_inf2 : ∀ N : ℕ, ∃ n ≥ N, ∃ h2 : 2 + 1 < d - 1,
                  let s := t₁ + (1 - t₁) / ((n : ℝ) + 2)
                  InClosedTriangle (pᵥ.1 + s * ((p j).1 - pᵥ.1), pᵥ.2 + s * ((p j).2 - pᵥ.2))
                    p₀ (p ⟨2, by omega⟩) (p ⟨2 + 1, by omega⟩) := by
                intro N
                obtain ⟨r, hr1, hr_lt, hr_in⟩ := h_q'_in (max N N₀)
                have hr2 : r = 2 := by
                  by_contra hr_ne
                  have : r = 1 := by omega
                  subst this
                  exact hN₀ (max N N₀) (le_max_right _ _) hr_lt hr_in
                subst hr2
                exact ⟨max N N₀, le_max_left _ _, hr_lt, hr_in⟩
              obtain ⟨_, _, h2, _⟩ := h_inf2 0
              refine ⟨2, by omega, h2, ?_⟩
              exact ⟨h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf2 N; exact ⟨n, hn, h_in.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf2 N; exact ⟨n, hn, h_in.2.1⟩),
                     h_closed _ _ (fun N => by obtain ⟨n, hn, _, h_in⟩ := h_inf2 N; exact ⟨n, hn, h_in.2.2⟩)⟩
          obtain ⟨r, hr1, hrd, hq_in_r⟩ := h_q_in_r
          have hlast_not : w_last ∉ ({w₀, w ⟨r, by omega⟩, w ⟨r + 1, by omega⟩} : Finset {u : V // u ≠ v}) := by
            intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h | h
            · have := Fin.mk.inj (hw_inj h); omega
            · have := Fin.mk.inj (hw_inj h); omega
            · have := Fin.mk.inj (hw_inj h); omega
          have hfr := h_fan_faces r hr1 (by omega)
          have hfv := (T'.faces_valid _ hfr).2.2.2
          exact h_edge_not_in_face w₀ (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩) w_last
            (h_tri r hr1 (by omega)) hfv.1 hfv.2.1 hfv.2.2
            (fun z hz => h_draw'.empty_faces _ hfr z (by convert hz))
            (h_fan_edges ⟨d - 1, by omega⟩ (by simp; omega)) hlast_not t₂ ht20 (le_of_lt ht21)
            (by rw [← hq_eq]; exact hq_in_r)
      · push Not at hy_fan
        obtain ⟨r, hr1, hrd, hq_in_r⟩ := h_fan_seg_union j t₁ ht10 ht11
        have hy_not : y ∉ ({w₀, w ⟨r, by omega⟩, w ⟨r + 1, by omega⟩} : Finset {u : V // u ≠ v}) := by
          intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact hy_fan ⟨0, by omega⟩ h
          · exact hy_fan ⟨r, by omega⟩ h
          · exact hy_fan ⟨r + 1, by omega⟩ h
        have hfr := h_fan_faces r hr1 hrd
        have hfv := (T'.faces_valid _ hfr).2.2.2
        exact h_edge_not_in_face w₀ (w ⟨r, by omega⟩) (w ⟨r + 1, by omega⟩) y
          (h_tri r hr1 hrd) hfv.1 hfv.2.1 hfv.2.2
          (fun z hz => h_draw'.empty_faces _ hfr z (by convert hz))
          hadj_wy' hy_not t₂ ht20 (le_of_lt ht21) (by rw [← hq_eq]; exact hq_in_r)
    have h_v_vs_other : ∀ (i : Fin d) (a b : {u : V // u ≠ v}),
        T.G.Adj a.1 b.1 → OpenSegmentsDisjoint pᵥ (p i) (pos' a) (pos' b) := by
      intro i a b hab_T
      have hab' : T'.G.Adj a b := h_edges' a b hab_T
      by_cases haw0 : a = w₀
      · subst haw0
        have hbw0 : b ≠ w₀ := hab'.ne.symm
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq]; change OpenSegmentsDisjoint pᵥ p₀ p₀ (pos' b)
          have h_or : orient pᵥ p₀ (pos' b) ≠ 0 := by
            dsimp [p₀]; exact hpᵥ_avoid ⟨0, by omega⟩ b hbw0
          exact openSegmentsDisjoint_of_noncollinear h_or
        · by_cases hbi : b = w i
          · rw [hbi]
            have h_or : orient pᵥ (p i) p₀ ≠ 0 := by
              dsimp [p₀]; exact hpᵥ_avoid i w₀ (fun h => hi0 (congr_arg Fin.val (hw_inj h.symm)))
            intro t₁ t₂ ht10 ht11 ht20 ht21 heq
            exact openSegmentsDisjoint_of_noncollinear h_or t₁ (1 - t₂) ht10 ht11
              (by linarith) (by linarith) (by
                have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; ext <;> linarith)
          · exact h_w0_i i b hi0 hbw0 hbi hab_T
      · by_cases hbw0 : b = w₀
        · subst hbw0
          have haw0' : a ≠ w₀ := hab'.ne
          by_cases hi0 : i.1 = 0
          · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
            rw [hi_eq]; change OpenSegmentsDisjoint pᵥ p₀ (pos' a) p₀
            have h_or : orient pᵥ p₀ (pos' a) ≠ 0 := by
              dsimp [p₀]; exact hpᵥ_avoid ⟨0, by omega⟩ a haw0'
            intro t₁ t₂ ht10 ht11 ht20 ht21 heq
            exact openSegmentsDisjoint_of_noncollinear h_or t₁ (1 - t₂)
              ht10 ht11 (by linarith) (by linarith) (by
                have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; ext <;> linarith)
          · by_cases hai : a = w i
            · rw [hai]
              have h_or : orient pᵥ (p i) p₀ ≠ 0 := by
                dsimp [p₀]; exact hpᵥ_avoid i w₀ (fun h => hi0 (congr_arg Fin.val (hw_inj h.symm)))
              intro t₁ t₂ ht10 ht11 ht20 ht21 heq
              exact openSegmentsDisjoint_of_noncollinear h_or t₁ t₂
                ht10 ht11 ht20 ht21 (by
                  have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; dsimp [p, p₀] at *; ext <;> linarith)
            · intro t₁ t₂ ht10 ht11 ht20 ht21 heq
              exact h_w0_i i a hi0 haw0' hai hab_T.symm t₁ (1 - t₂) ht10 ht11
                (by linarith) (by linarith) (by have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; ext <;> linarith)
        · by_cases hai : a = w i
          · rw [hai]
            have hbi : b ≠ w i := fun h => hab'.ne (hai.trans h.symm)
            exact openSegmentsDisjoint_of_noncollinear (hpᵥ_avoid i b hbi)
          · by_cases hbi : b = w i
            · rw [hbi]
              have hai' : a ≠ w i := fun h => hab'.ne (h.trans hbi.symm)
              intro t₁ t₂ ht10 ht11 ht20 ht21 heq
              exact openSegmentsDisjoint_of_noncollinear (hpᵥ_avoid i a hai') t₁ (1 - t₂)
                ht10 ht11 (by linarith) (by linarith) (by have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; ext <;> linarith)
            · by_cases hi0 : i.1 = 0
              · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
                rw [hi_eq]
                obtain ⟨l, hl_mem, hl1, hl2⟩ := hL₁ (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab', haw0, hbw0⟩)
                intro t₁ t₂ ht10 ht11 ht20 ht21 heq
                have h1 := (Prod.ext_iff.mp heq).1
                have h2 := (Prod.ext_iff.mp heq).2
                dsimp only [p, p₀] at h1 h2 hl1 hl2
                have hpv := hpᵥ_L l (by simp [L, hl_mem])
                have hp0 := hL₁_pos l hl_mem
                have hz_pos : 0 < l.1 * (pᵥ.1 + t₁ * ((pos' (w ⟨0, by omega⟩)).1 - pᵥ.1)) +
                    l.2.1 * (pᵥ.2 + t₁ * ((pos' (w ⟨0, by omega⟩)).2 - pᵥ.2)) + l.2.2 := by
                  have : l.1 * (pᵥ.1 + t₁ * ((pos' (w ⟨0, by omega⟩)).1 - pᵥ.1)) +
                      l.2.1 * (pᵥ.2 + t₁ * ((pos' (w ⟨0, by omega⟩)).2 - pᵥ.2)) + l.2.2 =
                      (1 - t₁) * (l.1 * pᵥ.1 + l.2.1 * pᵥ.2 + l.2.2) +
                      t₁ * (l.1 * p₀.1 + l.2.1 * p₀.2 + l.2.2) := by
                    dsimp [p₀, p, w₀]; ring
                  linarith [mul_pos (sub_pos.mpr ht11) hpv, mul_pos ht10 hp0]
                have hz_neg : l.1 * ((pos' a).1 + t₂ * ((pos' b).1 - (pos' a).1)) +
                    l.2.1 * ((pos' a).2 + t₂ * ((pos' b).2 - (pos' a).2)) + l.2.2 < 0 := by
                  have : l.1 * ((pos' a).1 + t₂ * ((pos' b).1 - (pos' a).1)) +
                      l.2.1 * ((pos' a).2 + t₂ * ((pos' b).2 - (pos' a).2)) + l.2.2 =
                      (1 - t₂) * (l.1 * (pos' a).1 + l.2.1 * (pos' a).2 + l.2.2) +
                      t₂ * (l.1 * (pos' b).1 + l.2.1 * (pos' b).2 + l.2.2) := by ring
                  linarith [mul_pos (sub_pos.mpr ht21) (neg_pos.mpr hl1), mul_pos ht20 (neg_pos.mpr hl2)]
                rw [h1, h2] at hz_pos; linarith
              · obtain ⟨l, hl_mem, hli, hl1, hl2⟩ := hL₂ (i, (a, b))
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0, hab', haw0, hbw0, hai, hbi⟩)
                intro t₁ t₂ ht10 ht11 ht20 ht21 heq
                have h1 := (Prod.ext_iff.mp heq).1
                have h2 := (Prod.ext_iff.mp heq).2
                dsimp only at h1 h2 hl1 hl2
                have hpv := hpᵥ_L l (by simp [L, hl_mem])
                have hz_pos : 0 < l.1 * (pᵥ.1 + t₁ * ((p i).1 - pᵥ.1)) +
                    l.2.1 * (pᵥ.2 + t₁ * ((p i).2 - pᵥ.2)) + l.2.2 := by
                  have : l.1 * (pᵥ.1 + t₁ * ((p i).1 - pᵥ.1)) +
                      l.2.1 * (pᵥ.2 + t₁ * ((p i).2 - pᵥ.2)) + l.2.2 =
                      (1 - t₁) * (l.1 * pᵥ.1 + l.2.1 * pᵥ.2 + l.2.2) +
                      t₁ * (l.1 * (p i).1 + l.2.1 * (p i).2 + l.2.2) := by ring
                  linarith [mul_pos (sub_pos.mpr ht11) hpv, mul_pos ht10 hli]
                have hz_neg : l.1 * ((pos' a).1 + t₂ * ((pos' b).1 - (pos' a).1)) +
                    l.2.1 * ((pos' a).2 + t₂ * ((pos' b).2 - (pos' a).2)) + l.2.2 < 0 := by
                  have : l.1 * ((pos' a).1 + t₂ * ((pos' b).1 - (pos' a).1)) +
                      l.2.1 * ((pos' a).2 + t₂ * ((pos' b).2 - (pos' a).2)) + l.2.2 =
                      (1 - t₂) * (l.1 * (pos' a).1 + l.2.1 * (pos' a).2 + l.2.2) +
                      t₂ * (l.1 * (pos' b).1 + l.2.1 * (pos' b).2 + l.2.2) := by ring
                  linarith [mul_pos (sub_pos.mpr ht21) (neg_pos.mpr hl1), mul_pos ht20 (neg_pos.mpr hl2)]
                rw [h1, h2] at hz_pos; linarith
    by_cases hu1 : u₁ = v <;> by_cases hv1 : v₁ = v <;> by_cases hu2 : u₂ = v <;> by_cases hv2 : v₂ = v
    · exact absurd (hu1.trans hv1.symm) h12.ne
    · exact absurd (hu1.trans hv1.symm) h12.ne
    · exact absurd (hu1.trans hv1.symm) h12.ne
    · exact absurd (hu1.trans hv1.symm) h12.ne
    · exact absurd (hu2.trans hv2.symm) h34.ne
    · -- `u₁ = v, v₁ ≠ v, u₂ = v, v₂ ≠ v`
      have h1_nbr : v₁ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu1 ▸ h12)
      have h2_nbr : v₂ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu2 ▸ h34)
      rw [h_nbr] at h1_nbr h2_nbr
      rcases Finset.mem_image.mp h1_nbr with ⟨i₁, _, hi1⟩
      rcases Finset.mem_image.mp h2_nbr with ⟨i₂, _, hi2⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h1_eq : (⟨v₁, hv1⟩ : {u : V // u ≠ v}) = w i₁ := Subtype.ext hi1.symm
      have h2_eq : (⟨v₂, hv2⟩ : {u : V // u ≠ v}) = w i₂ := Subtype.ext hi2.symm
      have h12_ne : w i₁ ≠ w i₂ := fun h => by
        apply hne; rw [← h1_eq, ← h2_eq] at h
        have : v₁ = v₂ := Subtype.ext_iff.mp h
        rw [hu1, hu2, this]
      rw [h1_eq, h2_eq]
      have h_or : orient (pos' (w i₁)) pᵥ (pos' (w i₂)) ≠ 0 := by
        intro h; apply hpᵥ_avoid i₁ (w i₂) h12_ne.symm
        dsimp [p]; simp only [orient] at h ⊢; linarith
      exact fun t₁ t₂ ht10 ht11 ht20 ht21 heq =>
        openSegmentsDisjoint_of_noncollinear h_or (1 - t₁) t₂
          (sub_pos.mpr ht11) (sub_lt_self 1 ht10) ht20 ht21 (by
            have h1 := (Prod.ext_iff.mp heq).1
            have h2 := (Prod.ext_iff.mp heq).2
            exact Prod.ext (by linear_combination h1) (by linear_combination h2))
    · -- `u₁ = v, v₁ ≠ v, u₂ ≠ v, v₂ = v`
      have h1_nbr : v₁ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu1 ▸ h12)
      have h2_nbr : u₂ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv2 ▸ h34.symm)
      rw [h_nbr] at h1_nbr h2_nbr
      rcases Finset.mem_image.mp h1_nbr with ⟨i₁, _, hi1⟩
      rcases Finset.mem_image.mp h2_nbr with ⟨i₂, _, hi2⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h1_eq : (⟨v₁, hv1⟩ : {u : V // u ≠ v}) = w i₁ := Subtype.ext hi1.symm
      have h2_eq : (⟨u₂, hu2⟩ : {u : V // u ≠ v}) = w i₂ := Subtype.ext hi2.symm
      have h12_ne : w i₁ ≠ w i₂ := fun h => by
        apply hne; rw [← h1_eq, ← h2_eq] at h
        have : v₁ = u₂ := Subtype.ext_iff.mp h
        rw [hu1, hv2, this, Sym2.eq_swap]
      rw [h1_eq, h2_eq]
      have h_or : orient (pos' (w i₁)) pᵥ (pos' (w i₂)) ≠ 0 := by
        intro h; apply hpᵥ_avoid i₁ (w i₂) h12_ne.symm
        dsimp [p]; simp only [orient] at h ⊢; linarith
      exact fun t₁ t₂ ht10 ht11 ht20 ht21 heq =>
        openSegmentsDisjoint_of_noncollinear h_or (1 - t₁) (1 - t₂)
          (sub_pos.mpr ht11) (sub_lt_self 1 ht10) (sub_pos.mpr ht21) (sub_lt_self 1 ht20) (by
            have h1 := (Prod.ext_iff.mp heq).1
            have h2 := (Prod.ext_iff.mp heq).2
            exact Prod.ext (by linear_combination h1) (by linear_combination h2))
    · -- `u₁ = v, v₁ ≠ v, u₂ ≠ v, v₂ ≠ v`
      have h1_nbr : v₁ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu1 ▸ h12)
      rw [h_nbr] at h1_nbr
      rcases Finset.mem_image.mp h1_nbr with ⟨i₁, _, hi1⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h1_eq : (⟨v₁, hv1⟩ : {u : V // u ≠ v}) = w i₁ := Subtype.ext hi1.symm
      rw [h1_eq]
      exact h_v_vs_other i₁ ⟨u₂, hu2⟩ ⟨v₂, hv2⟩ h34
    · exact absurd (hu2.trans hv2.symm) h34.ne
    · -- `u₁ ≠ v, v₁ = v, u₂ = v, v₂ ≠ v`
      have h1_nbr : u₁ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv1 ▸ h12.symm)
      have h2_nbr : v₂ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu2 ▸ h34)
      rw [h_nbr] at h1_nbr h2_nbr
      rcases Finset.mem_image.mp h1_nbr with ⟨i₁, _, hi1⟩
      rcases Finset.mem_image.mp h2_nbr with ⟨i₂, _, hi2⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h1_eq : (⟨u₁, hu1⟩ : {u : V // u ≠ v}) = w i₁ := Subtype.ext hi1.symm
      have h2_eq : (⟨v₂, hv2⟩ : {u : V // u ≠ v}) = w i₂ := Subtype.ext hi2.symm
      have h12_ne : w i₁ ≠ w i₂ := fun h => by
        apply hne; rw [← h1_eq, ← h2_eq] at h
        have : u₁ = v₂ := Subtype.ext_iff.mp h
        rw [hv1, hu2, this, Sym2.eq_swap]
      rw [h1_eq, h2_eq]
      have h_or : orient (pos' (w i₁)) pᵥ (pos' (w i₂)) ≠ 0 := by
        intro h; apply hpᵥ_avoid i₁ (w i₂) h12_ne.symm
        dsimp [p]; simp only [orient] at h ⊢; linarith
      exact openSegmentsDisjoint_of_noncollinear h_or
    · -- `u₁ ≠ v, v₁ = v, u₂ ≠ v, v₂ = v`
      have h1_nbr : u₁ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv1 ▸ h12.symm)
      have h2_nbr : u₂ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv2 ▸ h34.symm)
      rw [h_nbr] at h1_nbr h2_nbr
      rcases Finset.mem_image.mp h1_nbr with ⟨i₁, _, hi1⟩
      rcases Finset.mem_image.mp h2_nbr with ⟨i₂, _, hi2⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h1_eq : (⟨u₁, hu1⟩ : {u : V // u ≠ v}) = w i₁ := Subtype.ext hi1.symm
      have h2_eq : (⟨u₂, hu2⟩ : {u : V // u ≠ v}) = w i₂ := Subtype.ext hi2.symm
      have h12_ne : w i₁ ≠ w i₂ := fun h => by
        apply hne; rw [← h1_eq, ← h2_eq] at h
        have : u₁ = u₂ := Subtype.ext_iff.mp h
        rw [hv1, hv2, this]
      rw [h1_eq, h2_eq]
      have h_or : orient (pos' (w i₁)) pᵥ (pos' (w i₂)) ≠ 0 := by
        intro h; apply hpᵥ_avoid i₁ (w i₂) h12_ne.symm
        dsimp [p]; simp only [orient] at h ⊢; linarith
      exact fun t₁ t₂ ht10 ht11 ht20 ht21 heq =>
        openSegmentsDisjoint_of_noncollinear h_or t₁ (1 - t₂) ht10 ht11
          (sub_pos.mpr ht21) (sub_lt_self 1 ht20) (by
            have h1 := (Prod.ext_iff.mp heq).1
            have h2 := (Prod.ext_iff.mp heq).2
            exact Prod.ext (by linear_combination h1) (by linear_combination h2))
    · -- `u₁ ≠ v, v₁ = v, u₂ ≠ v, v₂ ≠ v`
      have h1_nbr : u₁ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv1 ▸ h12.symm)
      rw [h_nbr] at h1_nbr
      rcases Finset.mem_image.mp h1_nbr with ⟨i₁, _, hi1⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h1_eq : (⟨u₁, hu1⟩ : {u : V // u ≠ v}) = w i₁ := Subtype.ext hi1.symm
      rw [h1_eq]
      intro t₁ t₂ ht10 ht11 ht20 ht21 heq
      exact h_v_vs_other i₁ ⟨u₂, hu2⟩ ⟨v₂, hv2⟩ h34 (1 - t₁) t₂ (by linarith) (by linarith)
        ht20 ht21 (by have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; ext <;> linarith)
    · exact absurd (hu2.trans hv2.symm) h34.ne
    · -- `u₁ ≠ v, v₁ ≠ v, u₂ = v, v₂ ≠ v`
      have h2_nbr : v₂ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hu2 ▸ h34)
      rw [h_nbr] at h2_nbr
      rcases Finset.mem_image.mp h2_nbr with ⟨i₂, _, hi2⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h2_eq : (⟨v₂, hv2⟩ : {u : V // u ≠ v}) = w i₂ := Subtype.ext hi2.symm
      rw [h2_eq]
      exact openSegmentsDisjoint_symm (h_v_vs_other i₂ ⟨u₁, hu1⟩ ⟨v₁, hv1⟩ h12)
    · -- `u₁ ≠ v, v₁ ≠ v, u₂ ≠ v, v₂ = v`
      have h2_nbr : u₂ ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hv2 ▸ h34.symm)
      rw [h_nbr] at h2_nbr
      rcases Finset.mem_image.mp h2_nbr with ⟨i₂, _, hi2⟩
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      have h2_eq : (⟨u₂, hu2⟩ : {u : V // u ≠ v}) = w i₂ := Subtype.ext hi2.symm
      rw [h2_eq]
      intro t₁ t₂ ht10 ht11 ht20 ht21 heq
      exact h_v_vs_other i₂ ⟨u₁, hu1⟩ ⟨v₁, hv1⟩ h12 (1 - t₂) t₁ (by linarith) (by linarith)
        ht10 ht11 (by have h1 := (Prod.ext_iff.mp heq).1; have h2 := (Prod.ext_iff.mp heq).2; ext <;> linarith)
    · -- `u₁, v₁, u₂, v₂ ≠ v`
      simp only [pos, hu1, hv1, hu2, hv2, ↓reduceDIte]
      exact h_draw'.disj ⟨u₁, hu1⟩ ⟨v₁, hv1⟩ ⟨u₂, hu2⟩ ⟨v₂, hv2⟩
        (h_edges' _ _ h12) (h_edges' _ _ h34) (by
          intro h; apply hne; rw [Sym2.eq_iff] at h ⊢
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩
          · right; exact ⟨Subtype.ext_iff.mp ha, Subtype.ext_iff.mp hb⟩)
  · -- `pos_orient`
    intro f hf
    by_cases hvf : v ∈ ({f.1, f.2.1, f.2.2} : Finset V)
    · obtain ⟨i, hi⟩ := h_faces_v f hf hvf
      rw [hi]
      have hv1 : (w i).1 ≠ v := (w i).2
      have hv2 : (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 ≠ v :=
        (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).2
      simp only [pos, ↓reduceDIte, hv1, hv2]
      exact hpᵥ_ker i
    · obtain ⟨_, h1, h2, h3, hf'⟩ := h_faces_not_v f hf hvf
      simp only [pos, h1, h2, h3, ↓reduceDIte]
      exact h_draw'.pos_orient _ hf'
  · -- `empty_faces`
    intro f hf z hz
    by_cases hvf : v ∈ ({f.1, f.2.1, f.2.2} : Finset V)
    · obtain ⟨i, hi⟩ := h_faces_v f hf hvf
      rw [hi] at hz ⊢
      have hzv : z ≠ v := fun h => hz (by simp [h])
      have hv1 : (w i).1 ≠ v := (w i).2
      have hv2 : (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1 ≠ v :=
        (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).2
      simp only [pos, ↓reduceDIte, hv1, hv2, hzv]
      have hz_not : (⟨z, hzv⟩ : {u : V // u ≠ v}) ∉
          ({w i, w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩} : Finset {u : V // u ≠ v}) := by
        intro hmem; apply hz
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
        rcases hmem with h | h <;> simp [h]
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        have h_next : (⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [hi0, Nat.mod_eq_of_lt (by omega : 1 < d)])
        rw [h_next, hi_eq] at hz_not
        have h_w1 : (⟨(w i).1, hv1⟩ : {u : V // u ≠ v}) = w₀ := Subtype.ext (by simp [hi_eq, w₀])
        have h_w2 : (⟨(w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1, hv2⟩ : {u : V // u ≠ v}) = w ⟨1, by omega⟩ :=
          Subtype.ext (congr_arg Subtype.val (congr_arg w h_next))
        rw [h_w1, h_w2]
        obtain ⟨l, hl_mem, hlP⟩ := hL₄ ⟨z, hzv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz_not; exact hz_not (Or.inl h),
          fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz_not; exact hz_not (Or.inr h)⟩)
        have h0 := hpᵥ_ker ⟨0, by omega⟩
        have h_next' : (⟨(0 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨1, by omega⟩ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : 1 < d)])
        rw [h_next'] at h0
        exact hlP pᵥ (hpᵥ_L l (by simp [L, hl_mem])) h0
      · by_cases hilast : i.1 = d - 1
        · have hi_eq : i = ⟨d - 1, by omega⟩ := Fin.ext hilast
          have h_next : (⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [hilast, show d - 1 + 1 = d by omega])
          rw [h_next] at hz_not
          rw [show w i = w ⟨d - 1, by omega⟩ from congr_arg w hi_eq] at hz_not
          have h_w1 : (⟨(w i).1, hv1⟩ : {u : V // u ≠ v}) = w ⟨d - 1, by omega⟩ := Subtype.ext (by simp [hi_eq])
          have h_w2 : (⟨(w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1, hv2⟩ : {u : V // u ≠ v}) = w₀ :=
            Subtype.ext (congr_arg Subtype.val (congr_arg w h_next))
          rw [h_w1, h_w2]
          obtain ⟨l, hl_mem, hlP⟩ := hL₅ ⟨z, hzv⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz_not; exact hz_not (Or.inl h),
            fun h => by simp only [Finset.mem_insert, Finset.mem_singleton] at hz_not; exact hz_not (Or.inr h)⟩)
          have h0 := hpᵥ_ker ⟨d - 1, by omega⟩
          have h_next' : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, by omega⟩ :=
            Fin.ext (by simp [show d - 1 + 1 = d by omega])
          rw [h_next'] at h0
          exact hlP pᵥ (hpᵥ_L l (by simp [L, hl_mem])) h0
        · have hi1 : 1 ≤ i.1 := by omega
          have hi2 : i.1 + 1 < d := by omega
          have h_next : (⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨i.1 + 1, hi2⟩ :=
            Fin.ext (Nat.mod_eq_of_lt hi2)
          rw [h_next] at hz_not
          have h_w1 : (⟨(w i).1, hv1⟩ : {u : V // u ≠ v}) = w i := Subtype.ext rfl
          have h_w2 : (⟨(w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩).1, hv2⟩ : {u : V // u ≠ v}) = w ⟨i.1 + 1, hi2⟩ :=
            Subtype.ext (congr_arg Subtype.val (congr_arg w h_next))
          rw [h_w1, h_w2]
          by_cases hzw0 : (⟨z, hzv⟩ : {u : V // u ≠ v}) = w₀
          · rw [hzw0]
            intro h_in
            by_cases hi_le : i.1 ≤ j₀
            · have h_pos : 0 < orient pᵥ p₀ (p i) := by convert h_sign_down i.1 hi1 hi_le
              have h_neg : orient p₀ pᵥ (p i) < 0 := by simp only [orient] at h_pos ⊢; linarith
              linarith [h_in.1]
            · have h_neg := h_sign_up (i.1 + 1) (by omega) hi2
              have h_neg' : orient p₀ (p ⟨i.1 + 1, hi2⟩) pᵥ < 0 := by rw [← orient_cyclic]; exact h_neg
              linarith [h_in.2.2]
          · obtain ⟨l, hl_mem, hlP⟩ := hL₃ (i, ⟨z, hzv⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2, by
                intro hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
                rcases hmem with h | h | h
                · exact hzw0 h
                · exact hz_not (by simp [h])
                · exact hz_not (by simp [h, h_next])⟩)
            have h_res := hlP pᵥ (hpᵥ_L l (by simp [L, hl_mem]))
            dsimp [p] at h_res; rw [h_next] at h_res; exact h_res
    · -- `v ∉ f`
      obtain ⟨h_not_fan, h1, h2, h3, hf'⟩ := h_faces_not_v f hf hvf
      by_cases hzv : z = v
      · simp only [pos, hzv, ↓reduceDIte, h1, h2, h3]
        intro h_in
        have hf_or : 0 < orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) :=
          h_draw'.pos_orient _ hf'
        have h_ne_j₀ : ({⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩} : Finset {u : V // u ≠ v}) ≠
            {w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} := by
          intro heq; apply h_not_fan
          refine ⟨j₀, hj₀1, hj₀2, ?_⟩
          have heq' := congr_arg (Finset.image Subtype.val) heq
          simpa [Finset.image_insert, Finset.image_singleton, w₀] using heq'
        have h_exists_vout : ∃ v_out ∈ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v}),
            v_out ∉ ({⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩} : Finset {u : V // u ≠ v}) := by
          by_contra h_none; push Not at h_none
          have hsub : ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset _) ⊆
              ({⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩} : Finset _) := h_none
          have hne1 : w₀ ≠ w ⟨j₀, by omega⟩ := fun h => by
            dsimp [w₀] at h; have := congr_arg Fin.val (hw_inj h); dsimp at this; omega
          have hne2 : w ⟨j₀, by omega⟩ ≠ w ⟨j₀ + 1, by omega⟩ := fun h => by
            have := congr_arg Fin.val (hw_inj h); dsimp at this; omega
          have hne3 : w ⟨j₀ + 1, by omega⟩ ≠ w₀ := fun h => by
            dsimp [w₀] at h; have := congr_arg Fin.val (hw_inj h); dsimp at this; omega
          have hc1 : ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v}).card = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne3.symm]),
                Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton]
          have hc2 : ({⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩} : Finset {u : V // u ≠ v}).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) (by simp)))
          exact h_ne_j₀ (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        obtain ⟨v_out, hv_fan, hv_not_f⟩ := h_exists_vout
        have hv_not_in : ¬ InClosedTriangle (pos' v_out)
            (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) :=
          h_draw'.empty_faces _ hf' v_out (by convert hv_not_f)
        -- `pᵥ` cannot lie on a vertex or open edge of `f` (handled by `L₆` and `L₁`/`hpᵥ_avoid`),
        -- so `pᵥ ∈ InOpenTriangle f`, and `boundary_point_on_segment_of_inside_outside` gives `m ∈ (pᵥ, pos' v_out) ⊆ InOpenTriangle j₀` on `∂f`,
        -- contradicting `h_draw'.empty_faces`, `h_draw'.disj`, `h_draw'.no_vertex_on_edge`!
        have hpᵥ_open_f : InOpenTriangle pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) := by
          have hpᵥ_not_vtx : ∀ u ∈ ({⟨f.1, h1⟩, ⟨f.2.1, h2⟩, ⟨f.2.2, h3⟩} : Finset {u : V // u ≠ v}),
              pᵥ ≠ pos' u := by
            intro u _ heq
            by_cases hu0 : u = w₀
            · rw [hu0] at heq; rw [heq] at hpᵥ_in_j₀; dsimp [InOpenTriangle, p₀, p, w₀] at hpᵥ_in_j₀; simp [orient] at hpᵥ_in_j₀
            · obtain ⟨l, hl_mem, hl0⟩ := hL₆ u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0⟩)
              have := hpᵥ_L l (by simp [L, hl_mem]); rw [heq] at this; linarith
          have hpᵥ_not_edge : ∀ u₁ u₂ : {u : V // u ≠ v}, T'.G.Adj u₁ u₂ →
              ¬ OnOpenSegment pᵥ (pos' u₁) (pos' u₂) := by
            intro u₁ u₂ hadj hseg
            by_cases hu1 : u₁ = w₀
            · subst hu1
              have h_or0 : orient pᵥ p₀ (pos' u₂) = 0 := by
                rcases hseg with ⟨t, _, _, ht⟩; rw [ht]; simp only [orient]; ring
              exact hpᵥ_avoid ⟨0, by omega⟩ u₂ hadj.ne.symm h_or0
            · by_cases hu2 : u₂ = w₀
              · subst hu2
                have h_or0 : orient pᵥ p₀ (pos' u₁) = 0 := by
                  rcases hseg with ⟨t, _, _, ht⟩; rw [ht]; simp only [orient]; ring
                exact hpᵥ_avoid ⟨0, by omega⟩ u₁ hadj.ne h_or0
              · obtain ⟨l, hl_mem, hl1, hl2⟩ := hL₁ (u₁, u₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, hu1, hu2⟩)
                have hl_pos := hpᵥ_L l (by simp [L, hl_mem])
                rcases hseg with ⟨t, ht0, ht1, ht⟩; rw [ht] at hl_pos
                have : l.1 * ((pos' u₁).1 + t * ((pos' u₂).1 - (pos' u₁).1)) +
                    l.2.1 * ((pos' u₁).2 + t * ((pos' u₂).2 - (pos' u₁).2)) + l.2.2 =
                    (1 - t) * (l.1 * (pos' u₁).1 + l.2.1 * (pos' u₁).2 + l.2.2) +
                    t * (l.1 * (pos' u₂).1 + l.2.1 * (pos' u₂).2 + l.2.2) := by ring
                rw [this] at hl_pos
                linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - t) (le_of_lt hl1),
                  mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0) (le_of_lt hl2)]
          have hfv := (T'.faces_valid _ hf').2.2.2
          refine ⟨lt_of_le_of_ne h_in.1 ?_, lt_of_le_of_ne h_in.2.1 ?_, lt_of_le_of_ne h_in.2.2 ?_⟩
          · intro h0
            have h_sum : orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) +
                orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) =
                orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) := by
              have : orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) +
                  orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) +
                  orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) =
                  orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) := by simp only [orient]; ring
              linarith
            let t' := orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) / orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩)
            have ht'0 : 0 ≤ t' := div_nonneg h_in.2.2 (le_of_lt hf_or)
            have ht'1 : t' ≤ 1 := by dsimp [t']; rw [div_le_one hf_or]; linarith [h_in.2.1]
            have hp_eq : pᵥ = ((pos' ⟨f.1, h1⟩).1 + t' * ((pos' ⟨f.2.1, h2⟩).1 - (pos' ⟨f.1, h1⟩).1),
                (pos' ⟨f.1, h1⟩).2 + t' * ((pos' ⟨f.2.1, h2⟩).2 - (pos' ⟨f.1, h1⟩).2)) := by
              ext
              · have hx : (pᵥ.1 - (pos' ⟨f.1, h1⟩).1) * orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) =
                    orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) * ((pos' ⟨f.2.1, h2⟩).1 - (pos' ⟨f.1, h1⟩).1) := by
                  have : (pᵥ.1 - (pos' ⟨f.1, h1⟩).1) * orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) -
                      orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) * ((pos' ⟨f.2.1, h2⟩).1 - (pos' ⟨f.1, h1⟩).1) =
                      ((pos' ⟨f.2.2, h3⟩).1 - (pos' ⟨f.1, h1⟩).1) * orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) := by simp only [orient]; ring
                  rw [← h0, mul_zero] at this; linarith
                dsimp [t']; field_simp [hf_or.ne']; linarith
              · have hy : (pᵥ.2 - (pos' ⟨f.1, h1⟩).2) * orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) =
                    orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) * ((pos' ⟨f.2.1, h2⟩).2 - (pos' ⟨f.1, h1⟩).2) := by
                  have : (pᵥ.2 - (pos' ⟨f.1, h1⟩).2) * orient (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) -
                      orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) * ((pos' ⟨f.2.1, h2⟩).2 - (pos' ⟨f.1, h1⟩).2) =
                      ((pos' ⟨f.2.2, h3⟩).2 - (pos' ⟨f.1, h1⟩).2) * orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) := by simp only [orient]; ring
                  rw [← h0, mul_zero] at this; linarith
                dsimp [t']; field_simp [hf_or.ne']; linarith
            by_cases ht0 : t' = 0
            · exact hpᵥ_not_vtx ⟨f.1, h1⟩ (by simp) (by rw [hp_eq, ht0]; simp)
            · by_cases ht1 : t' = 1
              · exact hpᵥ_not_vtx ⟨f.2.1, h2⟩ (by simp) (by rw [hp_eq, ht1]; simp)
              · exact hpᵥ_not_edge ⟨f.1, h1⟩ ⟨f.2.1, h2⟩ hfv.1 ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0), lt_of_le_of_ne ht'1 ht1, hp_eq⟩
          · intro h0
            have hf_or' : 0 < orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) := by rw [← orient_cyclic]; exact hf_or
            have h_sum : orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) +
                orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) =
                orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) := by
              have : orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) +
                  orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) +
                  orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) =
                  orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) := by simp only [orient]; ring
              linarith
            let t' := orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) / orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩)
            have ht'0 : 0 ≤ t' := div_nonneg h_in.1 (le_of_lt hf_or')
            have ht'1 : t' ≤ 1 := by dsimp [t']; rw [div_le_one hf_or']; linarith [h_in.2.2]
            have hp_eq : pᵥ = ((pos' ⟨f.2.1, h2⟩).1 + t' * ((pos' ⟨f.2.2, h3⟩).1 - (pos' ⟨f.2.1, h2⟩).1),
                (pos' ⟨f.2.1, h2⟩).2 + t' * ((pos' ⟨f.2.2, h3⟩).2 - (pos' ⟨f.2.1, h2⟩).2)) := by
              ext
              · have hx : (pᵥ.1 - (pos' ⟨f.2.1, h2⟩).1) * orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) =
                    orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) * ((pos' ⟨f.2.2, h3⟩).1 - (pos' ⟨f.2.1, h2⟩).1) := by
                  have : (pᵥ.1 - (pos' ⟨f.2.1, h2⟩).1) * orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) -
                      orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) * ((pos' ⟨f.2.2, h3⟩).1 - (pos' ⟨f.2.1, h2⟩).1) =
                      ((pos' ⟨f.1, h1⟩).1 - (pos' ⟨f.2.1, h2⟩).1) * orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) := by simp only [orient]; ring
                  rw [← h0, mul_zero] at this; linarith
                dsimp [t']; field_simp [hf_or'.ne']; linarith
              · have hy : (pᵥ.2 - (pos' ⟨f.2.1, h2⟩).2) * orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) =
                    orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) * ((pos' ⟨f.2.2, h3⟩).2 - (pos' ⟨f.2.1, h2⟩).2) := by
                  have : (pᵥ.2 - (pos' ⟨f.2.1, h2⟩).2) * orient (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) -
                      orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) * ((pos' ⟨f.2.2, h3⟩).2 - (pos' ⟨f.2.1, h2⟩).2) =
                      ((pos' ⟨f.1, h1⟩).2 - (pos' ⟨f.2.1, h2⟩).2) * orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) := by simp only [orient]; ring
                  rw [← h0, mul_zero] at this; linarith
                dsimp [t']; field_simp [hf_or'.ne']; linarith
            by_cases ht0 : t' = 0
            · exact hpᵥ_not_vtx ⟨f.2.1, h2⟩ (by simp) (by rw [hp_eq, ht0]; simp)
            · by_cases ht1 : t' = 1
              · exact hpᵥ_not_vtx ⟨f.2.2, h3⟩ (by simp) (by rw [hp_eq, ht1]; simp)
              · exact hpᵥ_not_edge ⟨f.2.1, h2⟩ ⟨f.2.2, h3⟩ hfv.2.1 ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0), lt_of_le_of_ne ht'1 ht1, hp_eq⟩
          · intro h0
            have hf_or' : 0 < orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) := by rw [orient_cyclic]; exact hf_or
            have h_sum : orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) +
                orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) =
                orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) := by
              have : orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) +
                  orient pᵥ (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) +
                  orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) =
                  orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) := by simp only [orient]; ring
              linarith
            let t' := orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) / orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩)
            have ht'0 : 0 ≤ t' := div_nonneg h_in.2.1 (le_of_lt hf_or')
            have ht'1 : t' ≤ 1 := by dsimp [t']; rw [div_le_one hf_or']; linarith [h_in.1]
            have hp_eq : pᵥ = ((pos' ⟨f.2.2, h3⟩).1 + t' * ((pos' ⟨f.1, h1⟩).1 - (pos' ⟨f.2.2, h3⟩).1),
                (pos' ⟨f.2.2, h3⟩).2 + t' * ((pos' ⟨f.1, h1⟩).2 - (pos' ⟨f.2.2, h3⟩).2)) := by
              ext
              · have hx : (pᵥ.1 - (pos' ⟨f.2.2, h3⟩).1) * orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) =
                    orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) * ((pos' ⟨f.1, h1⟩).1 - (pos' ⟨f.2.2, h3⟩).1) := by
                  have : (pᵥ.1 - (pos' ⟨f.2.2, h3⟩).1) * orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) -
                      orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) * ((pos' ⟨f.1, h1⟩).1 - (pos' ⟨f.2.2, h3⟩).1) =
                      ((pos' ⟨f.2.1, h2⟩).1 - (pos' ⟨f.2.2, h3⟩).1) * orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) := by simp only [orient]; ring
                  rw [← h0, mul_zero] at this; linarith
                dsimp [t']; field_simp [hf_or'.ne']; linarith
              · have hy : (pᵥ.2 - (pos' ⟨f.2.2, h3⟩).2) * orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) =
                    orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) * ((pos' ⟨f.1, h1⟩).2 - (pos' ⟨f.2.2, h3⟩).2) := by
                  have : (pᵥ.2 - (pos' ⟨f.2.2, h3⟩).2) * orient (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) (pos' ⟨f.2.1, h2⟩) -
                      orient pᵥ (pos' ⟨f.2.1, h2⟩) (pos' ⟨f.2.2, h3⟩) * ((pos' ⟨f.1, h1⟩).2 - (pos' ⟨f.2.2, h3⟩).2) =
                      ((pos' ⟨f.2.1, h2⟩).2 - (pos' ⟨f.2.2, h3⟩).2) * orient pᵥ (pos' ⟨f.2.2, h3⟩) (pos' ⟨f.1, h1⟩) := by simp only [orient]; ring
                  rw [← h0, mul_zero] at this; linarith
                dsimp [t']; field_simp [hf_or'.ne']; linarith
            by_cases ht0 : t' = 0
            · exact hpᵥ_not_vtx ⟨f.2.2, h3⟩ (by simp) (by rw [hp_eq, ht0]; simp)
            · by_cases ht1 : t' = 1
              · exact hpᵥ_not_vtx ⟨f.1, h1⟩ (by simp) (by rw [hp_eq, ht1]; simp)
              · exact hpᵥ_not_edge ⟨f.2.2, h3⟩ ⟨f.1, h1⟩ hfv.2.2 ⟨t', lt_of_le_of_ne ht'0 (Ne.symm ht0), lt_of_le_of_ne ht'1 ht1, hp_eq⟩
        obtain ⟨t, ht0, ht1, hm_bdry⟩ := boundary_point_on_segment_of_inside_outside hf_or hpᵥ_open_f hv_not_in
        let m := (pᵥ.1 + t * ((pos' v_out).1 - pᵥ.1), pᵥ.2 + t * ((pos' v_out).2 - pᵥ.2))
        have hv_cl_fan : InClosedTriangle (pos' v_out) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) := by
          have h_tri_j₀ := h_tri j₀ hj₀1 hj₀2; dsimp [p, p₀, w₀] at h_tri_j₀
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv_fan
          rcases hv_fan with rfl | rfl | rfl
          · exact ⟨by dsimp [p₀, p, w₀]; simp [orient], le_of_lt h_tri_j₀, by dsimp [p₀, p, w₀]; simp [orient]⟩
          · exact ⟨by dsimp [p₀, p, w₀]; simp [orient], by dsimp [p₀, p, w₀]; simp [orient],
              le_of_lt (by rw [← orient_cyclic]; dsimp [p₀, p, w₀]; exact h_tri_j₀)⟩
          · exact ⟨le_of_lt (by rw [orient_cyclic]; dsimp [p₀, p, w₀]; exact h_tri_j₀),
              by dsimp [p₀, p, w₀]; simp [orient], by dsimp [p₀, p, w₀]; simp [orient]⟩
        have hm_open_fan : InOpenTriangle m p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) := by
          have hm_lin : ∀ a b, orient m a b = (1 - t) * orient pᵥ a b + t * orient (pos' v_out) a b := by
            intro a b; simp only [m, orient]; ring
          refine ⟨?_, ?_, ?_⟩ <;> rw [hm_lin]
          · linarith [mul_pos (by linarith : 0 < 1 - t) hpᵥ_in_j₀.1, mul_nonneg (le_of_lt ht0) hv_cl_fan.1]
          · linarith [mul_pos (by linarith : 0 < 1 - t) hpᵥ_in_j₀.2.1, mul_nonneg (le_of_lt ht0) hv_cl_fan.2.1]
          · linarith [mul_pos (by linarith : 0 < 1 - t) hpᵥ_in_j₀.2.2, mul_nonneg (le_of_lt ht0) hv_cl_fan.2.2]
        have hm_not_vtx : ∀ u : {u : V // u ≠ v}, m ≠ pos' u := by
          intro u heq
          by_cases hu : u ∈ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v})
          · rw [heq] at hm_open_fan
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · have : orient p₀ p₀ (p ⟨j₀, by omega⟩) = 0 := by simp [orient]
              linarith [hm_open_fan.1]
            · have : orient (p ⟨j₀, by omega⟩) p₀ (p ⟨j₀, by omega⟩) = 0 := by simp [orient]
              linarith [hm_open_fan.1]
            · have : orient (p ⟨j₀ + 1, by omega⟩) (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) = 0 := by simp [orient]
              linarith [hm_open_fan.2.1]
          · have h_out := h_draw'.empty_faces _ (h_fan_faces j₀ hj₀1 hj₀2) u (by convert hu)
            rw [← heq] at h_out
            exact h_out ⟨le_of_lt hm_open_fan.1, le_of_lt hm_open_fan.2.1, le_of_lt hm_open_fan.2.2⟩
        have hm_not_edge : ∀ u₁ u₂ : {u : V // u ≠ v}, T'.G.Adj u₁ u₂ →
            ¬ OnOpenSegment m (pos' u₁) (pos' u₂) := by
          intro u₁ u₂ hadj hseg
          by_cases hboth : u₁ ∈ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v}) ∧
              u₂ ∈ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v})
          · have h_or0 : orient m (pos' u₁) (pos' u₂) = 0 := by
              rcases hseg with ⟨s, _, _, hs⟩; rw [hs]; simp only [orient]; ring
            simp only [Finset.mem_insert, Finset.mem_singleton] at hboth
            rcases hboth.1 with rfl | rfl | rfl <;> rcases hboth.2 with rfl | rfl | rfl
            · exact absurd rfl hadj.ne
            · linarith [hm_open_fan.1]
            · rw [orient_swap] at h_or0; linarith [hm_open_fan.2.2]
            · rw [orient_swap] at h_or0; linarith [hm_open_fan.1]
            · exact absurd rfl hadj.ne
            · linarith [hm_open_fan.2.1]
            · linarith [hm_open_fan.2.2]
            · rw [orient_swap] at h_or0; linarith [hm_open_fan.2.1]
            · exact absurd rfl hadj.ne
          · rcases hseg with ⟨s, hs0, hs1, hs⟩
            have h_cl : InClosedTriangle ((pos' u₁).1 + s * ((pos' u₂).1 - (pos' u₁).1),
                (pos' u₁).2 + s * ((pos' u₂).2 - (pos' u₁).2)) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) := by
              rw [← hs]; exact ⟨le_of_lt hm_open_fan.1, le_of_lt hm_open_fan.2.1, le_of_lt hm_open_fan.2.2⟩
            by_cases hu1 : u₁ ∈ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v})
            · have hu2 : u₂ ∉ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v}) :=
                fun h => hboth ⟨hu1, h⟩
              have hfa := h_fan_faces j₀ hj₀1 hj₀2
              have hfv := (T'.faces_valid _ hfa).2.2.2
              have hor_a := h_tri j₀ hj₀1 hj₀2
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu1
              rcases hu1 with rfl | rfl | rfl
              · exact h_edge_not_in_face w₀ (w ⟨j₀, by omega⟩) (w ⟨j₀ + 1, by omega⟩) u₂
                  hor_a hfv.1 hfv.2.1 hfv.2.2 (fun a ha => h_draw'.empty_faces _ hfa a (by convert ha))
                  hadj hu2 s hs0 (le_of_lt hs1) h_cl
              · exact h_edge_not_in_face (w ⟨j₀, by omega⟩) (w ⟨j₀ + 1, by omega⟩) w₀ u₂
                  (by rw [← orient_cyclic]; exact hor_a) hfv.2.1 hfv.2.2 hfv.1
                  (fun a ha h_in' => h_draw'.empty_faces _ hfa a (by
                    intro hmem; apply ha; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                    rcases hmem with h | h | h <;> simp [w₀, h]) ⟨h_in'.2.2, h_in'.1, h_in'.2.1⟩)
                  hadj (by
                    intro hmem; apply hu2; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                    rcases hmem with h | h | h <;> simp [w₀, h])
                  s hs0 (le_of_lt hs1) ⟨h_cl.2.1, h_cl.2.2, h_cl.1⟩
              · exact h_edge_not_in_face (w ⟨j₀ + 1, by omega⟩) w₀ (w ⟨j₀, by omega⟩) u₂
                  (by rw [orient_cyclic]; exact hor_a) hfv.2.2 hfv.1 hfv.2.1
                  (fun a ha h_in' => h_draw'.empty_faces _ hfa a (by
                    intro hmem; apply ha; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                    rcases hmem with h | h | h <;> simp [w₀, h]) ⟨h_in'.2.1, h_in'.2.2, h_in'.1⟩)
                  hadj (by
                    intro hmem; apply hu2; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                    rcases hmem with h | h | h <;> simp [w₀, h])
                  s hs0 (le_of_lt hs1) ⟨h_cl.2.2, h_cl.1, h_cl.2.1⟩
            · by_cases hu2 : u₂ ∈ ({w₀, w ⟨j₀, by omega⟩, w ⟨j₀ + 1, by omega⟩} : Finset {u : V // u ≠ v})
              · have h_cl' : InClosedTriangle ((pos' u₂).1 + (1 - s) * ((pos' u₁).1 - (pos' u₂).1),
                    (pos' u₂).2 + (1 - s) * ((pos' u₁).2 - (pos' u₂).2)) p₀ (p ⟨j₀, by omega⟩) (p ⟨j₀ + 1, by omega⟩) := by
                  rw [show ((pos' u₂).1 + (1 - s) * ((pos' u₁).1 - (pos' u₂).1),
                      (pos' u₂).2 + (1 - s) * ((pos' u₁).2 - (pos' u₂).2)) =
                      ((pos' u₁).1 + s * ((pos' u₂).1 - (pos' u₁).1),
                      (pos' u₁).2 + s * ((pos' u₂).2 - (pos' u₁).2)) from Prod.ext (by ring) (by ring)]
                  exact h_cl
                have hfa := h_fan_faces j₀ hj₀1 hj₀2
                have hfv := (T'.faces_valid _ hfa).2.2.2
                have hor_a := h_tri j₀ hj₀1 hj₀2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu2
                rcases hu2 with rfl | rfl | rfl
                · exact h_edge_not_in_face w₀ (w ⟨j₀, by omega⟩) (w ⟨j₀ + 1, by omega⟩) u₁
                    hor_a hfv.1 hfv.2.1 hfv.2.2 (fun a ha => h_draw'.empty_faces _ hfa a (by convert ha))
                    hadj.symm hu1 (1 - s) (by linarith) (by linarith) h_cl'
                · exact h_edge_not_in_face (w ⟨j₀, by omega⟩) (w ⟨j₀ + 1, by omega⟩) w₀ u₁
                    (by rw [← orient_cyclic]; exact hor_a) hfv.2.1 hfv.2.2 hfv.1
                    (fun a ha h_in' => h_draw'.empty_faces _ hfa a (by
                      intro hmem; apply ha; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                      rcases hmem with h | h | h <;> simp [w₀, h]) ⟨h_in'.2.2, h_in'.1, h_in'.2.1⟩)
                    hadj.symm (by
                      intro hmem; apply hu1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                      rcases hmem with h | h | h <;> simp [w₀, h])
                    (1 - s) (by linarith) (by linarith) ⟨h_cl'.2.1, h_cl'.2.2, h_cl'.1⟩
                · exact h_edge_not_in_face (w ⟨j₀ + 1, by omega⟩) w₀ (w ⟨j₀, by omega⟩) u₁
                    (by rw [orient_cyclic]; exact hor_a) hfv.2.2 hfv.1 hfv.2.1
                    (fun a ha h_in' => h_draw'.empty_faces _ hfa a (by
                      intro hmem; apply ha; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                      rcases hmem with h | h | h <;> simp [w₀, h]) ⟨h_in'.2.1, h_in'.2.2, h_in'.1⟩)
                    hadj.symm (by
                      intro hmem; apply hu1; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
                      rcases hmem with h | h | h <;> simp [w₀, h])
                    (1 - s) (by linarith) (by linarith) ⟨h_cl'.2.2, h_cl'.1, h_cl'.2.1⟩
              · exact openSegment_not_enter_triangle (h_tri j₀ hj₀1 hj₀2)
                  (h_draw'.empty_faces _ (h_fan_faces j₀ hj₀1 hj₀2) u₁ (by convert hu1))
                  (h_draw'.disj _ _ _ _ hadj (h_fan_edges ⟨j₀, by omega⟩ (by simp; omega)) (by
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> exact hu1 (by simp [w₀, h1'])))
                  (h_draw'.disj _ _ _ _ hadj (T'.faces_valid _ (h_fan_faces j₀ hj₀1 hj₀2)).2.2.2.2.1 (by
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> exact hu1 (by simp [h1'])))
                  (h_draw'.disj _ _ _ _ hadj (T'.faces_valid _ (h_fan_faces j₀ hj₀1 hj₀2)).2.2.2.2.2 (by
                    intro h; rw [Sym2.eq_iff] at h
                    rcases h with ⟨h1', _⟩ | ⟨h1', _⟩ <;> exact hu1 (by simp [w₀, h1'])))
                  (h_draw'.no_vertex_on_edge _ _ _ hadj
                    (fun h => by rw [← h] at hu1; exact hu1 (by simp [w₀]))
                    (fun h => by rw [← h] at hu2; exact hu2 (by simp [w₀])))
                  (h_draw'.no_vertex_on_edge _ _ _ hadj
                    (fun h => by rw [← h] at hu1; exact hu1 (by simp))
                    (fun h => by rw [← h] at hu2; exact hu2 (by simp)))
                  (h_draw'.no_vertex_on_edge _ _ _ hadj
                    (fun h => by rw [← h] at hu1; exact hu1 (by simp))
                    (fun h => by rw [← h] at hu2; exact hu2 (by simp)))
                  s hs0 hs1 h_cl
        rcases hm_bdry with hmp | hmq | hmr | hseg1 | hseg2 | hseg3
        · exact hm_not_vtx ⟨f.1, h1⟩ hmp
        · exact hm_not_vtx ⟨f.2.1, h2⟩ hmq
        · exact hm_not_vtx ⟨f.2.2, h3⟩ hmr
        · exact hm_not_edge ⟨f.1, h1⟩ ⟨f.2.1, h2⟩ (T'.faces_valid _ hf').2.2.2.1 hseg1
        · exact hm_not_edge ⟨f.2.1, h2⟩ ⟨f.2.2, h3⟩ (T'.faces_valid _ hf').2.2.2.2.1 hseg2
        · exact hm_not_edge ⟨f.2.2, h3⟩ ⟨f.1, h1⟩ (T'.faces_valid _ hf').2.2.2.2.2 hseg3
      · simp only [pos, hzv, h1, h2, h3, ↓reduceDIte]
        exact h_draw'.empty_faces _ hf' ⟨z, hzv⟩ (by
          intro hmem; apply hz
          simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
          simpa using hmem)
  · -- `outer_orient`
    have ha_ne : T.a₀ ≠ v := fun h => _hv (by rw [← h]; simp)
    have hb_ne : T.b₀ ≠ v := fun h => _hv (by rw [← h]; simp)
    have hc_ne : T.c₀ ≠ v := fun h => _hv (by rw [← h]; simp)
    simp only [pos, ha_ne, hb_ne, hc_ne, ↓reduceDIte]
    have ha_eq : (⟨T.a₀, ha_ne⟩ : {u : V // u ≠ v}) = T'.a₀ := Subtype.ext ha'.symm
    have hb_eq : (⟨T.b₀, hb_ne⟩ : {u : V // u ≠ v}) = T'.b₀ := Subtype.ext hb'.symm
    have hc_eq : (⟨T.c₀, hc_ne⟩ : {u : V // u ≠ v}) = T'.c₀ := Subtype.ext hc'.symm
    rw [ha_eq, hb_eq, hc_eq]; exact h_draw'.outer_orient
  · -- `inside_outer`
    intro z hz
    by_cases hzv : z = v
    · have ha_ne : T.a₀ ≠ v := fun h => _hv (by rw [← h]; simp)
      have hb_ne : T.b₀ ≠ v := fun h => _hv (by rw [← h]; simp)
      have hc_ne : T.c₀ ≠ v := fun h => _hv (by rw [← h]; simp)
      simp only [pos, hzv, ha_ne, hb_ne, hc_ne, ↓reduceDIte]
      have ha_eq : (⟨T.a₀, ha_ne⟩ : {u : V // u ≠ v}) = T'.a₀ := Subtype.ext ha'.symm
      have hb_eq : (⟨T.b₀, hb_ne⟩ : {u : V // u ≠ v}) = T'.b₀ := Subtype.ext hb'.symm
      have hc_eq : (⟨T.c₀, hc_ne⟩ : {u : V // u ≠ v}) = T'.c₀ := Subtype.ext hc'.symm
      rw [ha_eq, hb_eq, hc_eq]
      have h_cl : ∀ a : {u : V // u ≠ v},
          InClosedTriangle (pos' a) (pos' T'.a₀) (pos' T'.b₀) (pos' T'.c₀) := by
        intro a
        by_cases hmem : a ∈ ({T'.a₀, T'.b₀, T'.c₀} : Finset {u : V // u ≠ v})
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h <;> rw [h]
          · exact ⟨by simp [orient], le_of_lt h_draw'.outer_orient, by simp [orient]⟩
          · exact ⟨by simp [orient], by simp [orient], le_of_lt (by rw [← orient_cyclic]; exact h_draw'.outer_orient)⟩
          · exact ⟨le_of_lt (by rw [orient_cyclic]; exact h_draw'.outer_orient), by simp [orient], by simp [orient]⟩
        · have hi := h_draw'.inside_outer a (by convert hmem)
          exact ⟨le_of_lt hi.1, le_of_lt hi.2.1, le_of_lt hi.2.2⟩
      exact inOpenTriangle_mono (h_tri j₀ hj₀1 hj₀2) h_draw'.outer_orient
        (h_cl w₀) (h_cl (w ⟨j₀, by omega⟩)) (h_cl (w ⟨j₀ + 1, by omega⟩)) hpᵥ_in_j₀
    · have ha_ne : T.a₀ ≠ v := fun h => _hv (by rw [← h]; simp)
      have hb_ne : T.b₀ ≠ v := fun h => _hv (by rw [← h]; simp)
      have hc_ne : T.c₀ ≠ v := fun h => _hv (by rw [← h]; simp)
      simp only [pos, hzv, ha_ne, hb_ne, hc_ne, ↓reduceDIte]
      have ha_eq : (⟨T.a₀, ha_ne⟩ : {u : V // u ≠ v}) = T'.a₀ := Subtype.ext ha'.symm
      have hb_eq : (⟨T.b₀, hb_ne⟩ : {u : V // u ≠ v}) = T'.b₀ := Subtype.ext hb'.symm
      have hc_eq : (⟨T.c₀, hc_ne⟩ : {u : V // u ≠ v}) = T'.c₀ := Subtype.ext hc'.symm
      rw [ha_eq, hb_eq, hc_eq]
      exact h_draw'.inside_outer ⟨z, hzv⟩ (by
        intro hmem; apply hz
        simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, ha', hb', hc'] at hmem
        simpa using hmem)
  · -- `no_vertex_on_edge`
    intro a b z hab hza hzb h_on
    by_cases hav : a = v
    · have hbv : b ≠ v := hav ▸ hab.ne.symm
      have hzv : z ≠ v := hav ▸ hza
      simp only [pos, hav, hbv, hzv, ↓reduceDIte] at h_on
      have hb_nbr : b ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hav ▸ hab)
      rw [h_nbr] at hb_nbr
      rcases Finset.mem_image.mp hb_nbr with ⟨i, _, hi_eq⟩
      have hbi : (⟨b, hbv⟩ : {u : V // u ≠ v}) = w i := Subtype.ext hi_eq.symm
      have hzi : (⟨z, hzv⟩ : {u : V // u ≠ v}) ≠ w i := fun h => hzb (Subtype.ext_iff.mp (h.trans hbi.symm))
      have h_or0 : orient pᵥ (p i) (pos' ⟨z, hzv⟩) = 0 := by
        rcases h_on with ⟨t, _, _, ht⟩
        dsimp [p]; rw [← hbi, ht]; simp only [orient]; ring
      exact hpᵥ_avoid i ⟨z, hzv⟩ hzi h_or0
    · by_cases hbv : b = v
      · have hzv : z ≠ v := hbv ▸ hzb
        simp only [pos, hav, hbv, hzv, ↓reduceDIte] at h_on
        have ha_nbr : a ∈ T.G.neighborFinset v := (SimpleGraph.mem_neighborFinset _ _ _).mpr (hbv ▸ hab.symm)
        rw [h_nbr] at ha_nbr
        rcases Finset.mem_image.mp ha_nbr with ⟨i, _, hi_eq⟩
        have hai : (⟨a, hav⟩ : {u : V // u ≠ v}) = w i := Subtype.ext hi_eq.symm
        have hzi : (⟨z, hzv⟩ : {u : V // u ≠ v}) ≠ w i := fun h => hza (Subtype.ext_iff.mp (h.trans hai.symm))
        have h_or0 : orient pᵥ (p i) (pos' ⟨z, hzv⟩) = 0 := by
          rcases h_on with ⟨t, _, _, ht⟩
          dsimp [p]; rw [← hai, ht]; simp only [orient]; ring
        exact hpᵥ_avoid i ⟨z, hzv⟩ hzi h_or0
      · by_cases hzv : z = v
        · simp only [pos, hav, hbv, hzv, ↓reduceDIte] at h_on
          have hab' : T'.G.Adj ⟨a, hav⟩ ⟨b, hbv⟩ := h_edges' ⟨a, hav⟩ ⟨b, hbv⟩ hab
          by_cases haw0 : (⟨a, hav⟩ : {u : V // u ≠ v}) = w₀
          · have hbw0 : (⟨b, hbv⟩ : {u : V // u ≠ v}) ≠ w₀ := fun h => hab'.ne (haw0.trans h.symm)
            have h_or0 : orient pᵥ p₀ (pos' ⟨b, hbv⟩) = 0 := by
              rcases h_on with ⟨t, _, _, ht⟩
              dsimp [p₀, p]; dsimp [w₀] at haw0; rw [ht, ← haw0]; simp only [orient]; ring
            exact hpᵥ_avoid ⟨0, by omega⟩ ⟨b, hbv⟩ hbw0 h_or0
          · by_cases hbw0 : (⟨b, hbv⟩ : {u : V // u ≠ v}) = w₀
            · have h_or0 : orient pᵥ p₀ (pos' ⟨a, hav⟩) = 0 := by
                rcases h_on with ⟨t, _, _, ht⟩
                dsimp [p₀, p]; dsimp [w₀] at hbw0; rw [ht, ← hbw0]; simp only [orient]; ring
              exact hpᵥ_avoid ⟨0, by omega⟩ ⟨a, hav⟩ haw0 h_or0
            · obtain ⟨l, hl_mem, hl1, hl2⟩ := hL₁ (⟨a, hav⟩, ⟨b, hbv⟩)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab', haw0, hbw0⟩)
              have hl_pos := hpᵥ_L l (by simp [L, hl_mem])
              rcases h_on with ⟨t, ht0, ht1, ht⟩
              rw [ht] at hl_pos
              have : l.1 * ((pos' ⟨a, hav⟩).1 + t * ((pos' ⟨b, hbv⟩).1 - (pos' ⟨a, hav⟩).1)) +
                  l.2.1 * ((pos' ⟨a, hav⟩).2 + t * ((pos' ⟨b, hbv⟩).2 - (pos' ⟨a, hav⟩).2)) + l.2.2 =
                  (1 - t) * (l.1 * (pos' ⟨a, hav⟩).1 + l.2.1 * (pos' ⟨a, hav⟩).2 + l.2.2) +
                  t * (l.1 * (pos' ⟨b, hbv⟩).1 + l.2.1 * (pos' ⟨b, hbv⟩).2 + l.2.2) := by ring
              rw [this] at hl_pos
              linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - t) (le_of_lt hl1),
                mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht0) (le_of_lt hl2)]
        · simp only [pos, hav, hbv, hzv, ↓reduceDIte] at h_on
          exact h_draw'.no_vertex_on_edge ⟨a, hav⟩ ⟨b, hbv⟩ ⟨z, hzv⟩
            (h_edges' _ _ hab) (fun h => hza (Subtype.ext_iff.mp h))
            (fun h => hzb (Subtype.ext_iff.mp h)) h_on

/-- Every plane triangulation on `n ≥ 4` vertices admits a combinatorial reduction:
    either it splits along a separating 3-cycle `(v, w 0, w i)` (when a chord exists from `w 0`),
    or deleting the low-degree interior vertex `v` and fan-triangulating from `w 0`
    produces a valid smaller plane triangulation. -/
theorem plane_reduction.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (T : PlaneTriangulation V) : PlaneReduction T := by
  intro hn
  obtain ⟨v, hv, hv_deg⟩ := exists_low_deg_interior T hn
  obtain ⟨d, w_raw, hd3, hw_raw_inj, h_nbr_raw, h_faces_v1, h_faces_v2⟩ := T.wheel v hv
  have hd5 : d ≤ 5 := by
    have h_card : (T.G.neighborFinset v).card = d := by
      rw [h_nbr_raw, Finset.card_image_of_injective _ hw_raw_inj, Finset.card_fin]
    omega
  have hw_ne : ∀ i : Fin d, w_raw i ≠ v := fun i h => by
    have hmem : w_raw i ∈ T.G.neighborFinset v := by rw [h_nbr_raw]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [h] at hmem
    exact T.G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem)
  let w : Fin d → {u : V // u ≠ v} := fun i => ⟨w_raw i, hw_ne i⟩
  have hw_inj : Function.Injective w := fun i j h => hw_raw_inj (Subtype.ext_iff.mp h)
  have h_nbr : T.G.neighborFinset v = Finset.univ.image (fun i => (w i).1) := h_nbr_raw
  have h_hered := T.hereditary
  dsimp [HereditaryPlanar] at h_hered
  rw [Nat.lt_wfRel.wf.fix_eq] at h_hered
  by_cases h_chord : ∃ i : ℕ, ∃ (_hi1 : 2 ≤ i) (_hi2 : i + 1 < d),
      T.G.Adj (w ⟨0, by omega⟩).1 (w ⟨i, by omega⟩).1
  · obtain ⟨i, hi1, hi2, h_adj0i⟩ := h_chord
    have hadj_v0 : T.G.Adj v (w ⟨0, by omega⟩).1 := by
      have hmem : (w ⟨0, by omega⟩).1 ∈ T.G.neighborFinset v := by
        rw [h_nbr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp hmem
    have hadj_iv : T.G.Adj (w ⟨i, by omega⟩).1 v := by
      have hmem : (w ⟨i, by omega⟩).1 ∈ T.G.neighborFinset v := by
        rw [h_nbr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem).symm
    have h_not_face : ¬ ∃ f ∈ T.faces, ({f.1, f.2.1, f.2.2} : Finset V) = {v, (w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1} := by
      rintro ⟨f, hf, hfeq⟩
      have hvf : v ∈ ({f.1, f.2.1, f.2.2} : Finset V) := by rw [hfeq]; simp
      obtain ⟨k, rfl⟩ := h_faces_v2 f hf hvf
      have h0_mem : w_raw ⟨0, by omega⟩ ∈ ({v, w_raw k, w_raw ⟨(k.1 + 1) % d, Nat.mod_lt _ (Fin.pos k)⟩} : Finset V) := by
        have : (w ⟨0, by omega⟩).1 ∈ ({v, (w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1} : Finset V) := by simp
        rw [← hfeq] at this; exact this
      have hi_mem : w_raw ⟨i, by omega⟩ ∈ ({v, w_raw k, w_raw ⟨(k.1 + 1) % d, Nat.mod_lt _ (Fin.pos k)⟩} : Finset V) := by
        have : (w ⟨i, by omega⟩).1 ∈ ({v, (w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1} : Finset V) := by simp
        rw [← hfeq] at this; exact this
      simp only [Finset.mem_insert, Finset.mem_singleton] at h0_mem hi_mem
      rcases h0_mem with h0 | h0 | h0
      · exact hw_ne ⟨0, by omega⟩ h0
      · have hk0 : k.1 = 0 := Fin.mk.inj (hw_raw_inj h0.symm)
        rcases hi_mem with hi | hi | hi
        · exact hw_ne ⟨i, by omega⟩ hi
        · have := Fin.mk.inj (hw_raw_inj hi); omega
        · have := Fin.mk.inj (hw_raw_inj hi); rw [hk0, Nat.mod_eq_of_lt (by omega)] at this; omega
      · have hk1 : (k.1 + 1) % d = 0 := Fin.mk.inj (hw_raw_inj h0.symm)
        have hkd : k.1 = d - 1 := by
          have hk_lt : k.1 < d := k.isLt
          by_cases h_eq : k.1 + 1 = d
          · omega
          · rw [Nat.mod_eq_of_lt (by omega)] at hk1; omega
        rcases hi_mem with hi | hi | hi
        · exact hw_ne ⟨i, by omega⟩ hi
        · have := Fin.mk.inj (hw_raw_inj hi); omega
        · have := Fin.mk.inj (hw_raw_inj hi); rw [hk1] at this; omega
    obtain ⟨V_int, V_ext, T_int, T_ext, h_int_lt, h_ext_lt, h_hered_int, h_hered_ext,
        ha_int, hb_int, hc_int, h_face_ext, ha_ext, hb_ext, hc_ext, h4_int, h_int_lt', h_ext_lt',
        h_union, h_inter, h_edges, h_faces⟩ :=
      h_hered.1 v (w ⟨0, by omega⟩).1 (w ⟨i, by omega⟩).1 hadj_v0 h_adj0i hadj_iv h_not_face
    exact Or.inl ⟨v, (w ⟨0, by omega⟩).1, (w ⟨i, by omega⟩).1, V_int, V_ext,
      ⟨T_int, by rw [Fintype.card_coe]; exact h_hered_int⟩,
      ⟨T_ext, by rw [Fintype.card_coe]; exact h_hered_ext⟩,
      ha_int, hb_int, hc_int, h_face_ext,
      ha_ext, hb_ext, hc_ext, h4_int, h_int_lt', h_ext_lt', h_union, h_inter, h_edges, h_faces⟩
  · push Not at h_chord
    obtain ⟨T', _, h_hered', ha', hb', hc', h_faces_not_v, h_edges', h_fan_edges, h_fan_faces⟩ :=
      h_hered.2 v hv d hd3 hd5 w hw_inj h_nbr h_faces_v2 h_chord
    exact Or.inr ⟨v, hv, d, hd3, hd5, w, ⟨T', h_hered'⟩, ha', hb', hc', hw_inj, h_nbr,
      h_faces_v2, h_faces_not_v, h_edges', h_fan_edges, h_fan_faces, h_chord⟩

/-- **Fáry's theorem**: every finite plane triangulation has a straight-line plane drawing
    (injective on vertices, pairwise disjoint open edges, positively oriented empty
    triangular faces, and all interior vertices inside the outer triangle). -/
theorem fary_theorem.{u} {V : Type u} [Fintype V] [DecidableEq V] (T : PlaneTriangulation V) :
    ∃ pos : V → ℝ × ℝ, IsPlaneDrawing T.G T.a₀ T.b₀ T.c₀ T.faces pos := by
  have h_ind : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W] (T_w : PlaneTriangulation W),
      Fintype.card W = n →
      ∃ pos : W → ℝ × ℝ, IsPlaneDrawing T_w.G T_w.a₀ T_w.b₀ T_w.c₀ T_w.faces pos := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro W _ _ T_w hcard
      by_cases h3 : Fintype.card W = 3
      · exact fary_theorem_three T_w h3
      · have h4 : 4 ≤ Fintype.card W := by have := T_w.card_ge_three; omega
        rcases plane_reduction T_w h4 with
          ⟨x, y, z, V_int, V_ext, T_int, T_ext, hx_int, hy_int, hz_int, h_face_ext,
            ha_ext, hb_ext, hc_ext, _, h_int_lt, h_ext_lt, h_union, h_inter, h_edges, h_faces⟩ |
          ⟨v, hv, d, hd3, hd5, w, T', ha', hb', hc', hw_inj, h_nbr, h_faces_v,
            h_faces_not_v, h_edges', h_fan_edges, h_fan_faces, h_no_diag⟩
        · obtain ⟨pos_int, h_draw_int⟩ := ih V_int.card (by omega) T_int (Fintype.card_coe V_int)
          obtain ⟨pos_ext, h_draw_ext⟩ := ih V_ext.card (by omega) T_ext (Fintype.card_coe V_ext)
          exact fary_theorem_sep T_w x y z V_int V_ext T_int T_ext hx_int hy_int hz_int h_face_ext
            ha_ext hb_ext hc_ext h_union h_inter h_edges h_faces pos_int h_draw_int pos_ext h_draw_ext
        · have h_card_sub : Fintype.card {u : W // u ≠ v} < n := by
            rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]; omega
          obtain ⟨pos', h_draw'⟩ := ih (Fintype.card {u : W // u ≠ v}) h_card_sub T' rfl
          exact fary_theorem_low_deg T_w v hv d hd3 hd5 w T' ha' hb' hc' hw_inj h_nbr h_faces_v
            h_faces_not_v h_edges' h_fan_edges h_fan_faces h_no_diag pos' h_draw'
  exact h_ind (Fintype.card V) T rfl

end PlaneTriangulationAndFary

end

end FaryTheorem
