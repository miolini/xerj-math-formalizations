module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# Independence of the Parallel Postulate

We formalize neutral incidence-and-betweenness plane geometry (`NeutralPlane`), including:
- Incidence axioms: unique line through two distinct points, at least two points per line, and
  three noncollinear points.
- Betweenness axioms (Hilbert's Group II): symmetry, strict distinctness, collinearity,
  extendability of segments, trichotomy on collinear triples, and Pasch's axiom.
- Playfair's parallel postulate (`SatisfiesPlayfair`) and the hyperbolic parallel property
  (`SatisfiesHyperbolicParallel`: infinitely many distinct lines through `P ∉ ℓ` disjoint from `ℓ`).

We then construct two models of `NeutralPlane`:
1. `euclideanPlane`: the standard Euclidean plane `ℝ²` (`ℝ × ℝ`), proving `euclideanPlane.SatisfiesPlayfair`.
2. `kleinDiskPlane`: the Beltrami-Klein open unit disk `{p ∈ ℝ² : p.1^2 + p.2^2 < 1}` with open
   chords as lines, proving it satisfies all neutral incidence, betweenness, and Pasch axioms,
   while satisfying `SatisfiesHyperbolicParallel` (and thus `¬ kleinDiskPlane.SatisfiesPlayfair`).

Together these establish `parallel_postulate_independent`.
-/

public section

namespace ParallelPostulateIndependence

/-- A neutral incidence-and-betweenness plane geometry satisfying Hilbert's incidence axioms,
betweenness axioms, and Pasch's axiom. -/
structure NeutralPlane where
  Point : Type
  Line : Type
  Incid : Point → Line → Prop
  Between : Point → Point → Point → Prop
  line_unique : ∀ P Q : Point, P ≠ Q → ∃! ℓ : Line, Incid P ℓ ∧ Incid Q ℓ
  line_two_points : ∀ ℓ : Line, ∃ P Q : Point, P ≠ Q ∧ Incid P ℓ ∧ Incid Q ℓ
  exists_three_noncollinear :
    ∃ P Q R : Point, P ≠ Q ∧ Q ≠ R ∧ P ≠ R ∧ ¬ ∃ ℓ : Line, Incid P ℓ ∧ Incid Q ℓ ∧ Incid R ℓ
  between_symm : ∀ A B C : Point, Between A B C → Between C B A
  between_distinct : ∀ A B C : Point, Between A B C → A ≠ B ∧ B ≠ C ∧ A ≠ C
  between_collinear : ∀ A B C : Point, Between A B C → ∃ ℓ : Line, Incid A ℓ ∧ Incid B ℓ ∧ Incid C ℓ
  between_extend : ∀ A B : Point, A ≠ B → ∃ C : Point, Between A B C
  between_trichotomy : ∀ A B C : Point, A ≠ B → B ≠ C → A ≠ C →
    (∃ ℓ : Line, Incid A ℓ ∧ Incid B ℓ ∧ Incid C ℓ) →
    Between A B C ∨ Between B C A ∨ Between C A B
  pasch : ∀ (A B C : Point) (ℓ : Line),
    (¬ ∃ m : Line, Incid A m ∧ Incid B m ∧ Incid C m) →
    ¬ Incid A ℓ → ¬ Incid B ℓ → ¬ Incid C ℓ →
    (∃ D : Point, Incid D ℓ ∧ Between A D B) →
    (∃ E : Point, Incid E ℓ ∧ Between A E C) ∨ (∃ E : Point, Incid E ℓ ∧ Between B E C)

namespace NeutralPlane

/-- Two lines are parallel if they share no incident point. -/
def Parallel (G : NeutralPlane) (ℓ₁ ℓ₂ : G.Line) : Prop :=
  ∀ P : G.Point, ¬ (G.Incid P ℓ₁ ∧ G.Incid P ℓ₂)

/-- Playfair's parallel postulate: through every point not on a line `ℓ`, there is a unique
line parallel to `ℓ`. -/
def SatisfiesPlayfair (G : NeutralPlane) : Prop :=
  ∀ (ℓ : G.Line) (P : G.Point), ¬ G.Incid P ℓ →
    ∃! m : G.Line, G.Incid P m ∧ G.Parallel ℓ m

/-- Hyperbolic parallel property: there exist a line `ℓ` and a point `P ∉ ℓ` with infinitely
many distinct lines through `P` parallel to `ℓ`. -/
def SatisfiesHyperbolicParallel (G : NeutralPlane) : Prop :=
  ∃ (ℓ : G.Line) (P : G.Point), ¬ G.Incid P ℓ ∧
    Set.Infinite { m : G.Line | G.Incid P m ∧ G.Parallel ℓ m }

theorem not_playfair_of_hyperbolic {G : NeutralPlane} (h : G.SatisfiesHyperbolicParallel) :
    ¬ G.SatisfiesPlayfair := by
  intro hp
  obtain ⟨ℓ, P, hP, hinf⟩ := h
  obtain ⟨m, _, hm_uniq⟩ := hp ℓ P hP
  have hsub : { m' : G.Line | G.Incid P m' ∧ G.Parallel ℓ m' } ⊆ {m} := fun m' hm' =>
    hm_uniq m' hm'
  exact hinf ((Set.finite_singleton m).subset hsub)

end NeutralPlane

/-! ### 1. Euclidean Plane Model `ℝ²` -/

/-- A line in `ℝ²`, represented as its point set `{p : ℝ × ℝ | a * p.1 + b * p.2 = c}` with
`(a, b) ≠ (0, 0)`. -/
@[expose] def ELine : Type :=
  { S : Set (ℝ × ℝ) // ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ S = {p : ℝ × ℝ | a * p.1 + b * p.2 = c} }

@[expose] def eBetween (A B C : ℝ × ℝ) : Prop :=
  A ≠ C ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ B = ((1 - t) * A.1 + t * C.1, (1 - t) * A.2 + t * C.2)

private lemma eLine_eq_of_two_points {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0)
    {P Q : ℝ × ℝ} (hPQ : P ≠ Q)
    (hP₁ : a₁ * P.1 + b₁ * P.2 = c₁) (hQ₁ : a₁ * Q.1 + b₁ * Q.2 = c₁)
    (hP₂ : a₂ * P.1 + b₂ * P.2 = c₂) (hQ₂ : a₂ * Q.1 + b₂ * Q.2 = c₂) :
    {p : ℝ × ℝ | a₁ * p.1 + b₁ * p.2 = c₁} = {p : ℝ × ℝ | a₂ * p.1 + b₂ * p.2 = c₂} := by
  have hdx : P.1 ≠ Q.1 ∨ P.2 ≠ Q.2 := by
    by_contra h
    push Not at h
    exact hPQ (Prod.ext h.1 h.2)
  have hdet : a₁ * b₂ = a₂ * b₁ := by
    have h1 : a₁ * (P.1 - Q.1) + b₁ * (P.2 - Q.2) = 0 := by linarith
    have h2 : a₂ * (P.1 - Q.1) + b₂ * (P.2 - Q.2) = 0 := by linarith
    rcases hdx with hx | hy
    · have hdx0 : P.1 - Q.1 ≠ 0 := sub_ne_zero.mpr hx
      have hmul : (a₁ * b₂ - a₂ * b₁) * (P.1 - Q.1) = 0 := by
        calc (a₁ * b₂ - a₂ * b₁) * (P.1 - Q.1)
            = b₂ * (a₁ * (P.1 - Q.1) + b₁ * (P.2 - Q.2)) -
              b₁ * (a₂ * (P.1 - Q.1) + b₂ * (P.2 - Q.2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdx0)
    · have hdy0 : P.2 - Q.2 ≠ 0 := sub_ne_zero.mpr hy
      have hmul : (a₁ * b₂ - a₂ * b₁) * (P.2 - Q.2) = 0 := by
        calc (a₁ * b₂ - a₂ * b₁) * (P.2 - Q.2)
            = a₁ * (a₂ * (P.1 - Q.1) + b₂ * (P.2 - Q.2)) -
              a₂ * (a₁ * (P.1 - Q.1) + b₁ * (P.2 - Q.2)) := by ring
          _ = 0 := by rw [h1, h2]; ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdy0)
  ext p
  simp only [Set.mem_ofPred_eq]
  rcases h₁ with ha₁ | hb₁
  · have ha₂ : a₂ ≠ 0 := by
      by_contra ha₂0
      have hb₂ : b₂ ≠ 0 := h₂.resolve_left (not_not.mpr ha₂0)
      have : a₁ * b₂ = 0 := by
        calc a₁ * b₂ = a₂ * b₁ := hdet
          _ = 0 := by rw [ha₂0, zero_mul]
      exact (mul_ne_zero ha₁ hb₂) this
    constructor <;> intro hp
    · have hmul : a₁ * (a₂ * p.1 + b₂ * p.2 - c₂) = 0 := by
        calc a₁ * (a₂ * p.1 + b₂ * p.2 - c₂)
            = a₁ * (a₂ * p.1 + b₂ * p.2 - (a₂ * P.1 + b₂ * P.2)) := by rw [hP₂]
          _ = a₂ * (a₁ * p.1 + b₁ * p.2 - (a₁ * P.1 + b₁ * P.2)) +
              (a₁ * b₂ - a₂ * b₁) * (p.2 - P.2) := by ring
          _ = a₂ * (c₁ - c₁) + 0 * (p.2 - P.2) := by rw [hp, hP₁, sub_eq_zero.mpr hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha₁)
    · have hmul : a₂ * (a₁ * p.1 + b₁ * p.2 - c₁) = 0 := by
        calc a₂ * (a₁ * p.1 + b₁ * p.2 - c₁)
            = a₂ * (a₁ * p.1 + b₁ * p.2 - (a₁ * P.1 + b₁ * P.2)) := by rw [hP₁]
          _ = a₁ * (a₂ * p.1 + b₂ * p.2 - (a₂ * P.1 + b₂ * P.2)) -
              (a₁ * b₂ - a₂ * b₁) * (p.2 - P.2) := by ring
          _ = a₁ * (c₂ - c₂) - 0 * (p.2 - P.2) := by rw [hp, hP₂, sub_eq_zero.mpr hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha₂)
  · have hb₂ : b₂ ≠ 0 := by
      by_contra hb₂0
      have ha₂ : a₂ ≠ 0 := h₂.resolve_right (not_not.mpr hb₂0)
      have : a₂ * b₁ = 0 := by
        calc a₂ * b₁ = a₁ * b₂ := hdet.symm
          _ = 0 := by rw [hb₂0, mul_zero]
      exact (mul_ne_zero ha₂ hb₁) this
    constructor <;> intro hp
    · have hmul : b₁ * (a₂ * p.1 + b₂ * p.2 - c₂) = 0 := by
        calc b₁ * (a₂ * p.1 + b₂ * p.2 - c₂)
            = b₁ * (a₂ * p.1 + b₂ * p.2 - (a₂ * P.1 + b₂ * P.2)) := by rw [hP₂]
          _ = b₂ * (a₁ * p.1 + b₁ * p.2 - (a₁ * P.1 + b₁ * P.2)) -
              (a₁ * b₂ - a₂ * b₁) * (p.1 - P.1) := by ring
          _ = b₂ * (c₁ - c₁) - 0 * (p.1 - P.1) := by rw [hp, hP₁, sub_eq_zero.mpr hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb₁)
    · have hmul : b₂ * (a₁ * p.1 + b₁ * p.2 - c₁) = 0 := by
        calc b₂ * (a₁ * p.1 + b₁ * p.2 - c₁)
            = b₂ * (a₁ * p.1 + b₁ * p.2 - (a₁ * P.1 + b₁ * P.2)) := by rw [hP₁]
          _ = b₁ * (a₂ * p.1 + b₂ * p.2 - (a₂ * P.1 + b₂ * P.2)) +
              (a₁ * b₂ - a₂ * b₁) * (p.1 - P.1) := by ring
          _ = b₁ * (c₂ - c₂) + 0 * (p.1 - P.1) := by rw [hp, hP₂, sub_eq_zero.mpr hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb₂)

private lemma eLine_through_points (P Q : ℝ × ℝ) (hPQ : P ≠ Q) :
    ∃! ℓ : ELine, P ∈ ℓ.1 ∧ Q ∈ ℓ.1 := by
  let a := Q.2 - P.2
  let b := P.1 - Q.1
  let c := a * P.1 + b * P.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hPQ
    ext <;> linarith
  refine ⟨⟨{p | a * p.1 + b * p.2 = c}, a, b, c, hab, rfl⟩, ⟨rfl, ?_⟩, ?_⟩
  · dsimp [a, b, c]; ring
  · intro ℓ' ⟨hP', hQ'⟩
    obtain ⟨a', b', c', hab', hS'⟩ := ℓ'.2
    apply Subtype.ext
    rw [hS']
    rw [hS'] at hP' hQ'
    exact (eLine_eq_of_two_points hab hab' hPQ rfl (by dsimp [a, b, c]; ring) hP' hQ').symm

private lemma eLine_two_points (ℓ : ELine) :
    ∃ P Q : ℝ × ℝ, P ≠ Q ∧ P ∈ ℓ.1 ∧ Q ∈ ℓ.1 := by
  obtain ⟨a, b, c, hab, hS⟩ := ℓ.2
  rw [hS]
  rcases hab with ha | hb
  · refine ⟨(c / a, 0), ((c - b) / a, 1), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.snd h
      norm_num at this
    · simp only [Set.mem_ofPred_eq, mul_zero, add_zero]
      field_simp
    · simp only [Set.mem_ofPred_eq, mul_one]
      field_simp
      ring
  · refine ⟨(0, c / b), (1, (c - a) / b), ?_, ?_, ?_⟩
    · intro h
      have := congrArg Prod.fst h
      norm_num at this
    · simp only [Set.mem_ofPred_eq, mul_zero, zero_add]
      field_simp
    · simp only [Set.mem_ofPred_eq, mul_one]
      field_simp
      ring

private lemma eLine_of_point (P : ℝ × ℝ) : ∃ ℓ : ELine, P ∈ ℓ.1 :=
  ⟨⟨{p | p.1 = P.1}, 1, 0, P.1, Or.inl one_ne_zero, by ext p; simp⟩, rfl⟩

private lemma eBetween_pasch (A B C : ℝ × ℝ) (ℓ : ELine)
    (hnon : ¬ ∃ m : ELine, A ∈ m.1 ∧ B ∈ m.1 ∧ C ∈ m.1)
    (hA : A ∉ ℓ.1) (hB : B ∉ ℓ.1) (hC : C ∉ ℓ.1)
    (hAB : ∃ D : ℝ × ℝ, D ∈ ℓ.1 ∧ eBetween A D B) :
    (∃ E : ℝ × ℝ, E ∈ ℓ.1 ∧ eBetween A E C) ∨ (∃ E : ℝ × ℝ, E ∈ ℓ.1 ∧ eBetween B E C) := by
  have hAC_ne : A ≠ C := by
    intro hAC; apply hnon
    by_cases hAB_eq : A = B
    · obtain ⟨ℓ₀, hA₀⟩ := eLine_of_point A
      exact ⟨ℓ₀, hA₀, hAB_eq ▸ hA₀, hAC ▸ hA₀⟩
    · obtain ⟨ℓ₀, ⟨hA₀, hB₀⟩, _⟩ := eLine_through_points A B hAB_eq
      exact ⟨ℓ₀, hA₀, hB₀, hAC ▸ hA₀⟩
  have hBC_ne : B ≠ C := by
    intro hBC; apply hnon
    by_cases hAB_eq : A = B
    · obtain ⟨ℓ₀, hA₀⟩ := eLine_of_point A
      subst hAB_eq; subst hBC
      exact ⟨ℓ₀, hA₀, hA₀, hA₀⟩
    · obtain ⟨ℓ₀, ⟨hA₀, hB₀⟩, _⟩ := eLine_through_points A B hAB_eq
      exact ⟨ℓ₀, hA₀, hB₀, hBC ▸ hB₀⟩
  obtain ⟨a, b, c, _, hS⟩ := ℓ.2
  rw [hS] at hA hB hC ⊢
  simp only [Set.mem_ofPred_eq] at hA hB hC
  obtain ⟨D, hD, _, t, ht0, ht1, hDeq⟩ := hAB
  rw [hS] at hD
  simp only [Set.mem_ofPred_eq] at hD
  let f : ℝ × ℝ → ℝ := fun p => a * p.1 + b * p.2 - c
  have hfA : f A ≠ 0 := sub_ne_zero.mpr hA
  have hfB : f B ≠ 0 := sub_ne_zero.mpr hB
  have hfC : f C ≠ 0 := sub_ne_zero.mpr hC
  have hfD : f D = 0 := sub_eq_zero.mpr hD
  have hlin : (1 - t) * f A + t * f B = 0 := by
    have : f D = (1 - t) * f A + t * f B := by
      dsimp [f]
      rw [hDeq]
      ring
    linarith
  -- `f A` and `f B` have opposite signs, so `f C` has opposite sign to one of them!
  have hAB_opp : f A * f B < 0 := by
    have h1t : 0 < 1 - t := by linarith
    by_cases hpos : 0 < f A
    · have hfB_neg : f B < 0 := by nlinarith
      nlinarith
    · have hfA_neg : f A < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hfA
      have hfB_pos : 0 < f B := by nlinarith
      nlinarith
  have h_opp : f A * f C < 0 ∨ f B * f C < 0 := by
    rcases lt_or_gt_of_ne hfC with hCn | hCp
    · by_cases hAp : 0 < f A
      · left; nlinarith
      · have hAn : f A < 0 := lt_of_le_of_ne (le_of_not_gt hAp) hfA
        have hBp : 0 < f B := by
          by_contra hBn
          have : f B ≤ 0 := le_of_not_gt hBn
          nlinarith
        right; nlinarith
    · by_cases hAn : f A < 0
      · left; nlinarith
      · have hAp : 0 < f A := lt_of_le_of_ne (le_of_not_gt hAn) hfA.symm
        have hBn : f B < 0 := by
          by_contra hBp
          have : 0 ≤ f B := le_of_not_gt hBp
          nlinarith
        right; nlinarith
  rcases h_opp with hAC | hBC
  · left
    let s := f A / (f A - f C)
    have hden : f A - f C ≠ 0 := by
      intro h; have heq : f A = f C := sub_eq_zero.mp h
      rw [heq] at hAC; nlinarith [sq_nonneg (f C)]
    have hs0 : 0 < s := by
      dsimp [s]
      by_cases hAp : 0 < f A
      · have hCn : f C < 0 := by nlinarith
        exact div_pos hAp (by linarith)
      · have hAn : f A < 0 := lt_of_le_of_ne (le_of_not_gt hAp) hfA
        have hCp : 0 < f C := by nlinarith
        exact div_pos_of_neg_of_neg hAn (by linarith)
    have hs1 : s < 1 := by
      dsimp [s]
      by_cases hAp : 0 < f A
      · have hCn : f C < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
      · have hAn : f A < 0 := lt_of_le_of_ne (le_of_not_gt hAp) hfA
        have hCp : 0 < f C := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
    refine ⟨((1 - s) * A.1 + s * C.1, (1 - s) * A.2 + s * C.2), ?_, hAC_ne, s, hs0, hs1, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have : a * ((1 - s) * A.1 + s * C.1) + b * ((1 - s) * A.2 + s * C.2) - c =
        (1 - s) * f A + s * f C := by dsimp [f]; ring
    have hzero : (1 - s) * f A + s * f C = 0 := by
      dsimp [s]; field_simp [hden]; ring
    linarith
  · right
    let s := f B / (f B - f C)
    have hden : f B - f C ≠ 0 := by
      intro h; have heq : f B = f C := sub_eq_zero.mp h
      rw [heq] at hBC; nlinarith [sq_nonneg (f C)]
    have hs0 : 0 < s := by
      dsimp [s]
      by_cases hBp : 0 < f B
      · have hCn : f C < 0 := by nlinarith
        exact div_pos hBp (by linarith)
      · have hBn : f B < 0 := lt_of_le_of_ne (le_of_not_gt hBp) hfB
        have hCp : 0 < f C := by nlinarith
        exact div_pos_of_neg_of_neg hBn (by linarith)
    have hs1 : s < 1 := by
      dsimp [s]
      by_cases hBp : 0 < f B
      · have hCn : f C < 0 := by nlinarith
        rw [div_lt_one (by linarith)]; linarith
      · have hBn : f B < 0 := lt_of_le_of_ne (le_of_not_gt hBp) hfB
        have hCp : 0 < f C := by nlinarith
        rw [div_lt_one_of_neg (by linarith)]; linarith
    refine ⟨((1 - s) * B.1 + s * C.1, (1 - s) * B.2 + s * C.2), ?_, hBC_ne, s, hs0, hs1, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have : a * ((1 - s) * B.1 + s * C.1) + b * ((1 - s) * B.2 + s * C.2) - c =
        (1 - s) * f B + s * f C := by dsimp [f]; ring
    have hzero : (1 - s) * f B + s * f C = 0 := by
      dsimp [s]; field_simp [hden]; ring
    linarith

private lemma eBetween_collinear_coords {A B C : ℝ × ℝ} {ℓ : ELine}
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C)
    (hA : A ∈ ℓ.1) (hB : B ∈ ℓ.1) (hC : C ∈ ℓ.1) :
    eBetween A B C ∨ eBetween B C A ∨ eBetween C A B := by
  obtain ⟨a, b, c, hab, hS⟩ := ℓ.2
  rw [hS] at hA hB hC
  simp only [Set.mem_ofPred_eq] at hA hB hC
  -- Parametrize `ℓ` by either `x` (if `b ≠ 0`) or `y` (if `a ≠ 0`).
  rcases hab with ha | hb
  · have hyA : A.2 ≠ B.2 := by
      intro heq; apply hAB; ext
      · have : a * (A.1 - B.1) = 0 := by rw [heq] at hA; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
      · exact heq
    have hyB : B.2 ≠ C.2 := by
      intro heq; apply hBC; ext
      · have : a * (B.1 - C.1) = 0 := by rw [heq] at hB; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
      · exact heq
    have hyC : A.2 ≠ C.2 := by
      intro heq; apply hAC; ext
      · have : a * (A.1 - C.1) = 0 := by rw [heq] at hA; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)
      · exact heq
    have hratio : ∀ (P Q R : ℝ × ℝ), P.2 ≠ R.2 →
        a * P.1 + b * P.2 = c → a * Q.1 + b * Q.2 = c → a * R.1 + b * R.2 = c →
        (P.2 < Q.2 ∧ Q.2 < R.2) ∨ (R.2 < Q.2 ∧ Q.2 < P.2) →
        eBetween P Q R := by
      intro P Q R hPR hP hQ hR hord
      let t := (Q.2 - P.2) / (R.2 - P.2)
      have hPR0 : R.2 - P.2 ≠ 0 := sub_ne_zero.mpr hPR.symm
      have ht0 : 0 < t := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have ht1 : t < 1 := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_lt_one (by linarith)]; linarith
        · rw [div_lt_one_of_neg (by linarith)]; linarith
      refine ⟨fun h => hPR (congrArg Prod.snd h), t, ht0, ht1, Prod.ext ?_ ?_⟩
      · have hmul : a * ((1 - t) * P.1 + t * R.1 - Q.1) = 0 := by
          have : a * ((1 - t) * P.1 + t * R.1 - Q.1) =
              (1 - t) * (a * P.1 + b * P.2 - c) + t * (a * R.1 + b * R.2 - c) -
              (a * Q.1 + b * Q.2 - c) - b * ((1 - t) * P.2 + t * R.2 - Q.2) := by ring
          have h2 : (1 - t) * P.2 + t * R.2 - Q.2 = 0 := by
            dsimp [t]; field_simp [hPR0]; ring
          rw [this, hP, hR, hQ, h2]; ring
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)).symm
      · dsimp [t]; field_simp [hPR0]; ring
    rcases lt_or_gt_of_ne hyA with hABy | hBAy <;>
      rcases lt_or_gt_of_ne hyB with hBCy | hCBy <;>
      rcases lt_or_gt_of_ne hyC with hACy | hCAy
    · left; exact hratio A B C hyC hA hB hC (Or.inl ⟨hABy, hBCy⟩)
    · exfalso; linarith
    · right; left; exact hratio B C A hyA.symm hB hC hA (Or.inr ⟨hACy, hCBy⟩)
    · right; right; exact hratio C A B hyB.symm hC hA hB (Or.inl ⟨hCAy, hABy⟩)
    · right; right; exact hratio C A B hyB.symm hC hA hB (Or.inr ⟨hBAy, hACy⟩)
    · right; left; exact hratio B C A hyA.symm hB hC hA (Or.inl ⟨hBCy, hCAy⟩)
    · exfalso; linarith
    · left; exact hratio A B C hyC hA hB hC (Or.inr ⟨hCBy, hBAy⟩)
  · have hxA : A.1 ≠ B.1 := by
      intro heq; apply hAB; ext
      · exact heq
      · have : b * (A.2 - B.2) = 0 := by rw [heq] at hA; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    have hxB : B.1 ≠ C.1 := by
      intro heq; apply hBC; ext
      · exact heq
      · have : b * (B.2 - C.2) = 0 := by rw [heq] at hB; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    have hxC : A.1 ≠ C.1 := by
      intro heq; apply hAC; ext
      · exact heq
      · have : b * (A.2 - C.2) = 0 := by rw [heq] at hA; linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hb)
    have hratio : ∀ (P Q R : ℝ × ℝ), P.1 ≠ R.1 →
        a * P.1 + b * P.2 = c → a * Q.1 + b * Q.2 = c → a * R.1 + b * R.2 = c →
        (P.1 < Q.1 ∧ Q.1 < R.1) ∨ (R.1 < Q.1 ∧ Q.1 < P.1) →
        eBetween P Q R := by
      intro P Q R hPR hP hQ hR hord
      let t := (Q.1 - P.1) / (R.1 - P.1)
      have hPR0 : R.1 - P.1 ≠ 0 := sub_ne_zero.mpr hPR.symm
      have ht0 : 0 < t := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      have ht1 : t < 1 := by
        rcases hord with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [div_lt_one (by linarith)]; linarith
        · rw [div_lt_one_of_neg (by linarith)]; linarith
      refine ⟨fun h => hPR (congrArg Prod.fst h), t, ht0, ht1, Prod.ext ?_ ?_⟩
      · dsimp [t]; field_simp [hPR0]; ring
      · have hmul : b * ((1 - t) * P.2 + t * R.2 - Q.2) = 0 := by
          have : b * ((1 - t) * P.2 + t * R.2 - Q.2) =
              (1 - t) * (a * P.1 + b * P.2 - c) + t * (a * R.1 + b * R.2 - c) -
              (a * Q.1 + b * Q.2 - c) - a * ((1 - t) * P.1 + t * R.1 - Q.1) := by ring
          have h2 : (1 - t) * P.1 + t * R.1 - Q.1 = 0 := by
            dsimp [t]; field_simp [hPR0]; ring
          rw [this, hP, hR, hQ, h2]; ring
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)).symm
    rcases lt_or_gt_of_ne hxA with hABx | hBAx <;>
      rcases lt_or_gt_of_ne hxB with hBCx | hCBx <;>
      rcases lt_or_gt_of_ne hxC with hACx | hCAx
    · left; exact hratio A B C hxC hA hB hC (Or.inl ⟨hABx, hBCx⟩)
    · exfalso; linarith
    · right; left; exact hratio B C A hxA.symm hB hC hA (Or.inr ⟨hACx, hCBx⟩)
    · right; right; exact hratio C A B hxB.symm hC hA hB (Or.inl ⟨hCAx, hABx⟩)
    · right; right; exact hratio C A B hxB.symm hC hA hB (Or.inr ⟨hBAx, hACx⟩)
    · right; left; exact hratio B C A hxA.symm hB hC hA (Or.inl ⟨hBCx, hCAx⟩)
    · exfalso; linarith
    · left; exact hratio A B C hxC hA hB hC (Or.inr ⟨hCBx, hBAx⟩)

/-- The standard Euclidean plane `ℝ²` as a `NeutralPlane`. -/
def euclideanPlane : NeutralPlane where
  Point := ℝ × ℝ
  Line := ELine
  Incid P ℓ := P ∈ ℓ.1
  Between := eBetween
  line_unique := eLine_through_points
  line_two_points := eLine_two_points
  exists_three_noncollinear := by
    refine ⟨(0, 0), (1, 0), (0, 1), by norm_num, by norm_num, by norm_num, ?_⟩
    rintro ⟨ℓ, h0, h1, h2⟩
    obtain ⟨a, b, c, hab, hS⟩ := ℓ.2
    rw [hS] at h0 h1 h2
    simp only [Set.mem_ofPred_eq, mul_zero, add_zero, mul_one, zero_add] at h0 h1 h2
    rcases hab with ha | hb
    · exact ha (by linarith)
    · exact hb (by linarith)
  between_symm := by
    rintro A B C ⟨hAC, t, ht0, ht1, hB⟩
    refine ⟨hAC.symm, 1 - t, by linarith, by linarith, ?_⟩
    rw [hB]; ext <;> ring
  between_distinct := by
    rintro A B C ⟨hAC, t, ht0, ht1, hB⟩
    refine ⟨?_, ?_, hAC⟩
    · intro hAB; apply hAC
      have h1 : t * (C.1 - A.1) = 0 := by
        have := congrArg Prod.fst hB; rw [← hAB] at this; linarith
      have h2 : t * (C.2 - A.2) = 0 := by
        have := congrArg Prod.snd hB; rw [← hAB] at this; linarith
      ext
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left ht0.ne')).symm
      · exact (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left ht0.ne')).symm
    · intro hBC; apply hAC
      have h1t : 1 - t ≠ 0 := by linarith
      have h1 : (1 - t) * (A.1 - C.1) = 0 := by
        have := congrArg Prod.fst hB; rw [hBC] at this; linarith
      have h2 : (1 - t) * (A.2 - C.2) = 0 := by
        have := congrArg Prod.snd hB; rw [hBC] at this; linarith
      ext
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left h1t)
      · exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h1t)
  between_collinear := by
    rintro A B C ⟨hAC, t, _, _, hB⟩
    obtain ⟨ℓ, ⟨hA, hC⟩, _⟩ := eLine_through_points A C hAC
    refine ⟨ℓ, hA, ?_, hC⟩
    obtain ⟨a, b, c, _, hS⟩ := ℓ.2
    rw [hS] at hA hC ⊢
    simp only [Set.mem_ofPred_eq] at hA hC ⊢
    rw [hB]
    have : a * ((1 - t) * A.1 + t * C.1) + b * ((1 - t) * A.2 + t * C.2) =
        (1 - t) * (a * A.1 + b * A.2) + t * (a * C.1 + b * C.2) := by ring
    rw [this, hA, hC]; ring
  between_extend := by
    intro A B hAB
    refine ⟨(2 * B.1 - A.1, 2 * B.2 - A.2), ?_, 1 / 2, by norm_num, by norm_num, ?_⟩
    · intro h; apply hAB; ext <;> linarith [congrArg Prod.fst h, congrArg Prod.snd h]
    · ext <;> ring
  between_trichotomy := by
    rintro A B C hAB hBC hAC ⟨ℓ, hA, hB, hC⟩
    exact eBetween_collinear_coords hAB hBC hAC hA hB hC
  pasch := eBetween_pasch

/-- `euclideanPlane` satisfies Playfair's parallel postulate. -/
theorem euclideanPlane_playfair : euclideanPlane.SatisfiesPlayfair := by
  intro ℓ P hP
  obtain ⟨a, b, c, hab, hS⟩ := ℓ.2
  let c' := a * P.1 + b * P.2
  let m : ELine := ⟨{p | a * p.1 + b * p.2 = c'}, a, b, c', hab, rfl⟩
  have hPm : euclideanPlane.Incid P m := rfl
  have hpar : euclideanPlane.Parallel ℓ m := by
    intro Q ⟨hQℓ, hQm⟩
    change Q ∈ ℓ.1 at hQℓ
    change Q ∈ m.1 at hQm
    change ¬ (P ∈ ℓ.1) at hP
    rw [hS] at hQℓ hP
    change a * Q.1 + b * Q.2 = c at hQℓ
    change ¬ (a * P.1 + b * P.2 = c) at hP
    change a * Q.1 + b * Q.2 = c' at hQm
    apply hP
    linarith
  refine ⟨m, ⟨hPm, hpar⟩, ?_⟩
  intro m' ⟨hPm', hpar'⟩
  obtain ⟨a', b', c'', hab', hS'⟩ := m'.2
  apply Subtype.ext
  rw [hS']
  change {p : ℝ × ℝ | a' * p.1 + b' * p.2 = c''} = {p : ℝ × ℝ | a * p.1 + b * p.2 = c'}
  have hdet : a * b' - a' * b = 0 := by
    by_contra hdet0
    let D := a * b' - a' * b
    let x := (c * b' - c'' * b) / D
    let y := (a * c'' - a' * c) / D
    apply hpar' ((x, y) : euclideanPlane.Point)
    change (x, y) ∈ ℓ.1 ∧ (x, y) ∈ m'.1
    rw [hS, hS']
    simp only [Set.mem_ofPred_eq]
    have hD : D ≠ 0 := hdet0
    constructor
    · dsimp [x, y]; field_simp [hD]; dsimp [D]; ring
    · dsimp [x, y]; field_simp [hD]; dsimp [D]; ring
  change P ∈ m'.1 at hPm'
  rw [hS'] at hPm'
  have hP_eq : a * P.1 + b * P.2 = c' := rfl
  ext p
  simp only [Set.mem_ofPred_eq]
  rcases hab with ha | hb
  · have ha' : a' ≠ 0 := by
      intro ha'
      have hb' : b' ≠ 0 := hab'.resolve_left (by simp [ha'])
      have : a * b' = 0 := by
        calc a * b' = a' * b := sub_eq_zero.mp hdet
          _ = 0 := by simp [ha']
      exact (mul_ne_zero ha hb') this
    constructor <;> intro hp
    · have hmul : a' * (a * p.1 + b * p.2 - c') = 0 := by
        calc a' * (a * p.1 + b * p.2 - c')
            = a' * (a * p.1 + b * p.2 - (a * P.1 + b * P.2)) := by rw [hP_eq]
          _ = a * (a' * p.1 + b' * p.2 - (a' * P.1 + b' * P.2)) -
              (a * b' - a' * b) * (p.2 - P.2) := by ring
          _ = a * (c'' - c'') - 0 * (p.2 - P.2) := by rw [hp, hPm', hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha')
    · have hmul : a * (a' * p.1 + b' * p.2 - c'') = 0 := by
        calc a * (a' * p.1 + b' * p.2 - c'')
            = a * (a' * p.1 + b' * p.2 - (a' * P.1 + b' * P.2)) := by rw [hPm']
          _ = a' * (a * p.1 + b * p.2 - (a * P.1 + b * P.2)) +
              (a * b' - a' * b) * (p.2 - P.2) := by ring
          _ = a' * (c' - c') + 0 * (p.2 - P.2) := by rw [hp, hP_eq, hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
  · have hb' : b' ≠ 0 := by
      intro hb'
      have ha' : a' ≠ 0 := hab'.resolve_right (by simp [hb'])
      have : a' * b = 0 := by
        calc a' * b = a * b' := (sub_eq_zero.mp hdet).symm
          _ = 0 := by simp [hb']
      exact (mul_ne_zero ha' hb) this
    constructor <;> intro hp
    · have hmul : b' * (a * p.1 + b * p.2 - c') = 0 := by
        calc b' * (a * p.1 + b * p.2 - c')
            = b' * (a * p.1 + b * p.2 - (a * P.1 + b * P.2)) := by rw [hP_eq]
          _ = b * (a' * p.1 + b' * p.2 - (a' * P.1 + b' * P.2)) +
              (a * b' - a' * b) * (p.1 - P.1) := by ring
          _ = b * (c'' - c'') + 0 * (p.1 - P.1) := by rw [hp, hPm', hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb')
    · have hmul : b * (a' * p.1 + b' * p.2 - c'') = 0 := by
        calc b * (a' * p.1 + b' * p.2 - c'')
            = b * (a' * p.1 + b' * p.2 - (a' * P.1 + b' * P.2)) := by rw [hPm']
          _ = b' * (a * p.1 + b * p.2 - (a * P.1 + b * P.2)) -
              (a * b' - a' * b) * (p.1 - P.1) := by ring
          _ = b' * (c' - c') - 0 * (p.1 - P.1) := by rw [hp, hP_eq, hdet]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hb)

/-! ### 2. Beltrami-Klein Open Unit Disk Model -/

/-- A point in the Beltrami-Klein open unit disk `{p ∈ ℝ² : p.1^2 + p.2^2 < 1}`. -/
@[expose] def KPoint : Type :=
  { p : ℝ × ℝ // p.1 ^ 2 + p.2 ^ 2 < 1 }

/-- A line in the Beltrami-Klein model: a nonempty open chord `{p ∈ KPoint | a * p.1.1 + b * p.1.2 = c}`. -/
@[expose] def KLine : Type :=
  { S : Set KPoint // ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧
    (∃ p : KPoint, a * p.1.1 + b * p.1.2 = c) ∧
    S = {p : KPoint | a * p.1.1 + b * p.1.2 = c} }

private lemma disk_convex {u v : ℝ × ℝ} (hu : u.1 ^ 2 + u.2 ^ 2 < 1) (hv : v.1 ^ 2 + v.2 ^ 2 < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) * u.1 + t * v.1) ^ 2 + ((1 - t) * u.2 + t * v.2) ^ 2 < 1 := by
  have hid : ((1 - t) * u.1 + t * v.1) ^ 2 + ((1 - t) * u.2 + t * v.2) ^ 2 =
      (1 - t) * (u.1 ^ 2 + u.2 ^ 2) + t * (v.1 ^ 2 + v.2 ^ 2) -
        t * (1 - t) * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by ring
  have hnonneg : 0 ≤ t * (1 - t) * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) := by
    apply mul_nonneg (mul_nonneg ht0 (by linarith))
    positivity
  have hcomb : (1 - t) * (u.1 ^ 2 + u.2 ^ 2) + t * (v.1 ^ 2 + v.2 ^ 2) < (1 - t) * 1 + t * 1 := by
    rcases eq_or_lt_of_le ht0 with rfl | ht0'
    · simp [hu]
    · rcases eq_or_lt_of_le ht1 with rfl | ht1'
      · simp [hv]
      · nlinarith
  linarith

private lemma kLine_eq_of_two_points {a₁ b₁ c₁ a₂ b₂ c₂ : ℝ}
    (h₁ : a₁ ≠ 0 ∨ b₁ ≠ 0) (h₂ : a₂ ≠ 0 ∨ b₂ ≠ 0)
    {P Q : KPoint} (hPQ : P ≠ Q)
    (hP₁ : a₁ * P.1.1 + b₁ * P.1.2 = c₁) (hQ₁ : a₁ * Q.1.1 + b₁ * Q.1.2 = c₁)
    (hP₂ : a₂ * P.1.1 + b₂ * P.1.2 = c₂) (hQ₂ : a₂ * Q.1.1 + b₂ * Q.1.2 = c₂) :
    {p : KPoint | a₁ * p.1.1 + b₁ * p.1.2 = c₁} = {p : KPoint | a₂ * p.1.1 + b₂ * p.1.2 = c₂} := by
  have hPQ' : P.1 ≠ Q.1 := fun h => hPQ (Subtype.ext h)
  have hE := eLine_eq_of_two_points h₁ h₂ hPQ' hP₁ hQ₁ hP₂ hQ₂
  ext p
  have hp := Set.ext_iff.mp hE p.1
  simpa using hp

private lemma kLine_through_points (P Q : KPoint) (hPQ : P ≠ Q) :
    ∃! ℓ : KLine, P ∈ ℓ.1 ∧ Q ∈ ℓ.1 := by
  let a := Q.1.2 - P.1.2
  let b := P.1.1 - Q.1.1
  let c := a * P.1.1 + b * P.1.2
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push Not at h
    apply hPQ
    apply Subtype.ext
    ext <;> linarith
  refine ⟨⟨{p : KPoint | a * p.1.1 + b * p.1.2 = c}, a, b, c, hab, ⟨P, rfl⟩, rfl⟩, ⟨rfl, ?_⟩, ?_⟩
  · dsimp [a, b, c]; ring
  · intro ℓ' ⟨hP', hQ'⟩
    obtain ⟨a', b', c', hab', _, hS'⟩ := ℓ'.2
    apply Subtype.ext
    rw [hS']
    rw [hS'] at hP' hQ'
    exact (kLine_eq_of_two_points hab hab' hPQ rfl (by dsimp [a, b, c]; ring) hP' hQ').symm

private lemma kLine_two_points (ℓ : KLine) :
    ∃ P Q : KPoint, P ≠ Q ∧ P ∈ ℓ.1 ∧ Q ∈ ℓ.1 := by
  obtain ⟨a, b, c, hab, ⟨P, hP⟩, hS⟩ := ℓ.2
  rw [hS]
  let r : ℝ := 1 - (P.1.1 ^ 2 + P.1.2 ^ 2)
  have hr : 0 < r := sub_pos.mpr P.2
  let M : ℝ := 2 * |P.1.1 * (-b) + P.1.2 * a| + (a ^ 2 + b ^ 2) + 1
  have hM : 1 ≤ M := by
    have : 0 ≤ 2 * |P.1.1 * (-b) + P.1.2 * a| + (a ^ 2 + b ^ 2) := by positivity
    linarith
  let δ : ℝ := min (1 / 2) (r / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hr (by positivity))
  have hδ_le1 : δ ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hδ_lt : δ * M < r := by
    have h1 : δ ≤ r / (2 * M) := min_le_right _ _
    have h2 : δ * M ≤ r / 2 := by
      calc δ * M ≤ (r / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = r / 2 := by field_simp [show M ≠ 0 by linarith]
    linarith
  let q : ℝ × ℝ := (P.1.1 + δ * (-b), P.1.2 + δ * a)
  have hq_disk : q.1 ^ 2 + q.2 ^ 2 < 1 := by
    have hexp : q.1 ^ 2 + q.2 ^ 2 =
        (P.1.1 ^ 2 + P.1.2 ^ 2) + 2 * δ * (P.1.1 * (-b) + P.1.2 * a) + δ ^ 2 * (a ^ 2 + b ^ 2) := by
      dsimp [q]; ring
    have h1 : 2 * δ * (P.1.1 * (-b) + P.1.2 * a) ≤ δ * (2 * |P.1.1 * (-b) + P.1.2 * a|) := by
      have : P.1.1 * (-b) + P.1.2 * a ≤ |P.1.1 * (-b) + P.1.2 * a| := le_abs_self _
      nlinarith
    have h2 : δ ^ 2 * (a ^ 2 + b ^ 2) ≤ δ * (a ^ 2 + b ^ 2) := by
      have hsq : δ ^ 2 ≤ δ := by nlinarith
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    have h3 : 2 * δ * (P.1.1 * (-b) + P.1.2 * a) + δ ^ 2 * (a ^ 2 + b ^ 2) < r := by
      have : δ * (2 * |P.1.1 * (-b) + P.1.2 * a| + (a ^ 2 + b ^ 2)) ≤ δ * M := by
        apply mul_le_mul_of_nonneg_left _ hδ_pos.le
        dsimp [M]; linarith
      linarith
    dsimp [r] at h3
    linarith
  let Q : KPoint := ⟨q, hq_disk⟩
  refine ⟨P, Q, ?_, hP, ?_⟩
  · intro hPQ
    have hqeq : P.1 = q := congrArg Subtype.val hPQ
    have hx : δ * (-b) = 0 := by linarith [congrArg Prod.fst hqeq]
    have hy : δ * a = 0 := by linarith [congrArg Prod.snd hqeq]
    rcases hab with ha | hb
    · exact ha ((mul_eq_zero.mp hy).resolve_left hδ_pos.ne')
    · exact hb (neg_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hδ_pos.ne'))
  · change a * (P.1.1 + δ * (-b)) + b * (P.1.2 + δ * a) = c
    linarith [hP, show a * (P.1.1 + δ * (-b)) + b * (P.1.2 + δ * a) = a * P.1.1 + b * P.1.2 by ring]

/-- The Beltrami-Klein open unit disk model as a `NeutralPlane`. -/
def kleinDiskPlane : NeutralPlane where
  Point := KPoint
  Line := KLine
  Incid P ℓ := P ∈ ℓ.1
  Between A B C := eBetween A.1 B.1 C.1
  line_unique := kLine_through_points
  line_two_points := kLine_two_points
  exists_three_noncollinear := by
    let P : KPoint := ⟨(0, 0), by norm_num⟩
    let Q : KPoint := ⟨(1 / 2, 0), by norm_num⟩
    let R : KPoint := ⟨(0, 1 / 2), by norm_num⟩
    refine ⟨P, Q, R, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg (fun z : KPoint => z.1.1) h; norm_num [P, Q] at this
    · intro h; have := congrArg (fun z : KPoint => z.1.1) h; norm_num [Q, R] at this
    · intro h; have := congrArg (fun z : KPoint => z.1.2) h; norm_num [P, R] at this
    · rintro ⟨ℓ, hP, hQ, hR⟩
      obtain ⟨a, b, c, hab, _, hS⟩ := ℓ.2
      change P ∈ ℓ.1 at hP
      change Q ∈ ℓ.1 at hQ
      change R ∈ ℓ.1 at hR
      rw [hS] at hP hQ hR
      change a * 0 + b * 0 = c at hP
      change a * (1 / 2) + b * 0 = c at hQ
      change a * 0 + b * (1 / 2) = c at hR
      rcases hab with ha | hb
      · exact ha (by linarith)
      · exact hb (by linarith)
  between_symm A B C h := euclideanPlane.between_symm A.1 B.1 C.1 h
  between_distinct A B C h := by
    obtain ⟨hAB, hBC, hAC⟩ := euclideanPlane.between_distinct A.1 B.1 C.1 h
    exact ⟨fun h' => hAB (congrArg Subtype.val h'),
      fun h' => hBC (congrArg Subtype.val h'),
      fun h' => hAC (congrArg Subtype.val h')⟩
  between_collinear := by
    rintro A B C ⟨hAC, t, _, _, hB⟩
    obtain ⟨ℓ, ⟨hA, hC⟩, _⟩ := kLine_through_points A C (fun h => hAC (congrArg Subtype.val h))
    refine ⟨ℓ, hA, ?_, hC⟩
    obtain ⟨a, b, c, _, _, hS⟩ := ℓ.2
    rw [hS] at hA hC ⊢
    simp only [Set.mem_ofPred_eq] at hA hC ⊢
    rw [hB]
    have : a * ((1 - t) * A.1.1 + t * C.1.1) + b * ((1 - t) * A.1.2 + t * C.1.2) =
        (1 - t) * (a * A.1.1 + b * A.1.2) + t * (a * C.1.1 + b * C.1.2) := by ring
    rw [this, hA, hC]; ring
  between_extend := by
    intro A B hAB
    have hAB' : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    let dx := B.1.1 - A.1.1
    let dy := B.1.2 - A.1.2
    let d2 := dx ^ 2 + dy ^ 2
    have hd2 : 0 < d2 := by
      by_contra hle
      have h0 : d2 = 0 := le_antisymm (le_of_not_gt hle) (by positivity)
      apply hAB'
      have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
      ext <;> linarith
    let r : ℝ := 1 - (B.1.1 ^ 2 + B.1.2 ^ 2)
    have hr : 0 < r := sub_pos.mpr B.2
    let M : ℝ := 2 * |B.1.1 * dx + B.1.2 * dy| + d2 + 1
    have hM : 1 ≤ M := by
      have : 0 ≤ 2 * |B.1.1 * dx + B.1.2 * dy| + d2 := by positivity
      linarith
    let s : ℝ := min (1 / 2) (r / (2 * M))
    have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hr (by positivity))
    have hs_le1 : s ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
    have hs_lt : s * M < r := by
      have h1 : s ≤ r / (2 * M) := min_le_right _ _
      have h2 : s * M ≤ r / 2 := by
        calc s * M ≤ (r / (2 * M)) * M := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = r / 2 := by field_simp [show M ≠ 0 by linarith]
      linarith
    let c : ℝ × ℝ := (B.1.1 + s * dx, B.1.2 + s * dy)
    have hc_disk : c.1 ^ 2 + c.2 ^ 2 < 1 := by
      have hexp : c.1 ^ 2 + c.2 ^ 2 =
          (B.1.1 ^ 2 + B.1.2 ^ 2) + 2 * s * (B.1.1 * dx + B.1.2 * dy) + s ^ 2 * d2 := by
        dsimp [c, d2]; ring
      have h1 : 2 * s * (B.1.1 * dx + B.1.2 * dy) ≤ s * (2 * |B.1.1 * dx + B.1.2 * dy|) := by
        have : B.1.1 * dx + B.1.2 * dy ≤ |B.1.1 * dx + B.1.2 * dy| := le_abs_self _
        nlinarith
      have h2 : s ^ 2 * d2 ≤ s * d2 := by
        have hsq : s ^ 2 ≤ s := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq hd2.le
      have h3 : 2 * s * (B.1.1 * dx + B.1.2 * dy) + s ^ 2 * d2 < r := by
        have : s * (2 * |B.1.1 * dx + B.1.2 * dy| + d2) ≤ s * M := by
          apply mul_le_mul_of_nonneg_left _ hs_pos.le
          dsimp [M]; linarith
        linarith
      dsimp [r] at h3
      linarith
    let C : KPoint := ⟨c, hc_disk⟩
    let t : ℝ := 1 / (1 + s)
    refine ⟨C, ?_, t, by positivity, by rw [div_lt_one (by linarith)]; linarith, ?_⟩
    · intro hAC
      have h1 : (1 + s) * dx = 0 := by
        have := congrArg Prod.fst hAC
        dsimp [C, c, dx] at this ⊢; linarith
      have h2 : (1 + s) * dy = 0 := by
        have := congrArg Prod.snd hAC
        dsimp [C, c, dy] at this ⊢; linarith
      apply hAB'
      have h1s : 1 + s ≠ 0 := by linarith
      ext
      · linarith [(mul_eq_zero.mp h1).resolve_left h1s]
      · linarith [(mul_eq_zero.mp h2).resolve_left h1s]
    · ext
      · dsimp [C, c, t, dx]; field_simp [show 1 + s ≠ 0 by linarith]; ring
      · dsimp [C, c, t, dy]; field_simp [show 1 + s ≠ 0 by linarith]; ring
  between_trichotomy := by
    rintro A B C hAB hBC hAC ⟨ℓ, hA, hB, hC⟩
    obtain ⟨a, b, c, hab, _, hS⟩ := ℓ.2
    let ℓE : ELine := ⟨{p | a * p.1 + b * p.2 = c}, a, b, c, hab, rfl⟩
    rw [hS] at hA hB hC
    exact eBetween_collinear_coords
      (fun h => hAB (Subtype.ext h)) (fun h => hBC (Subtype.ext h)) (fun h => hAC (Subtype.ext h))
      (ℓ := ℓE) hA hB hC
  pasch := by
    intro A B C ℓ hnon hA hB hC ⟨D, hD, hADB⟩
    obtain ⟨a, b, c, hab, _, hS⟩ := ℓ.2
    let ℓE : ELine := ⟨{p | a * p.1 + b * p.2 = c}, a, b, c, hab, rfl⟩
    have hnonE : ¬ ∃ m : ELine, A.1 ∈ m.1 ∧ B.1 ∈ m.1 ∧ C.1 ∈ m.1 := by
      rintro ⟨m, hmA, hmB, hmC⟩
      obtain ⟨a', b', c', hab', hmS⟩ := m.2
      rw [hmS] at hmA hmB hmC
      let mK : KLine := ⟨{p : KPoint | a' * p.1.1 + b' * p.1.2 = c'},
        a', b', c', hab', ⟨A, hmA⟩, rfl⟩
      exact hnon ⟨mK, hmA, hmB, hmC⟩
    rw [hS] at hA hB hC hD
    have hPasch := eBetween_pasch A.1 B.1 C.1 ℓE hnonE hA hB hC ⟨D.1, hD, hADB⟩
    rcases hPasch with ⟨E, hEℓ, _, s, hs0, hs1, hEeq⟩ | ⟨E, hEℓ, _, s, hs0, hs1, hEeq⟩
    · left
      have hE_disk : E.1 ^ 2 + E.2 ^ 2 < 1 := by
        rw [hEeq]; exact disk_convex A.2 C.2 hs0.le hs1.le
      refine ⟨⟨E, hE_disk⟩, ?_, ?_⟩
      · rw [hS]; exact hEℓ
      · exact ⟨fun h => by
          exfalso; apply hnonE
          by_cases hAB_eq : A.1 = B.1
          · obtain ⟨m, hm⟩ := eLine_of_point A.1
            exact ⟨m, hm, hAB_eq ▸ hm, h ▸ hm⟩
          · obtain ⟨m, ⟨hmA, hmB⟩, _⟩ := eLine_through_points A.1 B.1 hAB_eq
            exact ⟨m, hmA, hmB, h ▸ hmA⟩, s, hs0, hs1, hEeq⟩
    · right
      have hE_disk : E.1 ^ 2 + E.2 ^ 2 < 1 := by
        rw [hEeq]; exact disk_convex B.2 C.2 hs0.le hs1.le
      refine ⟨⟨E, hE_disk⟩, ?_, ?_⟩
      · rw [hS]; exact hEℓ
      · exact ⟨fun h => by
          exfalso; apply hnonE
          by_cases hAB_eq : A.1 = B.1
          · obtain ⟨m, hm⟩ := eLine_of_point A.1
            exact ⟨m, hm, hAB_eq ▸ hm, by rw [← h, ← hAB_eq]; exact hm⟩
          · obtain ⟨m, ⟨hmA, hmB⟩, _⟩ := eLine_through_points A.1 B.1 hAB_eq
            exact ⟨m, hmA, hmB, h ▸ hmB⟩, s, hs0, hs1, hEeq⟩

/-- The Beltrami-Klein model violates Playfair's parallel postulate by exhibiting infinitely
many distinct lines through `(0, 1/2)` disjoint from the chord `y = 0`. -/
theorem kleinDiskPlane_hyperbolic : kleinDiskPlane.SatisfiesHyperbolicParallel := by
  let P₀ : KPoint := ⟨(0, 0), by norm_num⟩
  let ℓ : KLine := ⟨{p : KPoint | (0 : ℝ) * p.1.1 + 1 * p.1.2 = 0},
    0, 1, 0, Or.inr one_ne_zero, ⟨P₀, by simp [P₀]⟩, rfl⟩
  let P : KPoint := ⟨(0, 1 / 2), by norm_num⟩
  have hP_not : ¬ kleinDiskPlane.Incid P ℓ := by
    intro h
    change (0 : ℝ) * 0 + 1 * (1 / 2) = 0 at h
    norm_num at h
  let lineOfSlope (m : ℝ) : KLine :=
    ⟨{p : KPoint | m * p.1.1 + (-1) * p.1.2 = -1 / 2},
      m, -1, -1 / 2, Or.inr (by norm_num), ⟨P, by norm_num [P]⟩, rfl⟩
  refine ⟨ℓ, P, hP_not, ?_⟩
  have hIoo : Set.Infinite (Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ)) := Set.Ioo_infinite (by norm_num)
  refine (hIoo.image (f := lineOfSlope) ?_).mono ?_
  · intro m₁ hm₁ m₂ hm₂ heq
    have hq_disk : (1 / 2 : ℝ) ^ 2 + (m₁ * (1 / 2) + 1 / 2) ^ 2 < 1 := by
      have h1 : -(3 / 4 : ℝ) < m₁ * (1 / 2) + 1 / 2 := by linarith [hm₁.1]
      have h2 : m₁ * (1 / 2) + 1 / 2 < 3 / 4 := by linarith [hm₁.2]
      nlinarith
    let Q : KPoint := ⟨(1 / 2, m₁ * (1 / 2) + 1 / 2), hq_disk⟩
    have hQ1 : Q ∈ (lineOfSlope m₁).1 := by
      change m₁ * (1 / 2) + (-1) * (m₁ * (1 / 2) + 1 / 2) = -1 / 2
      ring
    have hQ2 : Q ∈ (lineOfSlope m₂).1 := by rw [← heq]; exact hQ1
    change m₂ * (1 / 2) + (-1) * (m₁ * (1 / 2) + 1 / 2) = -1 / 2 at hQ2
    linarith
  · rintro _ ⟨m, hm, rfl⟩
    refine ⟨by change m * 0 + (-1) * (1 / 2) = -1 / 2; norm_num, fun Q ⟨hQℓ, hQm⟩ => ?_⟩
    change (0 : ℝ) * Q.1.1 + 1 * Q.1.2 = 0 at hQℓ
    change m * Q.1.1 + (-1) * Q.1.2 = -1 / 2 at hQm
    have hQ2 : Q.1.2 = 0 := by linarith
    have hQx_sq : Q.1.1 ^ 2 < 1 := by nlinarith [Q.2, sq_nonneg Q.1.2]
    have hQx_lt : |Q.1.1| < 1 := by
      rw [abs_lt]; constructor <;> nlinarith
    have hm_lt : |m| < 1 / 2 := abs_lt.mpr ⟨by linarith [hm.1], hm.2⟩
    have hmul : m * Q.1.1 = -1 / 2 := by linarith
    have hmul_lt : |m * Q.1.1| < 1 / 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg m, abs_nonneg Q.1.1]
    rw [hmul] at hmul_lt
    norm_num at hmul_lt

theorem kleinDiskPlane_not_playfair : ¬ kleinDiskPlane.SatisfiesPlayfair :=
  NeutralPlane.not_playfair_of_hyperbolic kleinDiskPlane_hyperbolic

/-- **Independence of the Parallel Postulate**:
There exist models of neutral incidence-and-betweenness plane geometry (`NeutralPlane`)
that satisfy Playfair's parallel postulate (`euclideanPlane`), and models that violate it
(`kleinDiskPlane`, which satisfies `SatisfiesHyperbolicParallel`). -/
theorem parallel_postulate_independent :
    (∃ G : NeutralPlane, G.SatisfiesPlayfair) ∧
    (∃ G : NeutralPlane, ¬ G.SatisfiesPlayfair ∧ G.SatisfiesHyperbolicParallel) :=
  ⟨⟨euclideanPlane, euclideanPlane_playfair⟩,
   ⟨kleinDiskPlane, kleinDiskPlane_not_playfair, kleinDiskPlane_hyperbolic⟩⟩

end ParallelPostulateIndependence
