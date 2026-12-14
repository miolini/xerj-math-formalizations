module

public import Mathlib

/-!
# Seifert-van Kampen Theorem

This file formalizes the Seifert-van Kampen theorem for fundamental groups:
given a topological space `X` covered by two open sets `U` and `V` (`U ∪ V = Set.univ`) such
that `U`, `V`, and `U ∩ V` are path-connected, and a basepoint `x₀ ∈ U ∩ V`, any pair of group
homomorphisms `φU : FundamentalGroup U ⟨x₀, hx₀U⟩ →* G` and
`φV : FundamentalGroup V ⟨x₀, hx₀V⟩ →* G` that agree on `FundamentalGroup (U ∩ V : Set X) ⟨x₀, hx₀U, hx₀V⟩`
extend uniquely to a group homomorphism `Φ : FundamentalGroup X x₀ →* G`.
-/

@[expose] public section

namespace SeifertVanKampen

open scoped unitInterval

section GridAlgebra

/-- Left-associated product `a 0 * a 1 * ... * a (n - 1)` in an arbitrary monoid. -/
def monoidProd {G : Type*} [Monoid G] (a : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => monoidProd a n * a n

@[simp] lemma monoidProd_zero {G : Type*} [Monoid G] (a : ℕ → G) : monoidProd a 0 = 1 := rfl
@[simp] lemma monoidProd_succ {G : Type*} [Monoid G] (a : ℕ → G) (n : ℕ) :
    monoidProd a (n + 1) = monoidProd a n * a n := rfl

/-- Grid telescoping lemma in an arbitrary monoid: if `b 0 = 1`, `b M = 1`, and
`a i * b (i + 1) = b i * a' i` for all `i < M`, then `monoidProd a M = monoidProd a' M`. -/
lemma monoidProd_eq_of_grid {G : Type*} [Monoid G] (M : ℕ)
    (a a' b : ℕ → G) (hb0 : b 0 = 1) (hbM : b M = 1)
    (hstep : ∀ i < M, a i * b (i + 1) = b i * a' i) :
    monoidProd a M = monoidProd a' M := by
  have hprefix : ∀ k ≤ M, monoidProd a k * b k = b 0 * monoidProd a' k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [monoidProd_succ, mul_assoc, hstep k hk, ← mul_assoc, ih (Nat.le_of_lt hk),
        mul_assoc, monoidProd_succ]
  have hM := hprefix M le_rfl
  rw [hb0, hbM, mul_one, one_mul] at hM
  exact hM

end GridAlgebra

section PathSubdivision

open Path

variable {X : Type*} [TopologicalSpace X]

/-- Restrict a path `p : Path a b` to the subinterval `[s, t]` (for `s ≤ t`). -/
def subpath {a b : X} (p : Path a b) (s t : I) (hst : s ≤ t) : Path (p s) (p t) where
  toFun u := p ⟨(1 - (u : ℝ)) * s + (u : ℝ) * t, by
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hst' : (s : ℝ) ≤ t := hst
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    constructor <;> nlinarith⟩
  continuous_toFun := by
    refine p.continuous.comp (Continuous.subtype_mk ?_ _)
    fun_prop
  source' := by simp
  target' := by simp

lemma subpath_mem_image {a b : X} (p : Path a b) {s t : I} (hst : s ≤ t) (u : I) :
    subpath p s t hst u ∈ p '' Set.Icc s t := by
  refine ⟨⟨(1 - (u : ℝ)) * s + (u : ℝ) * t, ?_⟩, ?_, rfl⟩
  · have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hst' : (s : ℝ) ≤ t := hst
    constructor <;> nlinarith [s.2.1, t.2.2]
  · have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hst' : (s : ℝ) ≤ t := hst
    constructor <;> rw [← Subtype.coe_le_coe] <;> dsimp <;> nlinarith

/-- Lift a path in `X` whose image lies in `S : Set X` to a path in `↥S`. -/
def liftPath {S : Set X} {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ S) :
    Path (⟨a, p.source ▸ hp 0⟩ : S) (⟨b, p.target ▸ hp 1⟩ : S) where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk hp
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

/-- Lift `subpath p s t hst` to `↥S` when `p '' Icc s t ⊆ S`. -/
def liftSubpath {S : Set X} {a b : X} (p : Path a b) (s t : I) (hst : s ≤ t)
    (hp : p '' Set.Icc s t ⊆ S) :
    Path (⟨p s, hp ⟨s, Set.left_mem_Icc.mpr hst, rfl⟩⟩ : S)
      (⟨p t, hp ⟨t, Set.right_mem_Icc.mpr hst, rfl⟩⟩ : S) :=
  liftPath (subpath p s t hst) fun u => hp (subpath_mem_image p hst u)

/-- `subpath p 0 1 zero_le_one` is `p` (up to `Path.cast`). -/
lemma subpath_zero_one {a b : X} (p : Path a b) :
    (subpath p 0 1 zero_le_one).cast p.source.symm p.target.symm = p := by
  ext u
  simp [subpath]

/-- On a subinterval `[s, s]`, `subpath p s s le_rfl` is `Path.refl (p s)`. -/
lemma subpath_self {a b : X} (p : Path a b) (s : I) :
    subpath p s s le_rfl = Path.refl (p s) := by
  ext u
  simp [subpath]
  congr 1
  ext
  ring

/-- `subpath p s₁ s₂ h12` concatenated with `subpath p s₂ s₃ h23` is homotopic
to `subpath p s₁ s₃ (h12.trans h23)` inside `S` whenever `p '' Icc s₁ s₃ ⊆ S`. -/
lemma liftSubpath_trans_homotopic {S : Set X} {a b : X} (p : Path a b)
    {s₁ s₂ s₃ : I} (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃) (hp : p '' Set.Icc s₁ s₃ ⊆ S) :
    ((liftSubpath p s₁ s₂ h12 (Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_right h23)) hp)).trans
      (liftSubpath p s₂ s₃ h23 (Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_left h12)) hp))).Homotopic
      (liftSubpath p s₁ s₃ (h12.trans h23) hp) := by
  have hmem : ∀ x : I × I,
      p ⟨(1 - (x.1 : ℝ)) *
        (if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * s₁ + 2 * (x.2 : ℝ) * s₂
         else (1 - (2 * (x.2 : ℝ) - 1)) * s₂ + (2 * (x.2 : ℝ) - 1) * s₃) +
        (x.1 : ℝ) * ((1 - (x.2 : ℝ)) * s₁ + (x.2 : ℝ) * s₃), by
          have hu0 : (0 : ℝ) ≤ x.2 := x.2.2.1
          have hu1 : (x.2 : ℝ) ≤ 1 := x.2.2.2
          have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
          have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
          have h12' : (s₁ : ℝ) ≤ s₂ := h12
          have h23' : (s₂ : ℝ) ≤ s₃ := h23
          have hmid : (s₁ : ℝ) ≤ (if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * s₁ + 2 * (x.2 : ℝ) * s₂
              else (1 - (2 * (x.2 : ℝ) - 1)) * s₂ + (2 * (x.2 : ℝ) - 1) * s₃) ∧
              (if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * s₁ + 2 * (x.2 : ℝ) * s₂
              else (1 - (2 * (x.2 : ℝ) - 1)) * s₂ + (2 * (x.2 : ℝ) - 1) * s₃) ≤ s₃ := by
            split_ifs with h <;> constructor <;> nlinarith
          have hlin : (s₁ : ℝ) ≤ (1 - (x.2 : ℝ)) * s₁ + (x.2 : ℝ) * s₃ ∧
              (1 - (x.2 : ℝ)) * s₁ + (x.2 : ℝ) * s₃ ≤ s₃ := by constructor <;> nlinarith
          constructor <;> nlinarith [s₁.2.1, s₃.2.2]⟩ ∈ S := by
    intro x
    refine hp ⟨_, ?_, rfl⟩
    have hu0 : (0 : ℝ) ≤ x.2 := x.2.2.1
    have hu1 : (x.2 : ℝ) ≤ 1 := x.2.2.2
    have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
    have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
    have h12' : (s₁ : ℝ) ≤ s₂ := h12
    have h23' : (s₂ : ℝ) ≤ s₃ := h23
    have hmid : (s₁ : ℝ) ≤ (if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * s₁ + 2 * (x.2 : ℝ) * s₂
        else (1 - (2 * (x.2 : ℝ) - 1)) * s₂ + (2 * (x.2 : ℝ) - 1) * s₃) ∧
        (if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * s₁ + 2 * (x.2 : ℝ) * s₂
        else (1 - (2 * (x.2 : ℝ) - 1)) * s₂ + (2 * (x.2 : ℝ) - 1) * s₃) ≤ s₃ := by
      split_ifs with h <;> constructor <;> nlinarith
    have hlin : (s₁ : ℝ) ≤ (1 - (x.2 : ℝ)) * s₁ + (x.2 : ℝ) * s₃ ∧
        (1 - (x.2 : ℝ)) * s₁ + (x.2 : ℝ) * s₃ ≤ s₃ := by constructor <;> nlinarith
    constructor <;> rw [← Subtype.coe_le_coe] <;> dsimp <;> nlinarith
  refine ⟨{
    toFun := fun x => ⟨_, hmem x⟩,
    continuous_toFun := by
      refine Continuous.subtype_mk (p.continuous.comp (Continuous.subtype_mk ?_ _)) _
      have hpw : Continuous (fun u : I =>
          if (u : ℝ) ≤ 1 / 2 then (1 - 2 * (u : ℝ)) * s₁ + 2 * (u : ℝ) * s₂
          else (1 - (2 * (u : ℝ) - 1)) * s₂ + (2 * (u : ℝ) - 1) * s₃) := by
        refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_subtypeVal continuous_const ?_
        intro u hu
        rw [hu]
        ring
      have hcomp : Continuous (fun x : I × I =>
          (if (x.2 : ℝ) ≤ 1 / 2 then (1 - 2 * (x.2 : ℝ)) * s₁ + 2 * (x.2 : ℝ) * s₂
           else (1 - (2 * (x.2 : ℝ) - 1)) * s₂ + (2 * (x.2 : ℝ) - 1) * s₃)) :=
        hpw.comp continuous_snd
      fun_prop
    map_zero_left := fun u => by
      ext
      simp only [Path.coe_toContinuousMap, Path.trans_apply, Set.Icc.coe_zero, sub_zero, one_mul,
        zero_mul, add_zero, liftSubpath, liftPath, subpath]
      split_ifs with h
      · exact congrArg p (Subtype.ext (by ring))
      · exact congrArg p (Subtype.ext (by ring))
    map_one_left := fun u => by
      ext
      simp [liftSubpath, liftPath, subpath]
    prop' := fun τ u hu => by
      rcases hu with rfl | rfl
      · ext; simp only [liftSubpath, liftPath, subpath]
        norm_num
        exact congrArg p (Subtype.ext (by ring))
      · ext
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target, liftSubpath,
          liftPath, subpath, Set.Icc.coe_one, mul_one, sub_self, zero_mul, zero_add]
        split_ifs with h
        · exfalso; norm_num at h
        · exact congrArg p (Subtype.ext (by ring))
  }⟩

/-- Horizontal path in `I × I` mapped by `H : C(I × I, X)` from `s₁` to `s₂` at height `t`. -/
def horizPath (H : C(I × I, X)) (s₁ s₂ : I) (hs : s₁ ≤ s₂) (t : I) :
    Path (H (s₁, t)) (H (s₂, t)) where
  toFun u := H (⟨(1 - (u : ℝ)) * s₁ + (u : ℝ) * s₂, by
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hs' : (s₁ : ℝ) ≤ s₂ := hs
    constructor <;> nlinarith [s₁.2.1, s₂.2.2]⟩, t)
  continuous_toFun := by
    refine H.continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_const)
    fun_prop
  source' := by simp
  target' := by simp

/-- Vertical path in `I × I` mapped by `H : C(I × I, X)` from `t₁` to `t₂` at x-coord `s`. -/
def vertPath (H : C(I × I, X)) (s : I) (t₁ t₂ : I) (ht : t₁ ≤ t₂) :
    Path (H (s, t₁)) (H (s, t₂)) where
  toFun u := H (s, ⟨(1 - (u : ℝ)) * t₁ + (u : ℝ) * t₂, by
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have ht' : (t₁ : ℝ) ≤ t₂ := ht
    constructor <;> nlinarith [t₁.2.1, t₂.2.2]⟩)
  continuous_toFun := by
    refine H.continuous.comp (Continuous.prodMk continuous_const (Continuous.subtype_mk ?_ _))
    fun_prop
  source' := by simp
  target' := by simp

lemma horizPath_mem {S : Set X} (H : C(I × I, X)) {s₁ s₂ t₁ t₂ : I}
    (hs : s₁ ≤ s₂) (_ht : t₁ ≤ t₂) (hH : H '' (Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂) ⊆ S)
    {t : I} (ht_mem : t ∈ Set.Icc t₁ t₂) (u : I) :
    horizPath H s₁ s₂ hs t u ∈ S := by
  refine hH ⟨_, ⟨⟨?_, ?_⟩, ht_mem⟩, rfl⟩
  · have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hs' : (s₁ : ℝ) ≤ s₂ := hs
    rw [← Subtype.coe_le_coe]; dsimp; nlinarith
  · have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hs' : (s₁ : ℝ) ≤ s₂ := hs
    rw [← Subtype.coe_le_coe]; dsimp; nlinarith

lemma vertPath_mem {S : Set X} (H : C(I × I, X)) {s₁ s₂ t₁ t₂ : I}
    (_hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) (hH : H '' (Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂) ⊆ S)
    {s : I} (hs_mem : s ∈ Set.Icc s₁ s₂) (u : I) :
    vertPath H s t₁ t₂ ht u ∈ S := by
  refine hH ⟨_, ⟨hs_mem, ⟨?_, ?_⟩⟩, rfl⟩
  · have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have ht' : (t₁ : ℝ) ≤ t₂ := ht
    rw [← Subtype.coe_le_coe]; dsimp; nlinarith
  · have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have ht' : (t₁ : ℝ) ≤ t₂ := ht
    rw [← Subtype.coe_le_coe]; dsimp; nlinarith

/-- On a rectangle `[s₁, s₂] × [t₁, t₂]` mapped into `S` by `H`, the bottom-then-right
boundary path is homotopic inside `S` to the left-then-top boundary path. -/
lemma liftSquare_boundary_homotopic {S : Set X} (H : C(I × I, X))
    {s₁ s₂ t₁ t₂ : I} (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂)
    (hH : H '' (Set.Icc s₁ s₂ ×ˢ Set.Icc t₁ t₂) ⊆ S) :
    ((liftPath (horizPath H s₁ s₂ hs t₁)
        (horizPath_mem H hs ht hH (Set.left_mem_Icc.mpr ht))).trans
      (liftPath (vertPath H s₂ t₁ t₂ ht)
        (vertPath_mem H hs ht hH (Set.right_mem_Icc.mpr hs)))).Homotopic
      ((liftPath (vertPath H s₁ t₁ t₂ ht)
        (vertPath_mem H hs ht hH (Set.left_mem_Icc.mpr hs))).trans
      (liftPath (horizPath H s₁ s₂ hs t₂)
        (horizPath_mem H hs ht hH (Set.right_mem_Icc.mpr ht)))) := by
  let brX : I → ℝ := fun u => if (u : ℝ) ≤ 1 / 2 then 2 * (u : ℝ) else 1
  let brY : I → ℝ := fun u => if (u : ℝ) ≤ 1 / 2 then 0 else 2 * (u : ℝ) - 1
  let ltX : I → ℝ := fun u => if (u : ℝ) ≤ 1 / 2 then 0 else 2 * (u : ℝ) - 1
  let ltY : I → ℝ := fun u => if (u : ℝ) ≤ 1 / 2 then 2 * (u : ℝ) else 1
  have hbrX_cont : Continuous brX := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_subtypeVal continuous_const ?_
    intro u hu; rw [hu]; ring
  have hbrY_cont : Continuous brY := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_subtypeVal continuous_const ?_
    intro u hu; rw [hu]; ring
  have hltX_cont : Continuous ltX := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_subtypeVal continuous_const ?_
    intro u hu; rw [hu]; ring
  have hltY_cont : Continuous ltY := by
    refine Continuous.if_le (by fun_prop) continuous_const continuous_subtypeVal continuous_const ?_
    intro u hu; rw [hu]; ring
  have hbrX_b : ∀ u : I, 0 ≤ brX u ∧ brX u ≤ 1 := fun u => by
    dsimp [brX]; split_ifs with h <;> constructor <;> linarith [u.2.1, u.2.2]
  have hbrY_b : ∀ u : I, 0 ≤ brY u ∧ brY u ≤ 1 := fun u => by
    dsimp [brY]; split_ifs with h <;> constructor <;> linarith [u.2.1, u.2.2]
  have hltX_b : ∀ u : I, 0 ≤ ltX u ∧ ltX u ≤ 1 := fun u => by
    dsimp [ltX]; split_ifs with h <;> constructor <;> linarith [u.2.1, u.2.2]
  have hltY_b : ∀ u : I, 0 ≤ ltY u ∧ ltY u ≤ 1 := fun u => by
    dsimp [ltY]; split_ifs with h <;> constructor <;> linarith [u.2.1, u.2.2]
  have hmem : ∀ x : I × I,
      H (
        ⟨(1 - ((1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2)) * s₁ +
          ((1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2) * s₂, by
            have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
            have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
            have hxb : 0 ≤ (1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2 ∧
                (1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2 ≤ 1 := by
              constructor <;> nlinarith [(hbrX_b x.2).1, (hbrX_b x.2).2, (hltX_b x.2).1, (hltX_b x.2).2]
            have hs' : (s₁ : ℝ) ≤ s₂ := hs
            constructor <;> nlinarith [s₁.2.1, s₂.2.2]⟩,
        ⟨(1 - ((1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2)) * t₁ +
          ((1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2) * t₂, by
            have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
            have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
            have hyb : 0 ≤ (1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2 ∧
                (1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2 ≤ 1 := by
              constructor <;> nlinarith [(hbrY_b x.2).1, (hbrY_b x.2).2, (hltY_b x.2).1, (hltY_b x.2).2]
            have ht' : (t₁ : ℝ) ≤ t₂ := ht
            constructor <;> nlinarith [t₁.2.1, t₂.2.2]⟩) ∈ S := by
    intro x
    refine hH ⟨_, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, rfl⟩
    · have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
      have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
      have hxb : 0 ≤ (1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2 ∧
          (1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2 ≤ 1 := by
        constructor <;> nlinarith [(hbrX_b x.2).1, (hbrX_b x.2).2, (hltX_b x.2).1, (hltX_b x.2).2]
      have hs' : (s₁ : ℝ) ≤ s₂ := hs
      rw [← Subtype.coe_le_coe]; dsimp; nlinarith
    · have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
      have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
      have hxb : 0 ≤ (1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2 ∧
          (1 - (x.1 : ℝ)) * brX x.2 + (x.1 : ℝ) * ltX x.2 ≤ 1 := by
        constructor <;> nlinarith [(hbrX_b x.2).1, (hbrX_b x.2).2, (hltX_b x.2).1, (hltX_b x.2).2]
      have hs' : (s₁ : ℝ) ≤ s₂ := hs
      rw [← Subtype.coe_le_coe]; dsimp; nlinarith
    · have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
      have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
      have hyb : 0 ≤ (1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2 ∧
          (1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2 ≤ 1 := by
        constructor <;> nlinarith [(hbrY_b x.2).1, (hbrY_b x.2).2, (hltY_b x.2).1, (hltY_b x.2).2]
      have ht' : (t₁ : ℝ) ≤ t₂ := ht
      rw [← Subtype.coe_le_coe]; dsimp; nlinarith
    · have hτ0 : (0 : ℝ) ≤ x.1 := x.1.2.1
      have hτ1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
      have hyb : 0 ≤ (1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2 ∧
          (1 - (x.1 : ℝ)) * brY x.2 + (x.1 : ℝ) * ltY x.2 ≤ 1 := by
        constructor <;> nlinarith [(hbrY_b x.2).1, (hbrY_b x.2).2, (hltY_b x.2).1, (hltY_b x.2).2]
      have ht' : (t₁ : ℝ) ≤ t₂ := ht
      rw [← Subtype.coe_le_coe]; dsimp; nlinarith
  refine ⟨{
    toFun := fun x => ⟨_, hmem x⟩,
    continuous_toFun := by
      refine Continuous.subtype_mk (H.continuous.comp (Continuous.prodMk ?_ ?_)) _
      · refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun x : I × I => brX x.2) := hbrX_cont.comp continuous_snd
        have h2 : Continuous (fun x : I × I => ltX x.2) := hltX_cont.comp continuous_snd
        fun_prop
      · refine Continuous.subtype_mk ?_ _
        have h1 : Continuous (fun x : I × I => brY x.2) := hbrY_cont.comp continuous_snd
        have h2 : Continuous (fun x : I × I => ltY x.2) := hltY_cont.comp continuous_snd
        fun_prop
    map_zero_left := fun u => by
      ext
      simp only [Path.coe_toContinuousMap, Path.trans_apply,
        Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, liftPath, horizPath, vertPath,
        brX, brY]
      split_ifs with h
      · exact congrArg H (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
      · exact congrArg H (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
    map_one_left := fun u => by
      ext
      simp only [Path.coe_toContinuousMap, Path.trans_apply,
        Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add, liftPath, horizPath, vertPath,
        ltX, ltY]
      split_ifs with h
      · exact congrArg H (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
      · exact congrArg H (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
    prop' := fun τ u hu => by
      rcases hu with rfl | rfl
      · ext
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.source,
          Set.Icc.coe_zero, brX, brY, ltX, ltY, liftPath, horizPath, vertPath]
        split_ifs with h
        · exact congrArg H (Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)))
        · exfalso; norm_num at h
      · ext
        simp only [ContinuousMap.coe_mk, Path.coe_toContinuousMap, Path.target,
          Set.Icc.coe_one, brX, brY, ltX, ltY, liftPath, horizPath, vertPath]
        split_ifs with h
        · exfalso; norm_num at h
        · exact congrArg H (Prod.ext (Subtype.ext (by norm_num)) (Subtype.ext (by norm_num)))
  }⟩

end PathSubdivision

section MainTheorem

open Path

private lemma exists_conn_path {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hUV_cover : U ∪ V = Set.univ) (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (hUVc : IsPathConnected (U ∩ V)) {x₀ : X} (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V) (x : X) :
    ∃ p : Path x₀ x, (∀ hx : x = x₀, p = (Path.refl x₀).cast rfl hx) ∧
      (x ∈ U ∩ V → ∀ t, p t ∈ U ∩ V) ∧ (x ∈ U → ∀ t, p t ∈ U) ∧ (x ∈ V → ∀ t, p t ∈ V) := by
  by_cases hx0 : x = x₀
  · subst hx0
    exact ⟨Path.refl x, fun _ => rfl, fun h _ => h, fun h _ => h, fun h _ => h⟩
  · by_cases hxUV : x ∈ U ∩ V
    · obtain ⟨γ, hγ⟩ := hUVc.joinedIn x₀ ⟨hx₀U, hx₀V⟩ x hxUV
      refine ⟨γ, fun h => absurd h hx0, fun _ t => hγ t, fun _ t => (hγ t).1, fun _ t => (hγ t).2⟩
    · by_cases hxU : x ∈ U
      · obtain ⟨γ, hγ⟩ := hUc.joinedIn x₀ hx₀U x hxU
        exact ⟨γ, fun h => absurd h hx0, fun h => absurd h hxUV, fun _ t => hγ t,
          fun hxV => absurd ⟨hxU, hxV⟩ hxUV⟩
      · have hxV : x ∈ V := by
          have : x ∈ U ∪ V := hUV_cover ▸ Set.mem_univ x
          exact this.resolve_left hxU
        obtain ⟨γ, hγ⟩ := hVc.joinedIn x₀ hx₀V x hxV
        exact ⟨γ, fun h => absurd h hx0, fun h => absurd h hxUV, fun h => absurd h hxU, fun _ t => hγ t⟩

private lemma monoidProd_congr {G : Type*} [Monoid G] (a b : ℕ → G) (N : ℕ)
    (h : ∀ k < N, a k = b k) : monoidProd a N = monoidProd b N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [monoidProd_succ, monoidProd_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      h N (Nat.lt_succ_self N)]

private lemma monoidProd_eq_one_of_forall {G : Type*} [Monoid G] (a : ℕ → G) (N : ℕ)
    (h : ∀ k < N, a k = 1) : monoidProd a N = 1 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [monoidProd_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h N (Nat.lt_succ_self N),
      one_mul]

private lemma monoidProd_shift {G : Type*} [Monoid G] (a : ℕ → G) (n : ℕ) :
    monoidProd a (n + 1) = a 0 * monoidProd (fun k => a (k + 1)) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [monoidProd_succ, ih, monoidProd_succ, mul_assoc]

private lemma hN_loop_aux {X : Type*} [TopologicalSpace X] {x₀ : X}
    (conn : (x : X) → Path x₀ x) (hconn_x₀ : conn x₀ = Path.refl x₀)
    (p : Path x₀ x₀) (tN : I) (htN : tN = 1) (h0N : 0 ≤ tN) :
    (((conn (p 0)).trans (subpath p 0 tN h0N)).trans (conn (p tN)).symm).Homotopic p := by
  subst htN
  have h01 : (subpath p 0 1 h0N).Homotopic (p.cast p.source p.target) := by
    refine ⟨{
      toFun := fun x => p x.2
      map_zero_left := fun u => congrArg p (Subtype.ext (by simp))
      map_one_left := fun u => rfl
      prop' := fun _ u hu => by rcases hu with rfl | rfl <;> exact congrArg p (Subtype.ext (by simp))
    }⟩
  have hc0 : (conn (p 0)).Homotopic ((Path.refl x₀).cast rfl p.source) := by
    have hp0 : p 0 = x₀ := p.source
    have h_eq : conn (p 0) = (conn x₀).cast rfl p.source := by
      have : ∀ (a : X) (ha : a = x₀), conn a = (conn x₀).cast rfl ha := fun a ha => by subst ha; rfl
      exact this (p 0) hp0
    rw [h_eq, hconn_x₀]
  have hc1 : (conn (p 1)).symm.Homotopic ((Path.refl x₀).cast p.target rfl) := by
    have hp1 : p 1 = x₀ := p.target
    have h_eq : (conn (p 1)).symm = ((conn x₀).cast rfl p.target).symm := by
      have : ∀ (b : X) (hb : b = x₀), (conn b).symm = ((conn x₀).cast rfl hb).symm := fun b hb => by subst hb; rfl
      exact this (p 1) hp1
    have hc1'' : ∀ {b : X} (hb : b = x₀),
        ((Path.refl x₀).cast rfl hb).symm.Homotopic ((Path.refl x₀).cast hb rfl) := by
      intro b hb; subst hb; exact Path.Homotopic.refl _
    rw [h_eq, hconn_x₀]; exact hc1'' p.target
  have h_refl_p : ∀ {a b : X} (ha : a = x₀) (hb : b = x₀) (q : Path a b),
      (((Path.refl x₀).cast rfl ha).trans q).trans ((Path.refl x₀).cast hb rfl) |>.Homotopic
        (q.cast ha.symm hb.symm) := by
    intro a b ha hb q; subst ha; subst hb
    exact ((Path.Homotopic.refl_trans _).hcomp (Path.Homotopic.refl _)).trans
      (Path.Homotopic.trans_refl _)
  exact ((hc0.hcomp h01).hcomp hc1).trans
    (h_refl_p p.source p.target (p.cast p.source p.target))

private lemma path_map_trans {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {a b c : A} (p : Path a b) (q : Path b c) :
    (p.trans q).map hf = (p.map hf).trans (q.map hf) := by
  ext t; simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]; split_ifs <;> rfl

private lemma path_map_symm {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Continuous f) {a b : A} (p : Path a b) :
    p.symm.map hf = (p.map hf).symm := by
  ext t; rfl

private lemma loop_map_aux {X : Type*} [TopologicalSpace X] {x₀ : X}
    (conn : (x : X) → Path x₀ x) (S : Set X) (hx₀S : x₀ ∈ S)
    (hconn_S : ∀ {x : X}, x ∈ S → ∀ t, conn x t ∈ S)
    {a b : X} (q : Path a b) (hq : ∀ t, q t ∈ S) :
    let iS : C(S, X) := ⟨Subtype.val, continuous_subtypeVal⟩
    let s₀ : S := ⟨x₀, hx₀S⟩
    let ha : a ∈ S := q.source ▸ hq 0
    let hb : b ∈ S := q.target ▸ hq 1
    let ca := (liftPath (conn a) (hconn_S ha)).cast (Subtype.ext rfl) rfl
    let cb := (liftPath (conn b) (hconn_S hb)).cast (Subtype.ext rfl) rfl
    FundamentalGroup.map iS s₀ (FundamentalGroup.fromPath ⟦(ca.trans (liftPath q hq)).trans cb.symm⟧) =
      FundamentalGroup.fromPath ⟦((conn a).trans q).trans (conn b).symm⟧ := by
  intro iS s₀ ha hb ca cb
  refine congrArg FundamentalGroup.fromPath (congrArg (Quotient.mk _) ?_)
  dsimp only
  rw [path_map_trans, path_map_trans, path_map_symm]
  ext t'; rfl

private lemma liftPath_trans {X : Type*} [TopologicalSpace X] {S : Set X}
    {a b c : X} {p : Path a b} {q : Path b c}
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (hpq : ∀ t, (p.trans q) t ∈ S) :
    liftPath (p.trans q) hpq = (liftPath p hp).trans (liftPath q hq) := by
  ext t; simp [liftPath, Path.trans_apply]; split_ifs <;> rfl

private lemma path_concat_reassoc {X : Type*} [TopologicalSpace X] {x₀ a b c : X}
    (ca : Path x₀ a) (s1 : Path a b) (s2 : Path b c) (cb : Path x₀ b) (cc : Path x₀ c) :
    ((ca.trans (s1.trans s2)).trans cc.symm).Homotopic
      (((ca.trans s1).trans cb.symm).trans ((cb.trans s2).trans cc.symm)) := by
  have h0 : (ca.trans (s1.trans s2)).Homotopic ((ca.trans s1).trans s2) :=
    (Path.Homotopic.trans_assoc _ _ _).symm
  have h1 : ((ca.trans s1).trans s2).Homotopic
      (((ca.trans s1).trans (cb.symm.trans cb)).trans s2) := by
    refine Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _)
    exact (Path.Homotopic.trans_refl _).symm.trans
      ((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _).symm)
  have h2 : ((((ca.trans s1).trans (cb.symm.trans cb)).trans s2).trans cc.symm).Homotopic
      (((ca.trans s1).trans cb.symm).trans ((cb.trans s2).trans cc.symm)) := by
    have ha1 := Path.Homotopic.trans_assoc (ca.trans s1) cb.symm cb
    have ha2 := Path.Homotopic.trans_assoc ((ca.trans s1).trans cb.symm) cb s2
    exact ((ha1.symm.hcomp (Path.Homotopic.refl _)).trans ha2).hcomp (Path.Homotopic.refl _)
      |>.trans (Path.Homotopic.trans_assoc _ _ _)
  exact ((h0.hcomp (Path.Homotopic.refl _)).trans (h1.hcomp (Path.Homotopic.refl _))).trans h2

private lemma subpath_trans_homotopic {X : Type*} [TopologicalSpace X] {x y : X} (p : Path x y)
    {a c b : I} (hac : a ≤ c) (hcb : c ≤ b) :
    ((subpath p a c hac).trans (subpath p c b hcb)).Homotopic (subpath p a b (hac.trans hcb)) := by
  obtain ⟨H⟩ := liftSubpath_trans_homotopic p hac hcb (Set.subset_univ _)
  refine ⟨{
    toFun := fun z => (H z).1
    map_zero_left := fun u => (congrArg Subtype.val (H.map_zero_left u)).trans (by
      erw [Path.trans_apply, Path.trans_apply]; dsimp only [liftSubpath, liftPath]; split_ifs <;> rfl)
    map_one_left := fun u => congrArg Subtype.val (H.map_one_left u)
    prop' := fun τ u hu => (congrArg Subtype.val (H.prop' τ u hu)).trans (by
      rcases hu with rfl | rfl <;>
      (erw [Path.trans_apply, Path.trans_apply]; dsimp only [liftSubpath, liftPath]; split_ifs <;> rfl))
  }⟩

private lemma path_refl_trans_cast {A : Type*} [TopologicalSpace A] {x y z : A}
    (γ : Path x x) (hx : y = x) (hz : z = x) :
    (((Path.refl x).cast rfl hx).trans ((γ.cast rfl rfl).cast hx hz)).trans
      ((Path.refl x).cast hz rfl) |>.Homotopic γ := by
  subst hx; subst hz
  exact (Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _)

private lemma loop_subpath_zero_one {X : Type*} [TopologicalSpace X] {x₀ : X}
    (conn : ∀ x : X, Path x₀ x) (hconn_x₀ : conn x₀ = Path.refl x₀)
    (S : Set X) (hx₀S : x₀ ∈ S) (hconn_S : ∀ {x : X}, x ∈ S → ∀ t : I, conn x t ∈ S)
    (γ : Path (⟨x₀, hx₀S⟩ : S) ⟨x₀, hx₀S⟩)
    (t01 : ℕ → I) (ht0 : t01 0 = 0) (ht1 : t01 1 = 1) (ht01_le : t01 0 ≤ t01 1)
    (hS01 : ∀ t : I, (subpath (γ.map continuous_subtypeVal) (t01 0) (t01 1) ht01_le) t ∈ S) :
    let p := subpath (γ.map continuous_subtypeVal) (t01 0) (t01 1) ht01_le
    let ha : (γ.map continuous_subtypeVal) (t01 0) ∈ S := p.source ▸ hS01 0
    let hb : (γ.map continuous_subtypeVal) (t01 1) ∈ S := p.target ▸ hS01 1
    let ca := (liftPath (conn ((γ.map continuous_subtypeVal) (t01 0))) (hconn_S ha)).cast (Subtype.ext rfl) rfl
    let cb := (liftPath (conn ((γ.map continuous_subtypeVal) (t01 1))) (hconn_S hb)).cast (Subtype.ext rfl) rfl
    FundamentalGroup.fromPath ⟦(ca.trans (liftPath p hS01)).trans cb.symm⟧ =
      FundamentalGroup.fromPath ⟦γ⟧ := by
  intro p ha hb ca cb
  refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
  let s₀ : S := ⟨x₀, hx₀S⟩
  have h0 : (γ.map continuous_subtypeVal) (t01 0) = x₀ := by
    rw [ht0]; exact congrArg Subtype.val γ.source
  have h1 : (γ.map continuous_subtypeVal) (t01 1) = x₀ := by
    rw [ht1]; exact congrArg Subtype.val γ.target
  have hc0 : ca.Homotopic ((Path.refl s₀).cast rfl (Subtype.ext h0)) := by
    refine ⟨{
      toFun := fun x => ⟨conn x₀ (x.2), hconn_S hx₀S (x.2)⟩
      map_zero_left := fun u => by dsimp [ca, liftPath]; ext; dsimp only; rw [h0]
      map_one_left := fun u => by ext; simp [hconn_x₀, s₀]
      prop' := fun τ u hu => by
        rcases hu with rfl | rfl
        · ext; simp [hconn_x₀]
        · ext; change (conn x₀) 1 = ↑(ca 1); rw [Path.target, ca.target]; exact h0.symm
    }⟩
  have hc1 : cb.symm.Homotopic ((Path.refl s₀).cast (Subtype.ext h1) rfl) := by
    refine ⟨{
      toFun := fun x => ⟨conn x₀ (σ x.2), hconn_S hx₀S (σ x.2)⟩
      map_zero_left := fun u => by
        ext; change (conn x₀) (σ u) = ↑(cb (σ u))
        dsimp [cb, liftPath]; rw [h1]
      map_one_left := fun u => by ext; simp [hconn_x₀, s₀]
      prop' := fun τ u hu => by
        rcases hu with rfl | rfl
        · ext; change (conn x₀) (σ 0) = ↑(cb.symm 0)
          rw [unitInterval.symm_zero, Path.target, Path.source]; exact h1.symm
        · ext; simp [hconn_x₀]
    }⟩
  have hmid : (liftPath p hS01).Homotopic
      ((γ.cast (Subtype.ext rfl) (Subtype.ext rfl)).cast (Subtype.ext h0) (Subtype.ext h1)) := by
    refine ⟨{
      toFun := fun x => γ x.2
      map_zero_left := fun u => by ext; simp [liftPath, p, subpath, ht0, ht1]
      map_one_left := fun u => by ext; rfl
      prop' := fun τ u hu => by rcases hu with rfl | rfl <;> ext <;> simp [liftPath, p, subpath, ht0, ht1]
    }⟩
  exact ((hc0.hcomp hmid).hcomp hc1).trans
    (path_refl_trans_cast γ (Subtype.ext h0) (Subtype.ext h1))

private lemma monoidProd_op_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    (g : ℕ → A) (k : ℕ) :
    MulOpposite.op (f (MulOpposite.unop (monoidProd (fun m => MulOpposite.op (g m)) k))) =
      monoidProd (fun m => MulOpposite.op (f (g m))) k := by
  induction k with
  | zero => rw [monoidProd_zero, MulOpposite.unop_one, map_one, MulOpposite.op_one, monoidProd_zero]
  | succ k ih =>
    rw [monoidProd_succ, MulOpposite.unop_mul, MulOpposite.unop_op, map_mul, MulOpposite.op_mul, ih, monoidProd_succ]

/-- **Seifert-van Kampen Theorem**:
Let `X` be a topological space covered by two open sets `U` and `V` (`U ∪ V = Set.univ`) such
that `U`, `V`, and `U ∩ V` are path-connected, and let `x₀ ∈ U ∩ V`.
For any group `G` and any pair of group homomorphisms
`φU : FundamentalGroup U ⟨x₀, hx₀U⟩ →* G` and `φV : FundamentalGroup V ⟨x₀, hx₀V⟩ →* G`
that agree on `FundamentalGroup (U ∩ V : Set X) ⟨x₀, hx₀U, hx₀V⟩`, there exists a unique
group homomorphism `Φ : FundamentalGroup X x₀ →* G` extending `φU` and `φV`. -/
theorem seifert_van_kampen {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV_cover : U ∪ V = Set.univ)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V) (hUVc : IsPathConnected (U ∩ V))
    {x₀ : X} (hx₀U : x₀ ∈ U) (hx₀V : x₀ ∈ V)
    {G : Type*} [Group G]
    (φU : FundamentalGroup U ⟨x₀, hx₀U⟩ →* G)
    (φV : FundamentalGroup V ⟨x₀, hx₀V⟩ →* G)
    (hagree :
      φU.comp (FundamentalGroup.map
        (⟨fun (x : (U ∩ V : Set X)) => ⟨x.1, x.2.1⟩, continuous_subtypeVal.subtype_mk _⟩ :
          C((U ∩ V : Set X), U))
        (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X))) =
      φV.comp (FundamentalGroup.map
        (⟨fun (x : (U ∩ V : Set X)) => ⟨x.1, x.2.2⟩, continuous_subtypeVal.subtype_mk _⟩ :
          C((U ∩ V : Set X), V))
        (⟨x₀, hx₀U, hx₀V⟩ : (U ∩ V : Set X)))) :
    ∃! Φ : FundamentalGroup X x₀ →* G,
      Φ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ ⟨x₀, hx₀U⟩) = φU ∧
      Φ.comp (FundamentalGroup.map ⟨Subtype.val, continuous_subtypeVal⟩ ⟨x₀, hx₀V⟩) = φV := by
  classical
  let u₀ : U := ⟨x₀, hx₀U⟩
  let v₀ : V := ⟨x₀, hx₀V⟩
  let w₀ : (U ∩ V : Set X) := ⟨x₀, hx₀U, hx₀V⟩
  let iU : C(U, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let iV : C(V, X) := ⟨Subtype.val, continuous_subtypeVal⟩
  let jU : C((U ∩ V : Set X), U) := ⟨fun x => ⟨x.1, x.2.1⟩, continuous_subtypeVal.subtype_mk _⟩
  let jV : C((U ∩ V : Set X), V) := ⟨fun x => ⟨x.1, x.2.2⟩, continuous_subtypeVal.subtype_mk _⟩
  -- Connecting paths from x₀ to every x ∈ X
  let conn : (x : X) → Path x₀ x :=
    fun x => Classical.choose (exists_conn_path hUV_cover hUc hVc hUVc hx₀U hx₀V x)
  have hconn_x₀ : conn x₀ = Path.refl x₀ :=
    (Classical.choose_spec (exists_conn_path hUV_cover hUc hVc hUVc hx₀U hx₀V x₀)).1 rfl
  have hconn_UV : ∀ {x : X}, x ∈ U ∩ V → ∀ t, conn x t ∈ U ∩ V :=
    fun hx => (Classical.choose_spec (exists_conn_path hUV_cover hUc hVc hUVc hx₀U hx₀V _)).2.1 hx
  have hconn_U : ∀ {x : X}, x ∈ U → ∀ t, conn x t ∈ U :=
    fun hx => (Classical.choose_spec (exists_conn_path hUV_cover hUc hVc hUVc hx₀U hx₀V _)).2.2.1 hx
  have hconn_V : ∀ {x : X}, x ∈ V → ∀ t, conn x t ∈ V :=
    fun hx => (Classical.choose_spec (exists_conn_path hUV_cover hUc hVc hUVc hx₀U hx₀V _)).2.2.2 hx
  -- Closing a path in U or V to a loop at x₀, evaluated in Gᵐᵒᵖ
  let loopU : {a b : X} → (p : Path a b) → (∀ t, p t ∈ U) → FundamentalGroup U u₀ :=
    fun {a b} p hp =>
      let ha : a ∈ U := p.source ▸ hp 0
      let hb : b ∈ U := p.target ▸ hp 1
      let ca := (liftPath (conn a) (hconn_U ha)).cast (Subtype.ext rfl) rfl
      let cb := (liftPath (conn b) (hconn_U hb)).cast (Subtype.ext rfl) rfl
      FundamentalGroup.fromPath ⟦(ca.trans (liftPath p hp)).trans cb.symm⟧
  let loopV : {a b : X} → (p : Path a b) → (∀ t, p t ∈ V) → FundamentalGroup V v₀ :=
    fun {a b} p hp =>
      let ha : a ∈ V := p.source ▸ hp 0
      let hb : b ∈ V := p.target ▸ hp 1
      let ca := (liftPath (conn a) (hconn_V ha)).cast (Subtype.ext rfl) rfl
      let cb := (liftPath (conn b) (hconn_V hb)).cast (Subtype.ext rfl) rfl
      FundamentalGroup.fromPath ⟦(ca.trans (liftPath p hp)).trans cb.symm⟧
  let evalU : {a b : X} → (p : Path a b) → (∀ t, p t ∈ U) → Gᵐᵒᵖ :=
    fun p hp => MulOpposite.op (φU (loopU p hp))
  let evalV : {a b : X} → (p : Path a b) → (∀ t, p t ∈ V) → Gᵐᵒᵖ :=
    fun p hp => MulOpposite.op (φV (loopV p hp))
  -- Properties of evalU and evalV
  have fromPathU_trans : ∀ x y : Path.Homotopic.Quotient u₀ u₀,
      FundamentalGroup.fromPath (x.trans y) =
        FundamentalGroup.fromPath y * FundamentalGroup.fromPath x := by
    intro x y; rw [FundamentalGroup.mul_def]
  have fromPathV_trans : ∀ x y : Path.Homotopic.Quotient v₀ v₀,
      FundamentalGroup.fromPath (x.trans y) =
        FundamentalGroup.fromPath y * FundamentalGroup.fromPath x := by
    intro x y; rw [FundamentalGroup.mul_def]
  have evalU_congr : ∀ {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U),
      (liftPath p hp).Homotopic (liftPath q hq) → evalU p hp = evalU q hq := by
    intro a b p q hp hq h
    dsimp [evalU, loopU]
    refine congrArg (fun x => MulOpposite.op (φU (FundamentalGroup.fromPath x))) ?_
    apply Quotient.sound
    exact ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)
  have evalV_congr : ∀ {a b : X} {p q : Path a b} (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V),
      (liftPath p hp).Homotopic (liftPath q hq) → evalV p hp = evalV q hq := by
    intro a b p q hp hq h
    dsimp [evalV, loopV]
    refine congrArg (fun x => MulOpposite.op (φV (FundamentalGroup.fromPath x))) ?_
    apply Quotient.sound
    exact ((Path.Homotopic.refl _).hcomp h).hcomp (Path.Homotopic.refl _)
  have evalU_refl : ∀ (a : X) (ha : a ∈ U), evalU (Path.refl a) (fun _ => ha) = 1 := by
    intro a ha
    have hloop : loopU (Path.refl a) (fun _ => ha) = 1 := by
      dsimp [loopU]
      change FundamentalGroup.fromPath ⟦_⟧ = FundamentalGroup.fromPath ⟦Path.refl u₀⟧
      refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
      have hrefl : liftPath (Path.refl a) (fun _ => ha) = Path.refl (⟨a, ha⟩ : ↑U) := rfl
      rw [hrefl]
      exact ((Path.Homotopic.trans_refl _).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.trans_symm _)
    change MulOpposite.op (φU (loopU (Path.refl a) (fun _ => ha))) = 1
    rw [hloop, map_one, MulOpposite.op_one]
  have evalV_refl : ∀ (a : X) (ha : a ∈ V), evalV (Path.refl a) (fun _ => ha) = 1 := by
    intro a ha
    have hloop : loopV (Path.refl a) (fun _ => ha) = 1 := by
      dsimp [loopV]
      change FundamentalGroup.fromPath ⟦_⟧ = FundamentalGroup.fromPath ⟦Path.refl v₀⟧
      refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
      have hrefl : liftPath (Path.refl a) (fun _ => ha) = Path.refl (⟨a, ha⟩ : ↑V) := rfl
      rw [hrefl]
      exact ((Path.Homotopic.trans_refl _).hcomp (Path.Homotopic.refl _)).trans
        (Path.Homotopic.trans_symm _)
    change MulOpposite.op (φV (loopV (Path.refl a) (fun _ => ha))) = 1
    rw [hloop, map_one, MulOpposite.op_one]
  have evalU_cast : ∀ {a₁ a₂ b₁ b₂ : X} (r : Path a₁ b₁) (ha : a₂ = a₁) (hb : b₂ = b₁)
      (hr : ∀ u, r u ∈ U), evalU (r.cast ha hb) hr = evalU r hr := by
    intro a₁ a₂ b₁ b₂ r ha hb hr; subst ha; subst hb; rfl
  have evalV_cast : ∀ {a₁ a₂ b₁ b₂ : X} (r : Path a₁ b₁) (ha : a₂ = a₁) (hb : b₂ = b₁)
      (hr : ∀ u, r u ∈ V), evalV (r.cast ha hb) hr = evalV r hr := by
    intro a₁ a₂ b₁ b₂ r ha hb hr; subst ha; subst hb; rfl
  have evalU_subpath_zero_one : ∀ {a b : X} (r : Path a b) (hr : ∀ u, r u ∈ U)
      (hsub : ∀ u, subpath r 0 1 zero_le_one u ∈ U),
      evalU (subpath r 0 1 zero_le_one) hsub = evalU r hr := by
    intro a b r hr hsub
    have h_eq : subpath r 0 1 zero_le_one = r.cast r.source r.target := by
      ext u; dsimp [subpath]; congr 1; ext; simp
    have hl : liftPath (subpath r 0 1 zero_le_one) hsub =
        liftPath (r.cast r.source r.target) hr := by
      ext u; simp [liftPath, h_eq]
    exact (evalU_congr _ _ (by rw [hl])).trans (evalU_cast r r.source r.target hr)
  have evalV_subpath_zero_one : ∀ {a b : X} (r : Path a b) (hr : ∀ u, r u ∈ V)
      (hsub : ∀ u, subpath r 0 1 zero_le_one u ∈ V),
      evalV (subpath r 0 1 zero_le_one) hsub = evalV r hr := by
    intro a b r hr hsub
    have h_eq : subpath r 0 1 zero_le_one = r.cast r.source r.target := by
      ext u; dsimp [subpath]; congr 1; ext; simp
    have hl : liftPath (subpath r 0 1 zero_le_one) hsub =
        liftPath (r.cast r.source r.target) hr := by
      ext u; simp [liftPath, h_eq]
    exact (evalV_congr _ _ (by rw [hl])).trans (evalV_cast r r.source r.target hr)
  have evalU_trans : ∀ {a b c : X} {p : Path a b} {q : Path b c}
      (hp : ∀ t, p t ∈ U) (hq : ∀ t, q t ∈ U) (hpq : ∀ t, (p.trans q) t ∈ U),
      evalU (p.trans q) hpq = evalU p hp * evalU q hq := by
    intro a b c p q hp hq hpq
    have ha : a ∈ U := p.source ▸ hp 0
    have hb : b ∈ U := p.target ▸ hp 1
    have hc : c ∈ U := q.target ▸ hq 1
    let ca := (liftPath (conn a) (hconn_U ha)).cast (Subtype.ext rfl) rfl
    let cb := (liftPath (conn b) (hconn_U hb)).cast (Subtype.ext rfl) rfl
    let cc := (liftPath (conn c) (hconn_U hc)).cast (Subtype.ext rfl) rfl
    have hloop : loopU (p.trans q) hpq = loopU q hq * loopU p hp := by
      dsimp [loopU]
      rw [← fromPathU_trans]
      refine congrArg FundamentalGroup.fromPath ?_
      have hl : liftPath (p.trans q) hpq = (liftPath p hp).trans (liftPath q hq) := by
        ext t; simp [liftPath, Path.trans_apply]; split_ifs <;> rfl
      rw [hl]
      apply Quotient.sound
      -- (ca.trans (lp.trans lq)).trans cc.symm ~ ((ca.trans lp).trans cb.symm).trans ((cb.trans lq).trans cc.symm)
      have h_assoc1 : (ca.trans ((liftPath p hp).trans (liftPath q hq))).Homotopic
          ((ca.trans (liftPath p hp)).trans (liftPath q hq)) :=
        (Path.Homotopic.trans_assoc _ _ _).symm
      have h_mid : ((ca.trans (liftPath p hp)).trans (liftPath q hq)).Homotopic
          (((ca.trans (liftPath p hp)).trans (cb.symm.trans cb)).trans (liftPath q hq)) := by
        refine (Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _))
        exact ((Path.Homotopic.trans_refl _).symm).trans
          ((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _).symm)
      have h_reassoc : ((((ca.trans (liftPath p hp)).trans (cb.symm.trans cb)).trans
          (liftPath q hq)).trans cc.symm).Homotopic
          (((ca.trans (liftPath p hp)).trans cb.symm).trans
            ((cb.trans (liftPath q hq)).trans cc.symm)) := by
        have h1 : (((ca.trans (liftPath p hp)).trans (cb.symm.trans cb)).trans
            (liftPath q hq)).Homotopic
            (((ca.trans (liftPath p hp)).trans cb.symm).trans (cb.trans (liftPath q hq))) := by
          have ha1 := Path.Homotopic.trans_assoc (ca.trans (liftPath p hp)) cb.symm cb
          have ha2 := Path.Homotopic.trans_assoc ((ca.trans (liftPath p hp)).trans cb.symm) cb (liftPath q hq)
          exact (ha1.symm.hcomp (Path.Homotopic.refl _)).trans ha2
        exact (h1.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _)
      exact (h_assoc1.hcomp (Path.Homotopic.refl _)).trans ((h_mid.hcomp (Path.Homotopic.refl _)).trans h_reassoc)
    have h1 := congrArg (fun g => MulOpposite.op (φU g)) hloop
    simpa [evalU, map_mul, MulOpposite.op_mul] using h1
  have evalV_trans : ∀ {a b c : X} {p : Path a b} {q : Path b c}
      (hp : ∀ t, p t ∈ V) (hq : ∀ t, q t ∈ V) (hpq : ∀ t, (p.trans q) t ∈ V),
      evalV (p.trans q) hpq = evalV p hp * evalV q hq := by
    intro a b c p q hp hq hpq
    have ha : a ∈ V := p.source ▸ hp 0
    have hb : b ∈ V := p.target ▸ hp 1
    have hc : c ∈ V := q.target ▸ hq 1
    let ca := (liftPath (conn a) (hconn_V ha)).cast (Subtype.ext rfl) rfl
    let cb := (liftPath (conn b) (hconn_V hb)).cast (Subtype.ext rfl) rfl
    let cc := (liftPath (conn c) (hconn_V hc)).cast (Subtype.ext rfl) rfl
    have hloop : loopV (p.trans q) hpq = loopV q hq * loopV p hp := by
      dsimp [loopV]
      rw [← fromPathV_trans]
      refine congrArg FundamentalGroup.fromPath ?_
      have hl : liftPath (p.trans q) hpq = (liftPath p hp).trans (liftPath q hq) := by
        ext t; simp [liftPath, Path.trans_apply]; split_ifs <;> rfl
      rw [hl]
      apply Quotient.sound
      have h_assoc1 : (ca.trans ((liftPath p hp).trans (liftPath q hq))).Homotopic
          ((ca.trans (liftPath p hp)).trans (liftPath q hq)) :=
        (Path.Homotopic.trans_assoc _ _ _).symm
      have h_mid : ((ca.trans (liftPath p hp)).trans (liftPath q hq)).Homotopic
          (((ca.trans (liftPath p hp)).trans (cb.symm.trans cb)).trans (liftPath q hq)) := by
        refine (Path.Homotopic.hcomp ?_ (Path.Homotopic.refl _))
        exact ((Path.Homotopic.trans_refl _).symm).trans
          ((Path.Homotopic.refl _).hcomp (Path.Homotopic.symm_trans _).symm)
      have h_reassoc : ((((ca.trans (liftPath p hp)).trans (cb.symm.trans cb)).trans
          (liftPath q hq)).trans cc.symm).Homotopic
          (((ca.trans (liftPath p hp)).trans cb.symm).trans
            ((cb.trans (liftPath q hq)).trans cc.symm)) := by
        have h1 : (((ca.trans (liftPath p hp)).trans (cb.symm.trans cb)).trans
            (liftPath q hq)).Homotopic
            (((ca.trans (liftPath p hp)).trans cb.symm).trans (cb.trans (liftPath q hq))) := by
          have ha1 := Path.Homotopic.trans_assoc (ca.trans (liftPath p hp)) cb.symm cb
          have ha2 := Path.Homotopic.trans_assoc ((ca.trans (liftPath p hp)).trans cb.symm) cb (liftPath q hq)
          exact (ha1.symm.hcomp (Path.Homotopic.refl _)).trans ha2
        exact (h1.hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_assoc _ _ _)
      exact (h_assoc1.hcomp (Path.Homotopic.refl _)).trans ((h_mid.hcomp (Path.Homotopic.refl _)).trans h_reassoc)
    have h1 := congrArg (fun g => MulOpposite.op (φV g)) hloop
    simpa [evalV, map_mul, MulOpposite.op_mul] using h1
  have evalU_eq_evalV : ∀ {a b : X} (p : Path a b) (hp : ∀ t, p t ∈ U ∩ V),
      evalU p (fun t => (hp t).1) = evalV p (fun t => (hp t).2) := by
    intro a b p hp
    have ha : a ∈ U ∩ V := p.source ▸ hp 0
    have hb : b ∈ U ∩ V := p.target ▸ hp 1
    let ca := (liftPath (conn a) (hconn_UV ha)).cast (Subtype.ext rfl) rfl
    let cb := (liftPath (conn b) (hconn_UV hb)).cast (Subtype.ext rfl) rfl
    let w : FundamentalGroup (U ∩ V : Set X) w₀ :=
      FundamentalGroup.fromPath ⟦(ca.trans (liftPath p hp)).trans cb.symm⟧
    have hwU : FundamentalGroup.map jU w₀ w = loopU p (fun t => (hp t).1) := by
      refine congrArg FundamentalGroup.fromPath ?_
      change ⟦(((ca.trans (liftPath p hp)).trans cb.symm).map jU.continuous)⟧ = _
      refine congrArg (Quotient.mk _) ?_
      ext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply, jU,
        ContinuousMap.coe_mk, liftPath]
      split_ifs <;> rfl
    have hwV : FundamentalGroup.map jV w₀ w = loopV p (fun t => (hp t).2) := by
      refine congrArg FundamentalGroup.fromPath ?_
      change ⟦(((ca.trans (liftPath p hp)).trans cb.symm).map jV.continuous)⟧ = _
      refine congrArg (Quotient.mk _) ?_
      ext t
      simp only [Path.map_coe, Function.comp_apply, Path.trans_apply, Path.symm_apply, jV,
        ContinuousMap.coe_mk, liftPath]
      split_ifs <;> rfl
    have hag := congr_arg (fun f : FundamentalGroup (U ∩ V : Set X) w₀ →* G => f w) hagree
    simp only [MonoidHom.comp_apply] at hag
    rw [hwU, hwV] at hag
    dsimp [evalU, evalV]
    exact congrArg MulOpposite.op hag
  -- Segment evaluation
  let evalSeg : {a b : X} → (p : Path a b) → (s t : I) → (hst : s ≤ t) →
      (p '' Set.Icc s t ⊆ U ∨ p '' Set.Icc s t ⊆ V) → Gᵐᵒᵖ :=
    fun p s t hst hcov =>
      if hU_sub : p '' Set.Icc s t ⊆ U then
        evalU (subpath p s t hst) (fun u => hU_sub (subpath_mem_image p hst u))
      else
        evalV (subpath p s t hst) (fun u => hcov.resolve_left hU_sub (subpath_mem_image p hst u))
  have evalSeg_eq_U : ∀ {a b : X} (p : Path a b) (s t : I) (hst : s ≤ t)
      (hcov : p '' Set.Icc s t ⊆ U ∨ p '' Set.Icc s t ⊆ V)
      (hU_sub : p '' Set.Icc s t ⊆ U),
      evalSeg p s t hst hcov = evalU (subpath p s t hst) (fun u => hU_sub (subpath_mem_image p hst u)) := by
    intro a b p s t hst hcov hU_sub
    dsimp [evalSeg]
    rw [dite_eq_left hU_sub]
  have evalSeg_eq_V : ∀ {a b : X} (p : Path a b) (s t : I) (hst : s ≤ t)
      (hcov : p '' Set.Icc s t ⊆ U ∨ p '' Set.Icc s t ⊆ V)
      (hV_sub : p '' Set.Icc s t ⊆ V),
      evalSeg p s t hst hcov = evalV (subpath p s t hst) (fun u => hV_sub (subpath_mem_image p hst u)) := by
    intro a b p s t hst hcov hV_sub
    dsimp [evalSeg]
    split_ifs with hU_sub
    · exact evalU_eq_evalV (subpath p s t hst) fun u =>
        ⟨hU_sub (subpath_mem_image p hst u), hV_sub (subpath_mem_image p hst u)⟩
    · rfl
  have evalSeg_irrel : ∀ {a b : X} (p : Path a b) (s t : I) (hst : s ≤ t)
      (h₁ h₂ : p '' Set.Icc s t ⊆ U ∨ p '' Set.Icc s t ⊆ V),
      evalSeg p s t hst h₁ = evalSeg p s t hst h₂ := by
    intro a b p s t hst h₁ h₂
    rcases h₁ with hU1 | hV1
    · rw [evalSeg_eq_U p s t hst (Or.inl hU1) hU1]
    · rw [evalSeg_eq_V p s t hst (Or.inr hV1) hV1]
  have evalSeg_self : ∀ {a b : X} (p : Path a b) (s : I)
      (hcov : p '' Set.Icc s s ⊆ U ∨ p '' Set.Icc s s ⊆ V),
      evalSeg p s s le_rfl hcov = 1 := by
    intro a b p s hcov
    rcases hcov with hU_sub | hV_sub
    · rw [evalSeg_eq_U p s s le_rfl (Or.inl hU_sub) hU_sub]
      have hsU : p s ∈ U := hU_sub ⟨s, Set.left_mem_Icc.mpr le_rfl, rfl⟩
      have h_eq : subpath p s s le_rfl = Path.refl (p s) := subpath_self p s
      have hl : liftPath (subpath p s s le_rfl) (fun u => hU_sub (subpath_mem_image p le_rfl u)) =
          liftPath (Path.refl (p s)) (fun _ => hsU) := by
        ext t; simp [liftPath, h_eq]
      calc evalU (subpath p s s le_rfl) _
        _ = evalU (Path.refl (p s)) (fun _ => hsU) :=
          evalU_congr _ _ (by rw [hl])
        _ = 1 := evalU_refl (p s) hsU
    · rw [evalSeg_eq_V p s s le_rfl (Or.inr hV_sub) hV_sub]
      have hsV : p s ∈ V := hV_sub ⟨s, Set.left_mem_Icc.mpr le_rfl, rfl⟩
      have h_eq : subpath p s s le_rfl = Path.refl (p s) := subpath_self p s
      have hl : liftPath (subpath p s s le_rfl) (fun u => hV_sub (subpath_mem_image p le_rfl u)) =
          liftPath (Path.refl (p s)) (fun _ => hsV) := by
        ext t; simp [liftPath, h_eq]
      calc evalV (subpath p s s le_rfl) _
        _ = evalV (Path.refl (p s)) (fun _ => hsV) :=
          evalV_congr _ _ (by rw [hl])
        _ = 1 := evalV_refl (p s) hsV
  have evalSeg_split : ∀ {a b : X} (p : Path a b) {s₁ s₂ s₃ : I}
      (h12 : s₁ ≤ s₂) (h23 : s₂ ≤ s₃)
      (hcov : p '' Set.Icc s₁ s₃ ⊆ U ∨ p '' Set.Icc s₁ s₃ ⊆ V),
      evalSeg p s₁ s₃ (h12.trans h23) hcov =
        evalSeg p s₁ s₂ h12 (hcov.imp (fun h => Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_right h23)) h)
          (fun h => Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_right h23)) h)) *
        evalSeg p s₂ s₃ h23 (hcov.imp (fun h => Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_left h12)) h)
          (fun h => Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_left h12)) h)) := by
    intro a b p s₁ s₂ s₃ h12 h23 hcov
    rcases hcov with hU_sub | hV_sub
    · have h12U : p '' Set.Icc s₁ s₂ ⊆ U :=
        Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_right h23)) hU_sub
      have h23U : p '' Set.Icc s₂ s₃ ⊆ U :=
        Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_left h12)) hU_sub
      rw [evalSeg_eq_U _ _ _ _ (Or.inl hU_sub) hU_sub,
          evalSeg_eq_U _ _ _ _ (Or.inl h12U) h12U, evalSeg_eq_U _ _ _ _ (Or.inl h23U) h23U]
      have htrans_mem : ∀ u, ((subpath p s₁ s₂ h12).trans (subpath p s₂ s₃ h23)) u ∈ U := by
        intro u; simp only [Path.trans_apply]; split_ifs
        · exact h12U (subpath_mem_image p h12 _)
        · exact h23U (subpath_mem_image p h23 _)
      rw [← evalU_trans (fun u => h12U (subpath_mem_image p h12 u))
        (fun u => h23U (subpath_mem_image p h23 u)) htrans_mem]
      have hl : (liftSubpath p s₁ s₂ h12 h12U).trans (liftSubpath p s₂ s₃ h23 h23U) =
          liftPath ((subpath p s₁ s₂ h12).trans (subpath p s₂ s₃ h23)) htrans_mem := by
        ext u; simp [liftSubpath, liftPath, Path.trans_apply]; split_ifs <;> rfl
      refine evalU_congr _ _ ?_
      rw [← hl]
      exact (liftSubpath_trans_homotopic p h12 h23 hU_sub).symm
    · have h12V : p '' Set.Icc s₁ s₂ ⊆ V :=
        Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_right h23)) hV_sub
      have h23V : p '' Set.Icc s₂ s₃ ⊆ V :=
        Set.Subset.trans (Set.image_mono (Set.Icc_subset_Icc_left h12)) hV_sub
      rw [evalSeg_eq_V _ _ _ _ (Or.inr hV_sub) hV_sub,
          evalSeg_eq_V _ _ _ _ (Or.inr h12V) h12V, evalSeg_eq_V _ _ _ _ (Or.inr h23V) h23V]
      have htrans_mem : ∀ u, ((subpath p s₁ s₂ h12).trans (subpath p s₂ s₃ h23)) u ∈ V := by
        intro u; simp only [Path.trans_apply]; split_ifs
        · exact h12V (subpath_mem_image p h12 _)
        · exact h23V (subpath_mem_image p h23 _)
      rw [← evalV_trans (fun u => h12V (subpath_mem_image p h12 u))
        (fun u => h23V (subpath_mem_image p h23 u)) htrans_mem]
      have hl : (liftSubpath p s₁ s₂ h12 h12V).trans (liftSubpath p s₂ s₃ h23 h23V) =
          liftPath ((subpath p s₁ s₂ h12).trans (subpath p s₂ s₃ h23)) htrans_mem := by
        ext u; simp [liftSubpath, liftPath, Path.trans_apply]; split_ifs <;> rfl
      refine evalV_congr _ _ ?_
      rw [← hl]
      exact (liftSubpath_trans_homotopic p h12 h23 hV_sub).symm
  -- Valid partitions of [a₀, 1] for a path p
  let ValidPart : {a b : X} → Path a b → I → (ℕ → I) → ℕ → Prop :=
    fun p a₀ t N => t 0 = a₀ ∧ Monotone t ∧ t N = 1 ∧
      ∀ k < N, p '' Set.Icc (t k) (t (k + 1)) ⊆ U ∨ p '' Set.Icc (t k) (t (k + 1)) ⊆ V
  let evalPart : {a b : X} → (p : Path a b) → {a₀ : I} → (t : ℕ → I) → (N : ℕ) →
      ValidPart p a₀ t N → Gᵐᵒᵖ :=
    fun {a b} p {a₀} t N hN => monoidProd (fun k =>
      if hk : k < N then evalSeg p (t k) (t (k + 1)) (hN.2.1 (Nat.le_succ k)) (hN.2.2.2 k hk)
      else 1) N
  have evalSeg_eq_one_of_eq : ∀ {a b : X} (p : Path a b) {s t : I} (hst : s ≤ t) (heq : s = t)
      (hcov : p '' Set.Icc s t ⊆ U ∨ p '' Set.Icc s t ⊆ V), evalSeg p s t hst hcov = 1 := by
    intro a b p s t hst heq hcov; subst heq; exact evalSeg_self p s hcov
  have evalSeg_congr_left : ∀ {a b : X} (p : Path a b) {s₁ s₂ t : I} (heq : s₁ = s₂)
      (h1 : s₁ ≤ t) (h2 : s₂ ≤ t)
      (hcov1 : p '' Set.Icc s₁ t ⊆ U ∨ p '' Set.Icc s₁ t ⊆ V)
      (hcov2 : p '' Set.Icc s₂ t ⊆ U ∨ p '' Set.Icc s₂ t ⊆ V),
      evalSeg p s₁ t h1 hcov1 = evalSeg p s₂ t h2 hcov2 := by
    intro a b p s₁ s₂ t heq h1 h2 hcov1 hcov2; subst heq; exact evalSeg_irrel p s₁ t h1 hcov1 hcov2
  -- Refinement invariance by strong induction on N + M
  have evalPart_eq : ∀ (K : ℕ) (N M : ℕ), N + M = K →
      ∀ {a b : X} (p : Path a b) (a₀ : I) (t s : ℕ → I)
      (ht : ValidPart p a₀ t N) (hs : ValidPart p a₀ s M),
      evalPart p t N ht = evalPart p s M hs := by
    intro K
    induction K using Nat.strongRecOn with
    | ind K ih =>
      intro N M hNM a b p a₀ t s ht hs
      cases N with
      | zero =>
        have ha1 : a₀ = 1 := ht.1.symm.trans ht.2.2.1
        dsimp only [evalPart]
        rw [monoidProd_zero]
        symm
        refine monoidProd_eq_one_of_forall _ M fun k hk => ?_
        rw [dite_eq_left hk]
        have hsk : s k = 1 := le_antisymm (s k).2.2 (ha1 ▸ hs.1 ▸ hs.2.1 (Nat.zero_le k))
        have hsk1 : s (k + 1) = 1 := le_antisymm (s (k + 1)).2.2 (ha1 ▸ hs.1 ▸ hs.2.1 (Nat.zero_le _))
        exact evalSeg_eq_one_of_eq p _ (hsk.trans hsk1.symm) (hs.2.2.2 k hk)
      | succ n =>
        cases M with
        | zero =>
          have ha1 : a₀ = 1 := hs.1.symm.trans hs.2.2.1
          dsimp only [evalPart]
          rw [monoidProd_zero]
          refine monoidProd_eq_one_of_forall _ (n + 1) fun k hk => ?_
          rw [dite_eq_left hk]
          have htk : t k = 1 := le_antisymm (t k).2.2 (ha1 ▸ ht.1 ▸ ht.2.1 (Nat.zero_le k))
          have htk1 : t (k + 1) = 1 := le_antisymm (t (k + 1)).2.2 (ha1 ▸ ht.1 ▸ ht.2.1 (Nat.zero_le _))
          exact evalSeg_eq_one_of_eq p _ (htk.trans htk1.symm) (ht.2.2.2 k hk)
        | succ m =>
          rcases le_total (t 1) (s 1) with hts | hst
          · -- t 1 ≤ s 1: split s at [s 0, t 1, s 1]
            let t' : ℕ → I := fun k => t (k + 1)
            have ht' : ValidPart p (t 1) t' n :=
              ⟨rfl, fun _ _ h => ht.2.1 (Nat.add_le_add_right h 1), ht.2.2.1,
                fun k hk => ht.2.2.2 (k + 1) (Nat.add_lt_add_right hk 1)⟩
            let s' : ℕ → I := fun k => if k = 0 then t 1 else s k
            have hs' : ValidPart p (t 1) s' (m + 1) := by
              refine ⟨rfl, ?_, by simp [s', hs.2.2.1], ?_⟩
              · intro i j hij
                by_cases hi : i = 0
                · subst hi
                  by_cases hj : j = 0
                  · subst hj; exact le_rfl
                  · simp only [s', ↓reduceIte, hj]
                    exact hts.trans (hs.2.1 (Nat.pos_of_ne_zero hj))
                · have hj : j ≠ 0 := by omega
                  simp only [s', hi, hj, ↓reduceIte]
                  exact hs.2.1 hij
              · intro k hk
                by_cases hk0 : k = 0
                · subst hk0
                  simp only [s', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                  have hsub : Set.Icc (t 1) (s 1) ⊆ Set.Icc (s 0) (s 1) :=
                    Set.Icc_subset_Icc_left (hs.1 ▸ ht.1 ▸ ht.2.1 (Nat.zero_le 1))
                  exact (hs.2.2.2 0 (Nat.succ_pos m)).imp
                    (fun h => Set.Subset.trans (Set.image_mono hsub) h)
                    (fun h => Set.Subset.trans (Set.image_mono hsub) h)
                · simp only [s', hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                  exact hs.2.2.2 k hk
            have h_ih := ih (n + (m + 1)) (by omega) n (m + 1) rfl p (t 1) t' s' ht' hs'
            dsimp only [evalPart] at h_ih ⊢
            rw [monoidProd_shift _ n, monoidProd_shift _ m]
            have h0_t : (if h : 0 < n + 1 then
                evalSeg p (t 0) (t 1) (ht.2.1 (Nat.le_succ 0)) (ht.2.2.2 0 h) else 1) =
                evalSeg p (t 0) (t 1) (ht.2.1 (Nat.le_succ 0)) (ht.2.2.2 0 (Nat.succ_pos n)) :=
              dite_eq_left (Nat.succ_pos n)
            have h0_s : (if h : 0 < m + 1 then
                evalSeg p (s 0) (s 1) (hs.2.1 (Nat.le_succ 0)) (hs.2.2.2 0 h) else 1) =
                evalSeg p (s 0) (s 1) (hs.2.1 (Nat.le_succ 0)) (hs.2.2.2 0 (Nat.succ_pos m)) :=
              dite_eq_left (Nat.succ_pos m)
            rw [h0_t, h0_s]
            have hsplit_s : evalSeg p (s 0) (s 1) (hs.2.1 (Nat.le_succ 0)) (hs.2.2.2 0 (Nat.succ_pos m)) =
                evalSeg p (t 0) (t 1) (ht.2.1 (Nat.le_succ 0)) (ht.2.2.2 0 (Nat.succ_pos n)) *
                evalSeg p (t 1) (s 1) hts (hs'.2.2.2 0 (Nat.succ_pos m)) := by
              have hs0t0 : s 0 = t 0 := hs.1.trans ht.1.symm
              have hs01 := hs.2.2.2 0 (Nat.succ_pos m)
              have ht01_le : t 0 ≤ t 1 := ht.2.1 (Nat.le_succ 0)
              have h_eq := evalSeg_congr_left p hs0t0 (hs.2.1 (Nat.le_succ 0)) (ht01_le.trans hts)
                hs01 (by rw [← hs0t0]; exact hs01)
              rw [h_eq, evalSeg_split p ht01_le hts (by rw [← hs0t0]; exact hs01)]
            rw [hsplit_s, mul_assoc]
            congr 1
            have htail_t : monoidProd (fun k => if hk : k + 1 < n + 1 then
                evalSeg p (t (k + 1)) (t (k + 1 + 1)) (ht.2.1 (Nat.le_succ (k + 1))) (ht.2.2.2 (k + 1) hk)
                else 1) n =
                monoidProd (fun k => if hk : k < n then
                evalSeg p (t' k) (t' (k + 1)) (ht'.2.1 (Nat.le_succ k)) (ht'.2.2.2 k hk) else 1) n := by
              congr 1; ext k
              split_ifs with h1 h2
              · rfl
              · omega
              · omega
              · rfl
            have htail_s : monoidProd (fun k => if hk : k + 1 < m + 1 then
                evalSeg p (s (k + 1)) (s (k + 1 + 1)) (hs.2.1 (Nat.le_succ (k + 1))) (hs.2.2.2 (k + 1) hk)
                else 1) m =
                monoidProd (fun k => if hk : k < m then
                evalSeg p (s' (k + 1)) (s' (k + 1 + 1)) (hs'.2.1 (Nat.le_succ (k + 1)))
                  (hs'.2.2.2 (k + 1) (Nat.add_lt_add_right hk 1))
                else 1) m := by
              congr 1; ext k
              split_ifs with h1 h2
              · simp only [s', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              · omega
              · omega
              · rfl
            rw [htail_t, h_ih, monoidProd_shift _ m, htail_s]
            congr 1
          · -- s 1 ≤ t 1: symmetric
            let s' : ℕ → I := fun k => s (k + 1)
            have hs' : ValidPart p (s 1) s' m :=
              ⟨rfl, fun _ _ h => hs.2.1 (Nat.add_le_add_right h 1), hs.2.2.1,
                fun k hk => hs.2.2.2 (k + 1) (Nat.add_lt_add_right hk 1)⟩
            let t' : ℕ → I := fun k => if k = 0 then s 1 else t k
            have ht' : ValidPart p (s 1) t' (n + 1) := by
              refine ⟨rfl, ?_, by simp [t', ht.2.2.1], ?_⟩
              · intro i j hij
                by_cases hi : i = 0
                · subst hi
                  by_cases hj : j = 0
                  · subst hj; exact le_rfl
                  · simp only [t', ↓reduceIte, hj]
                    exact hst.trans (ht.2.1 (Nat.pos_of_ne_zero hj))
                · have hj : j ≠ 0 := by omega
                  simp only [t', hi, hj, ↓reduceIte]
                  exact ht.2.1 hij
              · intro k hk
                by_cases hk0 : k = 0
                · subst hk0
                  simp only [t', ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                  have hsub : Set.Icc (s 1) (t 1) ⊆ Set.Icc (t 0) (t 1) :=
                    Set.Icc_subset_Icc_left (ht.1 ▸ hs.1 ▸ hs.2.1 (Nat.zero_le 1))
                  exact (ht.2.2.2 0 (Nat.succ_pos n)).imp
                    (fun h => Set.Subset.trans (Set.image_mono hsub) h)
                    (fun h => Set.Subset.trans (Set.image_mono hsub) h)
                · simp only [t', hk0, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
                  exact ht.2.2.2 k hk
            have h_ih := ih ((n + 1) + m) (by omega) (n + 1) m rfl p (s 1) t' s' ht' hs'
            dsimp only [evalPart] at h_ih ⊢
            rw [monoidProd_shift _ n, monoidProd_shift _ m]
            have h0_t : (if h : 0 < n + 1 then
                evalSeg p (t 0) (t 1) (ht.2.1 (Nat.le_succ 0)) (ht.2.2.2 0 h) else 1) =
                evalSeg p (t 0) (t 1) (ht.2.1 (Nat.le_succ 0)) (ht.2.2.2 0 (Nat.succ_pos n)) :=
              dite_eq_left (Nat.succ_pos n)
            have h0_s : (if h : 0 < m + 1 then
                evalSeg p (s 0) (s 1) (hs.2.1 (Nat.le_succ 0)) (hs.2.2.2 0 h) else 1) =
                evalSeg p (s 0) (s 1) (hs.2.1 (Nat.le_succ 0)) (hs.2.2.2 0 (Nat.succ_pos m)) :=
              dite_eq_left (Nat.succ_pos m)
            rw [h0_t, h0_s]
            have hsplit_t : evalSeg p (t 0) (t 1) (ht.2.1 (Nat.le_succ 0)) (ht.2.2.2 0 (Nat.succ_pos n)) =
                evalSeg p (s 0) (s 1) (hs.2.1 (Nat.le_succ 0)) (hs.2.2.2 0 (Nat.succ_pos m)) *
                evalSeg p (s 1) (t 1) hst (ht'.2.2.2 0 (Nat.succ_pos n)) := by
              have ht0s0 : t 0 = s 0 := ht.1.trans hs.1.symm
              have ht01 := ht.2.2.2 0 (Nat.succ_pos n)
              have hs01_le : s 0 ≤ s 1 := hs.2.1 (Nat.le_succ 0)
              have h_eq := evalSeg_congr_left p ht0s0 (ht.2.1 (Nat.le_succ 0)) (hs01_le.trans hst)
                ht01 (by rw [← ht0s0]; exact ht01)
              rw [h_eq, evalSeg_split p hs01_le hst (by rw [← ht0s0]; exact ht01)]
            rw [hsplit_t, mul_assoc]
            congr 1
            have htail_s : monoidProd (fun k => if hk : k + 1 < m + 1 then
                evalSeg p (s (k + 1)) (s (k + 1 + 1)) (hs.2.1 (Nat.le_succ (k + 1))) (hs.2.2.2 (k + 1) hk)
                else 1) m =
                monoidProd (fun k => if hk : k < m then
                evalSeg p (s' k) (s' (k + 1)) (hs'.2.1 (Nat.le_succ k)) (hs'.2.2.2 k hk) else 1) m := by
              congr 1; ext k
              split_ifs with h1 h2
              · rfl
              · omega
              · omega
              · rfl
            have htail_t : monoidProd (fun k => if hk : k + 1 < n + 1 then
                evalSeg p (t (k + 1)) (t (k + 1 + 1)) (ht.2.1 (Nat.le_succ (k + 1))) (ht.2.2.2 (k + 1) hk)
                else 1) n =
                monoidProd (fun k => if hk : k < n then
                evalSeg p (t' (k + 1)) (t' (k + 1 + 1)) (ht'.2.1 (Nat.le_succ (k + 1)))
                  (ht'.2.2.2 (k + 1) (Nat.add_lt_add_right hk 1))
                else 1) n := by
              congr 1; ext k
              split_ifs with h1 h2
              · simp only [t', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
              · omega
              · omega
              · rfl
            rw [htail_s, ← h_ih, monoidProd_shift _ n, htail_t]
            congr 1
            refine monoidProd_congr _ _ n fun k hk => ?_
            rw [dite_eq_left hk, dite_eq_left (Nat.add_lt_add_right hk 1)]
  -- Existence of a valid partition for any path p
  have exists_validPart : ∀ {a b : X} (p : Path a b), ∃ t N, ValidPart p 0 t N := by
    intro a b p
    let c : Bool → Set I := fun b => if b then p ⁻¹' U else p ⁻¹' V
    have hc1 : ∀ b, IsOpen (c b) := fun b => by
      cases b
      · exact hV.preimage p.continuous
      · exact hU.preimage p.continuous
    have hc2 : Set.univ ⊆ ⋃ b, c b := by
      intro t _
      have ht : p t ∈ U ∪ V := hUV_cover ▸ Set.mem_univ (p t)
      rcases ht with htU | htV
      · exact Set.mem_iUnion.mpr ⟨true, htU⟩
      · exact Set.mem_iUnion.mpr ⟨false, htV⟩
    obtain ⟨t, ht0, ht_mono, ⟨N, hN⟩, hcov⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval hc1 hc2
    refine ⟨t, N, ht0, ht_mono, hN N le_rfl, fun k _ => ?_⟩
    obtain ⟨b, hb⟩ := hcov k
    cases b
    · right; exact Set.image_subset_iff.mpr fun s hs => hb hs
    · left; exact Set.image_subset_iff.mpr fun s hs => hb hs
  -- Define evalPath on any path p : Path a b
  let evalPath : {a b : X} → Path a b → Gᵐᵒᵖ :=
    fun p =>
      let h := exists_validPart p
      evalPart p (Classical.choose h) (Classical.choose (Classical.choose_spec h))
        (Classical.choose_spec (Classical.choose_spec h))
  have evalPath_eq_evalPart : ∀ {a b : X} (p : Path a b) (t : ℕ → I) (N : ℕ)
      (ht : ValidPart p 0 t N), evalPath p = evalPart p t N ht := by
    intro a b p t N ht
    dsimp [evalPath]
    exact evalPart_eq _ _ N rfl p 0 _ t (Classical.choose_spec (Classical.choose_spec (exists_validPart p))) ht
  -- Homotopy invariance of evalPath on loops at x₀
  have evalPath_homotopic : ∀ {p q : Path x₀ x₀}, p.Homotopic q → evalPath p = evalPath q := by
    intro p q ⟨H⟩
    let c : Bool → Set (I × I) := fun b => if b then H.toContinuousMap ⁻¹' U else H.toContinuousMap ⁻¹' V
    have hc1 : ∀ b, IsOpen (c b) := fun b => by
      cases b
      · exact hV.preimage H.continuous
      · exact hU.preimage H.continuous
    have hc2 : Set.univ ⊆ ⋃ b, c b := by
      intro x _
      have hx : H x ∈ U ∪ V := hUV_cover ▸ Set.mem_univ (H x)
      rcases hx with hxU | hxV
      · exact Set.mem_iUnion.mpr ⟨true, hxU⟩
      · exact Set.mem_iUnion.mpr ⟨false, hxV⟩
    obtain ⟨t, ht0, ht_mono, ⟨M, hM⟩, hcov⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc1 hc2
    have hcov_sq : ∀ i j,
        H.toContinuousMap '' (Set.Icc (t i) (t (i + 1)) ×ˢ Set.Icc (t j) (t (j + 1))) ⊆ U ∨
        H.toContinuousMap '' (Set.Icc (t i) (t (i + 1)) ×ˢ Set.Icc (t j) (t (j + 1))) ⊆ V := by
      intro i j
      obtain ⟨b, hb⟩ := hcov i j
      cases b
      · right; exact Set.image_subset_iff.mpr fun x hx => hb hx
      · left; exact Set.image_subset_iff.mpr fun x hx => hb hx
    -- Horizontal path at row s : I, i.e., t ↦ H (s, t)
    let rowPath : I → Path x₀ x₀ := fun τ =>
      { toFun := fun s => H (τ, s)
        continuous_toFun := H.continuous.comp (continuous_const.prodMk continuous_id)
        source' := (H.prop' τ 0 (Or.inl rfl)).trans p.source
        target' := (H.prop' τ 1 (Or.inr rfl)).trans p.target }
    have hrow0 : rowPath 0 = p := by ext s; exact H.map_zero_left s
    have hrow1 : rowPath 1 = q := by ext s; exact H.map_one_left s
    have hrow_valid : ∀ j ≤ M, ValidPart (rowPath (t j)) 0 t M := by
      intro j _
      refine ⟨ht0, ht_mono, hM M le_rfl, fun i _ => ?_⟩
      -- Note H(t j, s) is transposed from horizPath: use H_swap(s, τ) = H(τ, s)
      rcases hcov_sq j i with hU_sq | hV_sq
      · left
        rintro _ ⟨s, hs, rfl⟩
        exact hU_sq ⟨(t j, s), ⟨Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j)), hs⟩, rfl⟩
      · right
        rintro _ ⟨s, hs, rfl⟩
        exact hV_sq ⟨(t j, s), ⟨Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j)), hs⟩, rfl⟩
    have hrow_step : ∀ (j : ℕ) (hj : j < M),
        evalPart (rowPath (t j)) t M (hrow_valid j (Nat.le_of_lt hj)) =
        evalPart (rowPath (t (j + 1))) t M (hrow_valid (j + 1) (Nat.succ_le_of_lt hj)) := by
      intro j hj
      let Hswap : C(I × I, X) :=
        { toFun := fun x => H (x.2, x.1)
          continuous_toFun := H.continuous.comp (continuous_snd.prodMk continuous_fst) }
      let a : ℕ → Gᵐᵒᵖ := fun i =>
        if hi : i < M then
          evalSeg (rowPath (t j)) (t i) (t (i + 1)) (ht_mono (Nat.le_succ i))
            ((hrow_valid j (Nat.le_of_lt hj)).2.2.2 i hi)
        else 1
      let a' : ℕ → Gᵐᵒᵖ := fun i =>
        if hi : i < M then
          evalSeg (rowPath (t (j + 1))) (t i) (t (i + 1)) (ht_mono (Nat.le_succ i))
            ((hrow_valid (j + 1) hj).2.2.2 i hi)
        else 1
      let b : ℕ → Gᵐᵒᵖ := fun i =>
        evalSeg (vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one
          (by
            rcases hcov_sq j i with hU_sq | hV_sq
            · left
              rintro _ ⟨u, _, rfl⟩
              have hu_mem := vertPath_mem Hswap (le_rfl : t i ≤ t i) (ht_mono (Nat.le_succ j))
                (by
                  rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
                  have hx1' : x1 = t i := le_antisymm hx1.2 hx1.1
                  subst hx1'
                  exact hU_sq ⟨(x2, t i), ⟨hx2, Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))⟩, rfl⟩)
                (Set.left_mem_Icc.mpr le_rfl)
              exact hu_mem _
            · right
              rintro _ ⟨u, _, rfl⟩
              have hu_mem := vertPath_mem Hswap (le_rfl : t i ≤ t i) (ht_mono (Nat.le_succ j))
                (by
                  rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
                  have hx1' : x1 = t i := le_antisymm hx1.2 hx1.1
                  subst hx1'
                  exact hV_sq ⟨(x2, t i), ⟨hx2, Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))⟩, rfl⟩)
                (Set.left_mem_Icc.mpr le_rfl)
              exact hu_mem _)
      have hH0 : ∀ τ : I, H (τ, 0) = x₀ := fun τ => (H.prop' τ 0 (Or.inl rfl)).trans p.source
      have hH1 : ∀ τ : I, H (τ, 1) = x₀ := fun τ => (H.prop' τ 1 (Or.inr rfl)).trans p.target
      have hb0 : b 0 = 1 := by
        dsimp [b]
        have hU0 : vertPath Hswap (t 0) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)) '' Set.Icc 0 1 ⊆ U := by
          rintro _ ⟨u, _, rfl⟩
          dsimp [vertPath, Hswap]
          rw [ht0, hH0]
          exact hx₀U
        have h0 : (vertPath Hswap (t 0) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 = x₀ := by
          dsimp [vertPath, Hswap]; rw [ht0, hH0]
        have h1 : (vertPath Hswap (t 0) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 1 = x₀ := by
          dsimp [vertPath, Hswap]; rw [ht0, hH0]
        have h_eq : subpath (vertPath Hswap (t 0) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one =
            (Path.refl x₀).cast h0 h1 := by
          ext u
          dsimp [subpath, vertPath, Hswap]
          exact (congrArg (fun τ => H (⟨_, _⟩, τ)) ht0).trans (hH0 _)
        rw [evalSeg_eq_U _ _ _ _ (Or.inl hU0) hU0]
        have hl : liftPath (subpath (vertPath Hswap (t 0) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)))
            0 1 zero_le_one) (fun u => hU0 (subpath_mem_image _ zero_le_one u)) =
            liftPath ((Path.refl x₀).cast h0 h1) (fun _ => by simpa using hx₀U) := by
          ext u; simp [liftPath, h_eq]
        exact (evalU_congr _ (fun _ => by simpa using hx₀U) (by rw [hl])).trans
          ((evalU_cast (Path.refl x₀) h0 h1 (fun _ => hx₀U)).trans (evalU_refl x₀ hx₀U))
      have hbM : b M = 1 := by
        dsimp [b]
        have hUM : vertPath Hswap (t M) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)) '' Set.Icc 0 1 ⊆ U := by
          rintro _ ⟨u, _, rfl⟩
          dsimp [vertPath, Hswap]
          rw [hM M le_rfl, hH1]
          exact hx₀U
        have h0 : (vertPath Hswap (t M) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 = x₀ := by
          dsimp [vertPath, Hswap]; rw [hM M le_rfl, hH1]
        have h1 : (vertPath Hswap (t M) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 1 = x₀ := by
          dsimp [vertPath, Hswap]; rw [hM M le_rfl, hH1]
        have h_eq : subpath (vertPath Hswap (t M) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one =
            (Path.refl x₀).cast h0 h1 := by
          ext u
          dsimp [subpath, vertPath, Hswap]
          exact (congrArg (fun τ => H (⟨_, _⟩, τ)) (hM M le_rfl)).trans (hH1 _)
        rw [evalSeg_eq_U _ _ _ _ (Or.inl hUM) hUM]
        have hl : liftPath (subpath (vertPath Hswap (t M) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)))
            0 1 zero_le_one) (fun u => hUM (subpath_mem_image _ zero_le_one u)) =
            liftPath ((Path.refl x₀).cast h0 h1) (fun _ => by simpa using hx₀U) := by
          ext u; simp [liftPath, h_eq]
        exact (evalU_congr _ (fun _ => by simpa using hx₀U) (by rw [hl])).trans
          ((evalU_cast (Path.refl x₀) h0 h1 (fun _ => hx₀U)).trans (evalU_refl x₀ hx₀U))
      have hgrid : ∀ i < M, a i * b (i + 1) = b i * a' i := by
        intro i hi
        dsimp [a, a', b]
        rw [dite_eq_left hi, dite_eq_left hi]
        rcases hcov_sq j i with hU_sq | hV_sq
        · have hU_swap : Hswap '' (Set.Icc (t i) (t (i + 1)) ×ˢ Set.Icc (t j) (t (j + 1))) ⊆ U := by
            rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
            exact hU_sq ⟨(x2, x1), ⟨hx2, hx1⟩, rfl⟩
          have h_sq := liftSquare_boundary_homotopic Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
          have h_ai : evalSeg (rowPath (t j)) (t i) (t (i + 1)) (ht_mono (Nat.le_succ i))
              ((hrow_valid j (Nat.le_of_lt hj)).2.2.2 i hi) =
              evalU (horizPath Hswap (t i) (t (i + 1)) (ht_mono (Nat.le_succ i)) (t j))
                (horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                  (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j)))) := by
            have hU_row1 : rowPath (t j) '' Set.Icc (t i) (t (i + 1)) ⊆ U := by
              rintro _ ⟨s, hs, rfl⟩
              exact hU_sq ⟨(t j, s), ⟨Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j)), hs⟩, rfl⟩
            rw [evalSeg_eq_U _ _ _ _ (Or.inl hU_row1) hU_row1]
            apply evalU_congr
            exact Path.Homotopic.refl _
          have h_a'i : evalSeg (rowPath (t (j + 1))) (t i) (t (i + 1)) (ht_mono (Nat.le_succ i))
              ((hrow_valid (j + 1) hj).2.2.2 i hi) =
              evalU (horizPath Hswap (t i) (t (i + 1)) (ht_mono (Nat.le_succ i)) (t (j + 1)))
                (horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                  (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ j)))) := by
            have hU_row2 : rowPath (t (j + 1)) '' Set.Icc (t i) (t (i + 1)) ⊆ U := by
              rintro _ ⟨s, hs, rfl⟩
              exact hU_sq ⟨(t (j + 1), s), ⟨Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ j)), hs⟩, rfl⟩
            rw [evalSeg_eq_U _ _ _ _ (Or.inl hU_row2) hU_row2]
            apply evalU_congr
            exact Path.Homotopic.refl _
          have h_bi : ∀ {hcov}, evalSeg (vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one hcov =
              evalU (vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)))
                (vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                  (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i)))) := by
            intro hcov
            have hU_v : vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)) '' Set.Icc 0 1 ⊆ U :=
              fun _ ⟨u, _, hu⟩ => hu ▸
                vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                  (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _
            rw [evalSeg_eq_U _ _ _ _ hcov hU_v]
            exact evalU_subpath_zero_one _ _ _
          have h_bi1 : ∀ {hcov}, evalSeg (vertPath Hswap (t (i + 1)) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one hcov =
              evalU (vertPath Hswap (t (i + 1)) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)))
                (vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                  (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i)))) := by
            intro hcov
            have hU_v : vertPath Hswap (t (i + 1)) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)) '' Set.Icc 0 1 ⊆ U :=
              fun _ ⟨u, _, hu⟩ => hu ▸
                vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                  (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _
            rw [evalSeg_eq_U _ _ _ _ hcov hU_v]
            exact evalU_subpath_zero_one _ _ _
          rw [h_ai, h_a'i,
            @h_bi (Or.inl (fun _ ⟨u, _, hu⟩ => hu ▸ vertPath_mem Hswap (ht_mono (Nat.le_succ i))
              (ht_mono (Nat.le_succ j)) hU_swap (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _)),
            @h_bi1 (Or.inl (fun _ ⟨u, _, hu⟩ => hu ▸ vertPath_mem Hswap (ht_mono (Nat.le_succ i))
              (ht_mono (Nat.le_succ j)) hU_swap (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _))]
          rw [← evalU_trans _ _ (fun u => by
            dsimp [Path.trans]; split_ifs
            · exact horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j))) _
            · exact vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _)]
          rw [← evalU_trans _ _ (fun u => by
            dsimp [Path.trans]; split_ifs
            · exact vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _
            · exact horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hU_swap
                (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ j))) _)]
          refine evalU_congr _ _ ?_
          rw [liftPath_trans, liftPath_trans]
          exact h_sq
        · have hV_swap : Hswap '' (Set.Icc (t i) (t (i + 1)) ×ˢ Set.Icc (t j) (t (j + 1))) ⊆ V := by
            rintro _ ⟨⟨x1, x2⟩, ⟨hx1, hx2⟩, rfl⟩
            exact hV_sq ⟨(x2, x1), ⟨hx2, hx1⟩, rfl⟩
          have h_sq := liftSquare_boundary_homotopic Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
          have h_ai : evalSeg (rowPath (t j)) (t i) (t (i + 1)) (ht_mono (Nat.le_succ i))
              ((hrow_valid j (Nat.le_of_lt hj)).2.2.2 i hi) =
              evalV (horizPath Hswap (t i) (t (i + 1)) (ht_mono (Nat.le_succ i)) (t j))
                (horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                  (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j)))) := by
            have hV_row1 : rowPath (t j) '' Set.Icc (t i) (t (i + 1)) ⊆ V := by
              rintro _ ⟨s, hs, rfl⟩
              exact hV_sq ⟨(t j, s), ⟨Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j)), hs⟩, rfl⟩
            rw [evalSeg_eq_V _ _ _ _ (Or.inr hV_row1) hV_row1]
            apply evalV_congr
            exact Path.Homotopic.refl _
          have h_a'i : evalSeg (rowPath (t (j + 1))) (t i) (t (i + 1)) (ht_mono (Nat.le_succ i))
              ((hrow_valid (j + 1) hj).2.2.2 i hi) =
              evalV (horizPath Hswap (t i) (t (i + 1)) (ht_mono (Nat.le_succ i)) (t (j + 1)))
                (horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                  (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ j)))) := by
            have hV_row2 : rowPath (t (j + 1)) '' Set.Icc (t i) (t (i + 1)) ⊆ V := by
              rintro _ ⟨s, hs, rfl⟩
              exact hV_sq ⟨(t (j + 1), s), ⟨Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ j)), hs⟩, rfl⟩
            rw [evalSeg_eq_V _ _ _ _ (Or.inr hV_row2) hV_row2]
            apply evalV_congr
            exact Path.Homotopic.refl _
          have h_bi : ∀ {hcov}, evalSeg (vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one hcov =
              evalV (vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)))
                (vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                  (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i)))) := by
            intro hcov
            have hV_v : vertPath Hswap (t i) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)) '' Set.Icc 0 1 ⊆ V :=
              fun _ ⟨u, _, hu⟩ => hu ▸
                vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                  (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _
            rw [evalSeg_eq_V _ _ _ _ hcov hV_v]
            exact evalV_subpath_zero_one _ _ _
          have h_bi1 : ∀ {hcov}, evalSeg (vertPath Hswap (t (i + 1)) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j))) 0 1 zero_le_one hcov =
              evalV (vertPath Hswap (t (i + 1)) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)))
                (vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                  (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i)))) := by
            intro hcov
            have hV_v : vertPath Hswap (t (i + 1)) (t j) (t (j + 1)) (ht_mono (Nat.le_succ j)) '' Set.Icc 0 1 ⊆ V :=
              fun _ ⟨u, _, hu⟩ => hu ▸
                vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                  (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _
            rw [evalSeg_eq_V _ _ _ _ hcov hV_v]
            exact evalV_subpath_zero_one _ _ _
          rw [h_ai, h_a'i,
            @h_bi (Or.inr (fun _ ⟨u, _, hu⟩ => hu ▸ vertPath_mem Hswap (ht_mono (Nat.le_succ i))
              (ht_mono (Nat.le_succ j)) hV_swap (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _)),
            @h_bi1 (Or.inr (fun _ ⟨u, _, hu⟩ => hu ▸ vertPath_mem Hswap (ht_mono (Nat.le_succ i))
              (ht_mono (Nat.le_succ j)) hV_swap (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _))]
          rw [← evalV_trans _ _ (fun u => by
            dsimp [Path.trans]; split_ifs
            · exact horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ j))) _
            · exact vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _)]
          rw [← evalV_trans _ _ (fun u => by
            dsimp [Path.trans]; split_ifs
            · exact vertPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                (Set.left_mem_Icc.mpr (ht_mono (Nat.le_succ i))) _
            · exact horizPath_mem Hswap (ht_mono (Nat.le_succ i)) (ht_mono (Nat.le_succ j)) hV_swap
                (Set.right_mem_Icc.mpr (ht_mono (Nat.le_succ j))) _)]
          refine evalV_congr _ _ ?_
          rw [liftPath_trans, liftPath_trans]
          exact h_sq
      dsimp [evalPart]
      exact monoidProd_eq_of_grid M a a' b hb0 hbM hgrid
    have hrow_all : ∀ (j : ℕ) (hj : j ≤ M),
        evalPart (rowPath (t 0)) t M (hrow_valid 0 (Nat.zero_le M)) =
        evalPart (rowPath (t j)) t M (hrow_valid j hj) := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih => exact (ih (Nat.le_of_lt hj)).trans (hrow_step j hj)
    have h0M := hrow_all M le_rfl
    have hp_eq : rowPath (t 0) = p := by rw [ht0, hrow0]
    have hq_eq : rowPath (t M) = q := by rw [hM M le_rfl, hrow1]
    have evalPart_congr_path : ∀ {p₁ p₂ : Path x₀ x₀} (hp : p₁ = p₂) (t : ℕ → I) (N : ℕ)
        (h1 : ValidPart p₁ 0 t N) (h2 : ValidPart p₂ 0 t N),
        evalPart p₁ t N h1 = evalPart p₂ t N h2 := by
      intro p₁ p₂ hp t N h1 h2; subst hp; rfl
    rw [evalPath_eq_evalPart p t M (hp_eq ▸ hrow_valid 0 (Nat.zero_le M)),
      evalPath_eq_evalPart q t M (hq_eq ▸ hrow_valid M le_rfl)]
    exact (evalPart_congr_path hp_eq.symm t M
      (hp_eq ▸ hrow_valid 0 (Nat.zero_le M)) (hrow_valid 0 (Nat.zero_le M))).trans
      (h0M.trans (evalPart_congr_path hq_eq t M
        (hrow_valid M le_rfl) (hq_eq ▸ hrow_valid M le_rfl)))
  -- Multiplicativity of evalPath on loops at x₀
  have evalPath_trans : ∀ (p q : Path x₀ x₀), evalPath (p.trans q) = evalPath p * evalPath q := by
    intro p q
    obtain ⟨t₁, N₁, ht₁⟩ := exists_validPart p
    obtain ⟨t₂, N₂, ht₂⟩ := exists_validPart q
    let t : ℕ → I := fun k =>
      if k ≤ N₁ then ⟨(t₁ k : ℝ) / 2, by constructor <;> linarith [(t₁ k).2.1, (t₁ k).2.2]⟩
      else ⟨1 / 2 + (t₂ (k - N₁) : ℝ) / 2, by constructor <;> linarith [(t₂ (k - N₁)).2.1, (t₂ (k - N₁)).2.2]⟩
    have ht_valid : ValidPart (p.trans q) 0 t (N₁ + N₂) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · ext; simp [t, ht₁.1]
      · intro i j hij
        rw [← Subtype.coe_le_coe]
        dsimp [t]
        split_ifs with h1 h2 h2
        · exact div_le_div_of_nonneg_right (ht₁.2.1 hij) (by norm_num)
        · have : (t₁ i : ℝ) ≤ 1 := (t₁ i).2.2
          have : 0 ≤ (t₂ (j - N₁) : ℝ) := (t₂ _).2.1
          linarith
        · omega
        · have : t₂ (i - N₁) ≤ t₂ (j - N₁) := ht₂.2.1 (Nat.sub_le_sub_right hij N₁)
          linarith [Subtype.coe_le_coe.mpr this]
      · ext
        dsimp [t]
        split_ifs with h
        · have hN2 : N₂ = 0 := by omega
          have h01 : (0 : I) = 1 := by
            have h1 : t₂ 0 = t₂ N₂ := congrArg t₂ hN2.symm
            exact ht₂.1.symm.trans (h1.trans ht₂.2.2.1)
          exact absurd (congrArg Subtype.val h01) (by norm_num)
        · simp [ht₂.2.2.1]; norm_num
      · intro k hk
        by_cases hk1 : k < N₁
        · have hk1' : k + 1 ≤ N₁ := hk1
          rcases ht₁.2.2.2 k hk1 with hU_sub | hV_sub
          · left
            rintro _ ⟨u, hu, rfl⟩
            have hu12 : (u : ℝ) ≤ 1 / 2 := by
              have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
              dsimp [t] at this; rw [ite_eq_left hk1'] at this
              linarith [(t₁ (k + 1)).2.2]
            rw [Path.trans_apply, dite_eq_left hu12]
            refine hU_sub ⟨⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu12]⟩, ⟨?_, ?_⟩, rfl⟩
            · have : (t k : ℝ) ≤ (u : ℝ) := hu.1
              dsimp [t] at this; rw [ite_eq_left hk1.le] at this
              rw [← Subtype.coe_le_coe]; dsimp; linarith
            · have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
              dsimp [t] at this; rw [ite_eq_left hk1'] at this
              rw [← Subtype.coe_le_coe]; dsimp; linarith
          · right
            rintro _ ⟨u, hu, rfl⟩
            have hu12 : (u : ℝ) ≤ 1 / 2 := by
              have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
              dsimp [t] at this; rw [ite_eq_left hk1'] at this
              linarith [(t₁ (k + 1)).2.2]
            rw [Path.trans_apply, dite_eq_left hu12]
            refine hV_sub ⟨⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu12]⟩, ⟨?_, ?_⟩, rfl⟩
            · have : (t k : ℝ) ≤ (u : ℝ) := hu.1
              dsimp [t] at this; rw [ite_eq_left hk1.le] at this
              rw [← Subtype.coe_le_coe]; dsimp; linarith
            · have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
              dsimp [t] at this; rw [ite_eq_left hk1'] at this
              rw [← Subtype.coe_le_coe]; dsimp; linarith
        · have hk1_ge : N₁ ≤ k := Nat.le_of_not_lt hk1
          have hk2 : k - N₁ < N₂ := by omega
          rcases ht₂.2.2.2 (k - N₁) hk2 with hU_sub | hV_sub
          · left
            rintro _ ⟨u, hu, rfl⟩
            have hu_ge : 1 / 2 ≤ (u : ℝ) := by
              have : (t k : ℝ) ≤ (u : ℝ) := hu.1
              dsimp [t] at this
              split_ifs at this with hk_le
              · have hk_eq : k = N₁ := le_antisymm hk_le hk1_ge
                subst hk_eq; simp [ht₁.2.2.1] at this; linarith
              · linarith [(t₂ (k - N₁)).2.1]
            by_cases hu_eq : (u : ℝ) = 1 / 2
            · have h_val : (p.trans q) u = x₀ := by
                rw [Path.trans_apply, dite_eq_left hu_eq.le]
                have h1 : (⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu_eq]⟩ : I) = 1 :=
                  Subtype.ext (by simp; linarith)
                rw [h1, p.target]
              rw [h_val]; exact hx₀U
            · have hu_gt : ¬ (u : ℝ) ≤ 1 / 2 := fun h => hu_eq (le_antisymm h hu_ge)
              rw [Path.trans_apply, dite_eq_right hu_gt]
              refine hU_sub ⟨⟨2 * (u : ℝ) - 1, by constructor <;> linarith [hu_ge, u.2.2]⟩, ⟨?_, ?_⟩, rfl⟩
              · have : (t k : ℝ) ≤ (u : ℝ) := hu.1
                dsimp [t] at this
                split_ifs at this with hk_le
                · have hk_eq : k = N₁ := le_antisymm hk_le hk1_ge
                  subst hk_eq; simp [ht₁.2.2.1, ht₂.1] at this ⊢
                · rw [← Subtype.coe_le_coe]; dsimp; linarith
              · have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
                dsimp [t] at this
                have hk1_gt : ¬ k + 1 ≤ N₁ := by omega
                rw [ite_eq_right hk1_gt] at this
                have h_idx : k + 1 - N₁ = k - N₁ + 1 := by omega
                rw [h_idx] at this
                rw [← Subtype.coe_le_coe]; dsimp; linarith
          · right
            rintro _ ⟨u, hu, rfl⟩
            have hu_ge : 1 / 2 ≤ (u : ℝ) := by
              have : (t k : ℝ) ≤ (u : ℝ) := hu.1
              dsimp [t] at this
              split_ifs at this with hk_le
              · have hk_eq : k = N₁ := le_antisymm hk_le hk1_ge
                subst hk_eq; simp [ht₁.2.2.1] at this; linarith
              · linarith [(t₂ (k - N₁)).2.1]
            by_cases hu_eq : (u : ℝ) = 1 / 2
            · have h_val : (p.trans q) u = x₀ := by
                rw [Path.trans_apply, dite_eq_left hu_eq.le]
                have h1 : (⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu_eq]⟩ : I) = 1 :=
                  Subtype.ext (by simp; linarith)
                rw [h1, p.target]
              rw [h_val]; exact hx₀V
            · have hu_gt : ¬ (u : ℝ) ≤ 1 / 2 := fun h => hu_eq (le_antisymm h hu_ge)
              rw [Path.trans_apply, dite_eq_right hu_gt]
              refine hV_sub ⟨⟨2 * (u : ℝ) - 1, by constructor <;> linarith [hu_ge, u.2.2]⟩, ⟨?_, ?_⟩, rfl⟩
              · have : (t k : ℝ) ≤ (u : ℝ) := hu.1
                dsimp [t] at this
                split_ifs at this with hk_le
                · have hk_eq : k = N₁ := le_antisymm hk_le hk1_ge
                  subst hk_eq; simp [ht₁.2.2.1, ht₂.1] at this ⊢
                · rw [← Subtype.coe_le_coe]; dsimp; linarith
              · have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
                dsimp [t] at this
                have hk1_gt : ¬ k + 1 ≤ N₁ := by omega
                rw [ite_eq_right hk1_gt] at this
                have h_idx : k + 1 - N₁ = k - N₁ + 1 := by omega
                rw [h_idx] at this
                rw [← Subtype.coe_le_coe]; dsimp; linarith
    rw [evalPath_eq_evalPart (p.trans q) t (N₁ + N₂) ht_valid,
      evalPath_eq_evalPart p t₁ N₁ ht₁, evalPath_eq_evalPart q t₂ N₂ ht₂]
    dsimp only [evalPart]
    have h_first : ∀ (k : ℕ) (hk : k < N₁),
        evalSeg (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k))
          (ht_valid.2.2.2 k (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))) =
        evalSeg p (t₁ k) (t₁ (k + 1)) (ht₁.2.1 (Nat.le_succ k)) (ht₁.2.2.2 k hk) := by
      intro k hk
      have hk1' : k + 1 ≤ N₁ := hk
      have h_sub_eq : ∀ u : I, subpath (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k)) u =
          subpath p (t₁ k) (t₁ (k + 1)) (ht₁.2.1 (Nat.le_succ k)) u := by
        intro u
        dsimp [subpath]
        have hu0 : (0 : ℝ) ≤ u := u.2.1
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        have hle12 : (1 - (u : ℝ)) * (t k : ℝ) + (u : ℝ) * (t (k + 1) : ℝ) ≤ 1 / 2 := by
          dsimp [t]; rw [ite_eq_left hk.le, ite_eq_left hk1']
          nlinarith [(t₁ k).2.2, (t₁ (k + 1)).2.2]
        rw [Path.trans_apply, dite_eq_left hle12]
        congr 1; ext
        dsimp [t]; rw [ite_eq_left hk.le, ite_eq_left hk1']
        ring
      have h_end0 : (p.trans q) (t k) = p (t₁ k) := by
        have := h_sub_eq 0; simp only [Path.source] at this; exact this
      have h_end1 : (p.trans q) (t (k + 1)) = p (t₁ (k + 1)) := by
        have := h_sub_eq 1; simp only [Path.target] at this; exact this
      rcases ht₁.2.2.2 k hk with hU_sub | hV_sub
      · have hU_pq : (p.trans q) '' Set.Icc (t k) (t (k + 1)) ⊆ U := by
          rintro _ ⟨u, hu, rfl⟩
          have hu12 : (u : ℝ) ≤ 1 / 2 := by
            have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
            dsimp [t] at this; rw [ite_eq_left hk1'] at this
            linarith [(t₁ (k + 1)).2.2]
          rw [Path.trans_apply, dite_eq_left hu12]
          refine hU_sub ⟨⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu12]⟩, ⟨?_, ?_⟩, rfl⟩
          · have : (t k : ℝ) ≤ (u : ℝ) := hu.1
            dsimp [t] at this; rw [ite_eq_left hk.le] at this
            rw [← Subtype.coe_le_coe]; dsimp; linarith
          · have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
            dsimp [t] at this; rw [ite_eq_left hk1'] at this
            rw [← Subtype.coe_le_coe]; dsimp; linarith
        rw [evalSeg_eq_U _ _ _ _ (Or.inl hU_pq) hU_pq, evalSeg_eq_U _ _ _ _ (Or.inl hU_sub) hU_sub]
        rw [← evalU_cast (subpath p (t₁ k) (t₁ (k + 1)) (ht₁.2.1 (Nat.le_succ k)))
          h_end0 h_end1
          (fun u => hU_sub (subpath_mem_image p (ht₁.2.1 (Nat.le_succ k)) u))]
        apply evalU_congr
        refine ⟨{
          toFun := fun x => ⟨subpath (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k)) x.2,
            hU_pq (subpath_mem_image (p.trans q) (ht_valid.2.1 (Nat.le_succ k)) x.2)⟩
          continuous_toFun := Continuous.subtype_mk
            ((subpath (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k))).continuous.comp
              continuous_snd) _
          map_zero_left := fun u => by ext; rfl
          map_one_left := fun u => by ext; exact h_sub_eq u
          prop' := fun τ u hu => by rcases hu with rfl | rfl <;> ext <;> simp [liftPath, subpath, h_end0, h_end1]
        }⟩
      · have hV_pq : (p.trans q) '' Set.Icc (t k) (t (k + 1)) ⊆ V := by
          rintro _ ⟨u, hu, rfl⟩
          have hu12 : (u : ℝ) ≤ 1 / 2 := by
            have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
            dsimp [t] at this; rw [ite_eq_left hk1'] at this
            linarith [(t₁ (k + 1)).2.2]
          rw [Path.trans_apply, dite_eq_left hu12]
          refine hV_sub ⟨⟨2 * (u : ℝ), by constructor <;> linarith [u.2.1, hu12]⟩, ⟨?_, ?_⟩, rfl⟩
          · have : (t k : ℝ) ≤ (u : ℝ) := hu.1
            dsimp [t] at this; rw [ite_eq_left hk.le] at this
            rw [← Subtype.coe_le_coe]; dsimp; linarith
          · have : (u : ℝ) ≤ (t (k + 1) : ℝ) := hu.2
            dsimp [t] at this; rw [ite_eq_left hk1'] at this
            rw [← Subtype.coe_le_coe]; dsimp; linarith
        rw [evalSeg_eq_V _ _ _ _ (Or.inr hV_pq) hV_pq, evalSeg_eq_V _ _ _ _ (Or.inr hV_sub) hV_sub]
        rw [← evalV_cast (subpath p (t₁ k) (t₁ (k + 1)) (ht₁.2.1 (Nat.le_succ k)))
          h_end0 h_end1
          (fun u => hV_sub (subpath_mem_image p (ht₁.2.1 (Nat.le_succ k)) u))]
        apply evalV_congr
        refine ⟨{
          toFun := fun x => ⟨subpath (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k)) x.2,
            hV_pq (subpath_mem_image (p.trans q) (ht_valid.2.1 (Nat.le_succ k)) x.2)⟩
          continuous_toFun := Continuous.subtype_mk
            ((subpath (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k))).continuous.comp
              continuous_snd) _
          map_zero_left := fun u => by ext; rfl
          map_one_left := fun u => by ext; exact h_sub_eq u
          prop' := fun τ u hu => by rcases hu with rfl | rfl <;> ext <;> simp [liftPath, subpath, h_end0, h_end1]
        }⟩
    have h_second : ∀ (m : ℕ) (hm : m < N₂),
        evalSeg (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1)) (ht_valid.2.1 (Nat.le_succ (N₁ + m)))
          (ht_valid.2.2.2 (N₁ + m) (Nat.add_lt_add_left hm N₁)) =
        evalSeg q (t₂ m) (t₂ (m + 1)) (ht₂.2.1 (Nat.le_succ m)) (ht₂.2.2.2 m hm) := by
      intro m hm
      have h_sub_eq : ∀ u : I, subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
          (ht_valid.2.1 (Nat.le_succ (N₁ + m))) u =
          subpath q (t₂ m) (t₂ (m + 1)) (ht₂.2.1 (Nat.le_succ m)) u := by
        intro u
        dsimp [subpath]
        have hu0 : (0 : ℝ) ≤ u := u.2.1
        have hu1 : (u : ℝ) ≤ 1 := u.2.2
        have h_t_m : (t (N₁ + m) : ℝ) = 1 / 2 + (t₂ m : ℝ) / 2 := by
          dsimp [t]
          split_ifs with h
          · have hm0 : m = 0 := by omega
            subst hm0; simp [ht₁.2.2.1, ht₂.1]
          · simp
        have h_t_m1 : (t (N₁ + m + 1) : ℝ) = 1 / 2 + (t₂ (m + 1) : ℝ) / 2 := by
          dsimp [t]
          rw [ite_eq_right (by omega)]
          have : N₁ + m + 1 - N₁ = m + 1 := by omega
          rw [this]
        have h_ge12 : 1 / 2 ≤ (1 - (u : ℝ)) * (t (N₁ + m) : ℝ) + (u : ℝ) * (t (N₁ + m + 1) : ℝ) := by
          rw [h_t_m, h_t_m1]
          nlinarith [(t₂ m).2.1, (t₂ (m + 1)).2.1]
        by_cases heq12 : (1 - (u : ℝ)) * (t (N₁ + m) : ℝ) + (u : ℝ) * (t (N₁ + m + 1) : ℝ) = 1 / 2
        · rw [Path.trans_apply, dite_eq_left heq12.le]
          have h1 : (⟨2 * ((1 - (u : ℝ)) * (t (N₁ + m) : ℝ) + (u : ℝ) * (t (N₁ + m + 1) : ℝ)), by
              constructor <;> linarith⟩ : I) = 1 := Subtype.ext (by simp; linarith)
          rw [h1, p.target]
          rw [h_t_m, h_t_m1] at heq12
          have h2 : (1 - (u : ℝ)) * (t₂ m : ℝ) + (u : ℝ) * (t₂ (m + 1) : ℝ) = 0 := by linarith
          have h0 : (⟨(1 - (u : ℝ)) * (t₂ m : ℝ) + (u : ℝ) * (t₂ (m + 1) : ℝ), by
              have := (t₂ m).2.1; have := (t₂ (m + 1)).2.2; constructor <;> nlinarith⟩ : I) = 0 :=
            Subtype.ext h2
          rw [h0, q.source]
        · have hgt12 : ¬ (1 - (u : ℝ)) * (t (N₁ + m) : ℝ) + (u : ℝ) * (t (N₁ + m + 1) : ℝ) ≤ 1 / 2 :=
            fun h => heq12 (le_antisymm h h_ge12)
          rw [Path.trans_apply, dite_eq_right hgt12]
          congr 1; ext; dsimp only
          rw [h_t_m, h_t_m1]
          ring
      have h_end0 : (p.trans q) (t (N₁ + m)) = q (t₂ m) := by
        have := h_sub_eq 0; simp only [Path.source] at this; exact this
      have h_end1 : (p.trans q) (t (N₁ + m + 1)) = q (t₂ (m + 1)) := by
        have := h_sub_eq 1; simp only [Path.target] at this; exact this
      have hcov_pq : (p.trans q) '' Set.Icc (t (N₁ + m)) (t (N₁ + m + 1)) ⊆ U ∨
          (p.trans q) '' Set.Icc (t (N₁ + m)) (t (N₁ + m + 1)) ⊆ V :=
        ht_valid.2.2.2 (N₁ + m) (Nat.add_lt_add_left hm N₁)
      rcases ht₂.2.2.2 m hm with hU_sub | hV_sub
      · have hU_pq : (p.trans q) '' Set.Icc (t (N₁ + m)) (t (N₁ + m + 1)) ⊆ U := by
          rintro _ ⟨u, hu, rfl⟩
          have hu_sub : ∃ w : I, (p.trans q) u = subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
              (ht_valid.2.1 (Nat.le_succ (N₁ + m))) w := by
            have hle : (t (N₁ + m) : ℝ) ≤ (t (N₁ + m + 1) : ℝ) := ht_valid.2.1 (Nat.le_succ _)
            by_cases heq : t (N₁ + m) = t (N₁ + m + 1)
            · refine ⟨0, ?_⟩
              have hu_eq : u = t (N₁ + m) := le_antisymm (heq ▸ hu.2) hu.1
              rw [hu_eq]; simp [subpath]
            · have hlt : (t (N₁ + m) : ℝ) < (t (N₁ + m + 1) : ℝ) :=
                lt_of_le_of_ne hle (fun h => heq (Subtype.ext h))
              let w_r : ℝ := ((u : ℝ) - (t (N₁ + m) : ℝ)) / ((t (N₁ + m + 1) : ℝ) - (t (N₁ + m) : ℝ))
              have hw0 : 0 ≤ w_r := div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hlt).le
              have hw1 : w_r ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr
                (sub_le_sub_right (Subtype.coe_le_coe.mpr hu.2) (t (N₁ + m) : ℝ))
              refine ⟨⟨w_r, hw0, hw1⟩, ?_⟩
              dsimp [subpath]; congr 1; ext; dsimp [w_r]; field_simp; ring
          obtain ⟨w, hw⟩ := hu_sub
          rw [hw, h_sub_eq w]
          exact hU_sub (subpath_mem_image q (ht₂.2.1 (Nat.le_succ m)) w)
        rw [evalSeg_eq_U _ _ _ _ (Or.inl hU_pq) hU_pq, evalSeg_eq_U _ _ _ _ (Or.inl hU_sub) hU_sub]
        rw [← evalU_cast (subpath q (t₂ m) (t₂ (m + 1)) (ht₂.2.1 (Nat.le_succ m)))
          h_end0 h_end1
          (fun u => hU_sub (subpath_mem_image q (ht₂.2.1 (Nat.le_succ m)) u))]
        apply evalU_congr
        refine ⟨{
          toFun := fun x => ⟨subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
            (ht_valid.2.1 (Nat.le_succ (N₁ + m))) x.2,
            hU_pq (subpath_mem_image (p.trans q) (ht_valid.2.1 (Nat.le_succ (N₁ + m))) x.2)⟩
          continuous_toFun := Continuous.subtype_mk
            ((subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
              (ht_valid.2.1 (Nat.le_succ (N₁ + m)))).continuous.comp continuous_snd) _
          map_zero_left := fun u => by ext; rfl
          map_one_left := fun u => by ext; exact h_sub_eq u
          prop' := fun τ u hu => by rcases hu with rfl | rfl <;> ext <;> simp [liftPath, subpath, h_end0, h_end1]
        }⟩
      · have hV_pq : (p.trans q) '' Set.Icc (t (N₁ + m)) (t (N₁ + m + 1)) ⊆ V := by
          rintro _ ⟨u, hu, rfl⟩
          have hu_sub : ∃ w : I, (p.trans q) u = subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
              (ht_valid.2.1 (Nat.le_succ (N₁ + m))) w := by
            have hle : (t (N₁ + m) : ℝ) ≤ (t (N₁ + m + 1) : ℝ) := ht_valid.2.1 (Nat.le_succ _)
            by_cases heq : t (N₁ + m) = t (N₁ + m + 1)
            · refine ⟨0, ?_⟩
              have hu_eq : u = t (N₁ + m) := le_antisymm (heq ▸ hu.2) hu.1
              rw [hu_eq]; simp [subpath]
            · have hlt : (t (N₁ + m) : ℝ) < (t (N₁ + m + 1) : ℝ) :=
                lt_of_le_of_ne hle (fun h => heq (Subtype.ext h))
              let w_r : ℝ := ((u : ℝ) - (t (N₁ + m) : ℝ)) / ((t (N₁ + m + 1) : ℝ) - (t (N₁ + m) : ℝ))
              have hw0 : 0 ≤ w_r := div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hlt).le
              have hw1 : w_r ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr
                (sub_le_sub_right (Subtype.coe_le_coe.mpr hu.2) (t (N₁ + m) : ℝ))
              refine ⟨⟨w_r, hw0, hw1⟩, ?_⟩
              dsimp [subpath]; congr 1; ext; dsimp [w_r]; field_simp; ring
          obtain ⟨w, hw⟩ := hu_sub
          rw [hw, h_sub_eq w]
          exact hV_sub (subpath_mem_image q (ht₂.2.1 (Nat.le_succ m)) w)
        rw [evalSeg_eq_V _ _ _ _ (Or.inr hV_pq) hV_pq, evalSeg_eq_V _ _ _ _ (Or.inr hV_sub) hV_sub]
        rw [← evalV_cast (subpath q (t₂ m) (t₂ (m + 1)) (ht₂.2.1 (Nat.le_succ m)))
          h_end0 h_end1
          (fun u => hV_sub (subpath_mem_image q (ht₂.2.1 (Nat.le_succ m)) u))]
        apply evalV_congr
        refine ⟨{
          toFun := fun x => ⟨subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
            (ht_valid.2.1 (Nat.le_succ (N₁ + m))) x.2,
            hV_pq (subpath_mem_image (p.trans q) (ht_valid.2.1 (Nat.le_succ (N₁ + m))) x.2)⟩
          continuous_toFun := Continuous.subtype_mk
            ((subpath (p.trans q) (t (N₁ + m)) (t (N₁ + m + 1))
              (ht_valid.2.1 (Nat.le_succ (N₁ + m)))).continuous.comp continuous_snd) _
          map_zero_left := fun u => by ext; rfl
          map_one_left := fun u => by ext; exact h_sub_eq u
          prop' := fun τ u hu => by rcases hu with rfl | rfl <;> ext <;> simp [liftPath, subpath, h_end0, h_end1]
        }⟩
    have hsplit_prod : ∀ M ≤ N₂,
        monoidProd (fun k => if hk : k < N₁ + N₂ then
          evalSeg (p.trans q) (t k) (t (k + 1)) (ht_valid.2.1 (Nat.le_succ k)) (ht_valid.2.2.2 k hk) else 1)
          (N₁ + M) =
        monoidProd (fun k => if hk : k < N₁ then
          evalSeg p (t₁ k) (t₁ (k + 1)) (ht₁.2.1 (Nat.le_succ k)) (ht₁.2.2.2 k hk) else 1) N₁ *
        monoidProd (fun k => if hk : k < N₂ then
          evalSeg q (t₂ k) (t₂ (k + 1)) (ht₂.2.1 (Nat.le_succ k)) (ht₂.2.2.2 k hk) else 1) M := by
      intro M hM
      induction M with
      | zero =>
        rw [Nat.add_zero, monoidProd_zero, mul_one]
        refine monoidProd_congr _ _ N₁ fun k hk => ?_
        rw [dite_eq_left (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _)), dite_eq_left hk]
        exact h_first k hk
      | succ M ih =>
        rw [← Nat.add_assoc, monoidProd_succ, ih (Nat.le_of_lt hM), monoidProd_succ, ← mul_assoc]
        congr 1
        rw [dite_eq_left (Nat.add_lt_add_left (Nat.lt_of_succ_le hM) N₁), dite_eq_left (Nat.lt_of_succ_le hM)]
        exact h_second M hM
    exact hsplit_prod N₂ le_rfl
  -- Now construct Φ : FundamentalGroup X x₀ →* G
  let Φ_fun : FundamentalGroup X x₀ → G := fun α =>
    MulOpposite.unop (Quotient.liftOn α.asHom evalPath (fun _ _ h => evalPath_homotopic h))
  have hΦ_one : Φ_fun 1 = 1 := by
    change MulOpposite.unop (evalPath (Path.refl x₀)) = 1
    let t01 : ℕ → I := fun k => if k = 0 then 0 else 1
    have ht1 : ValidPart (Path.refl x₀) 0 t01 1 := by
      refine ⟨rfl, ?_, rfl, fun k hk => ?_⟩
      · intro a b hab; dsimp [t01]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
      · left; rintro _ ⟨u, _, rfl⟩; exact hx₀U
    rw [evalPath_eq_evalPart (Path.refl x₀) t01 1 ht1]
    dsimp only [evalPart]
    rw [monoidProd_succ, monoidProd_zero, one_mul, dite_eq_left Nat.zero_lt_one]
    have hU01 : (Path.refl x₀) '' Set.Icc (t01 0) (t01 1) ⊆ U := by
      rintro _ ⟨u, _, rfl⟩; exact hx₀U
    rw [evalSeg_eq_U _ _ _ _ (Or.inl hU01) hU01]
    have h0 : (Path.refl x₀) (t01 0) = x₀ := rfl
    have h1 : (Path.refl x₀) (t01 1) = x₀ := rfl
    have h_eq : subpath (Path.refl x₀) (t01 0) (t01 1) (ht1.2.1 (Nat.le_succ 0)) =
        (Path.refl x₀).cast h0.symm h1.symm := by
      ext u; rfl
    have hl : liftPath (subpath (Path.refl x₀) (t01 0) (t01 1) (ht1.2.1 (Nat.le_succ 0)))
        (fun u => hU01 (subpath_mem_image _ _ u)) =
        liftPath ((Path.refl x₀).cast h0.symm h1.symm) (fun _ => by simpa using hx₀U) := by
      ext u; rfl
    have h_eval : evalU (subpath (Path.refl x₀) (t01 0) (t01 1) (ht1.2.1 (Nat.le_succ 0)))
        (fun u => hU01 (subpath_mem_image _ _ u)) =
        evalU ((Path.refl x₀).cast h0.symm h1.symm) (fun _ => by simpa using hx₀U) :=
      evalU_congr _ _ (by rw [hl]; exact Path.Homotopic.refl _)
    rw [h_eval, evalU_cast (Path.refl x₀) h0.symm h1.symm (fun _ => hx₀U), evalU_refl, MulOpposite.unop_one]
  have hΦ_mul : ∀ α β : FundamentalGroup X x₀, Φ_fun (α * β) = Φ_fun α * Φ_fun β := by
    intro α β
    obtain ⟨p, hp⟩ := Quotient.exists_rep α.asHom
    obtain ⟨q, hq⟩ := Quotient.exists_rep β.asHom
    have hmul : (α * β).asHom = ⟦q.trans p⟧ := by
      rw [FundamentalGroup.mul_def, ← hp, ← hq]; rfl
    change MulOpposite.unop (Quotient.liftOn (α * β).asHom evalPath _) =
      MulOpposite.unop (Quotient.liftOn α.asHom evalPath _) *
      MulOpposite.unop (Quotient.liftOn β.asHom evalPath _)
    rw [hmul, ← hp, ← hq]
    change MulOpposite.unop (evalPath (q.trans p)) =
      MulOpposite.unop (evalPath p) * MulOpposite.unop (evalPath q)
    rw [evalPath_trans q p, MulOpposite.unop_mul]
  let Φ : FundamentalGroup X x₀ →* G :=
    { toFun := Φ_fun
      map_one' := hΦ_one
      map_mul' := hΦ_mul }
  refine ⟨Φ, ⟨?_, ?_⟩, ?_⟩
  · -- Φ agrees with φU
    ext α
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep α.asHom
    have h_rep : (FundamentalGroup.map iU u₀) α = FundamentalGroup.fromPath ⟦γ.map iU.continuous⟧ := by
      rw [show α = FundamentalGroup.fromPath α.asHom from rfl, ← hγ]; rfl
    rw [MonoidHom.comp_apply, h_rep]
    dsimp [Φ, Φ_fun]
    change MulOpposite.unop (evalPath (γ.map iU.continuous)) = φU α
    let t01 : ℕ → I := fun k => if k = 0 then 0 else 1
    have ht01 : ValidPart (γ.map iU.continuous) 0 t01 1 := by
      refine ⟨rfl, ?_, rfl, fun k hk => ?_⟩
      · intro a b hab; dsimp [t01]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
      · left; rintro _ ⟨u, _, rfl⟩; exact (γ u).2
    rw [evalPath_eq_evalPart (γ.map iU.continuous) t01 1 ht01]
    dsimp only [evalPart]
    rw [monoidProd_succ, monoidProd_zero, one_mul, dite_eq_left Nat.zero_lt_one]
    have hU01 : (γ.map iU.continuous) '' Set.Icc (t01 0) (t01 1) ⊆ U := by
      rintro _ ⟨u, _, rfl⟩; exact (γ u).2
    rw [evalSeg_eq_U _ _ _ _ (Or.inl hU01) hU01]
    dsimp [evalU]
    have h_loop : loopU (subpath (γ.map iU.continuous) (t01 0) (t01 1) (ht01.2.1 (Nat.le_succ 0)))
        (fun u => hU01 (subpath_mem_image _ (ht01.2.1 (Nat.le_succ 0)) u)) = α := by
      rw [show α = FundamentalGroup.fromPath α.asHom from rfl, ← hγ]
      exact loop_subpath_zero_one conn hconn_x₀ U hx₀U hconn_U γ t01 rfl rfl
        (ht01.2.1 (Nat.le_succ 0))
        (fun u => hU01 (subpath_mem_image _ (ht01.2.1 (Nat.le_succ 0)) u))
    rw [h_loop]
  · -- Φ agrees with φV
    ext α
    obtain ⟨γ, hγ⟩ := Quotient.exists_rep α.asHom
    have h_rep : (FundamentalGroup.map iV v₀) α = FundamentalGroup.fromPath ⟦γ.map iV.continuous⟧ := by
      rw [show α = FundamentalGroup.fromPath α.asHom from rfl, ← hγ]; rfl
    rw [MonoidHom.comp_apply, h_rep]
    dsimp [Φ, Φ_fun]
    change MulOpposite.unop (evalPath (γ.map iV.continuous)) = φV α
    let t01 : ℕ → I := fun k => if k = 0 then 0 else 1
    have ht01 : ValidPart (γ.map iV.continuous) 0 t01 1 := by
      refine ⟨rfl, ?_, rfl, fun k hk => ?_⟩
      · intro a b hab; dsimp [t01]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
      · right; rintro _ ⟨u, _, rfl⟩; exact (γ u).2
    rw [evalPath_eq_evalPart (γ.map iV.continuous) t01 1 ht01]
    dsimp only [evalPart]
    rw [monoidProd_succ, monoidProd_zero, one_mul, dite_eq_left Nat.zero_lt_one]
    have hV01 : (γ.map iV.continuous) '' Set.Icc (t01 0) (t01 1) ⊆ V := by
      rintro _ ⟨u, _, rfl⟩; exact (γ u).2
    rw [evalSeg_eq_V _ _ _ _ (Or.inr hV01) hV01]
    dsimp [evalV]
    have h_loop : loopV (subpath (γ.map iV.continuous) (t01 0) (t01 1) (ht01.2.1 (Nat.le_succ 0)))
        (fun u => hV01 (subpath_mem_image _ (ht01.2.1 (Nat.le_succ 0)) u)) = α := by
      rw [show α = FundamentalGroup.fromPath α.asHom from rfl, ← hγ]
      exact loop_subpath_zero_one conn hconn_x₀ V hx₀V hconn_V γ t01 rfl rfl
        (ht01.2.1 (Nat.le_succ 0))
        (fun u => hV01 (subpath_mem_image _ (ht01.2.1 (Nat.le_succ 0)) u))
    rw [h_loop]
  · -- Uniqueness
    intro Ψ ⟨hΨU, hΨV⟩
    ext α
    obtain ⟨p, hp⟩ := Quotient.exists_rep α.asHom
    obtain ⟨t, N, ht⟩ := exists_validPart p
    have hΦ_eq : MulOpposite.op (Φ α) = evalPart p t N ht := by
      dsimp [Φ, Φ_fun]
      rw [← hp]
      change evalPath p = evalPart p t N ht
      exact evalPath_eq_evalPart p t N ht
    have h_decomp : ∀ k ≤ N,
        MulOpposite.op (FundamentalGroup.fromPath ⟦((conn (p 0)).trans
          (subpath p 0 (t k) (ht.1 ▸ ht.2.1 (Nat.zero_le k)))).trans (conn (p (t k))).symm⟧ :
          FundamentalGroup X x₀) =
        monoidProd (fun m => if hm : m < N then
          MulOpposite.op (FundamentalGroup.fromPath ⟦((conn (p (t m))).trans
            (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))).trans
            (conn (p (t (m + 1)))).symm⟧ : FundamentalGroup X x₀)
          else 1) k := by
      intro k hk
      induction k with
      | zero =>
        rw [monoidProd_zero]
        refine congrArg MulOpposite.op ?_
        rw [FundamentalGroup.one_def]
        refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
        have h_zero_loop : ∀ (t0 : I) (ht0 : t0 = 0) (h00 : 0 ≤ t0),
            (((conn (p 0)).trans (subpath p 0 t0 h00)).trans (conn (p t0)).symm).Homotopic (Path.refl x₀) := by
          intro t0 ht0 h00; subst ht0
          have hsub0 : subpath p 0 0 h00 = Path.refl (p 0) := subpath_self p 0
          rw [hsub0]
          exact ((Path.Homotopic.trans_refl _).hcomp (Path.Homotopic.refl _)).trans
            (Path.Homotopic.trans_symm _)
        exact h_zero_loop (t 0) ht.1 (ht.1 ▸ ht.2.1 (Nat.zero_le 0))
      | succ k ih =>
        rw [monoidProd_succ, ← ih (Nat.le_of_lt hk), dite_eq_left (Nat.lt_of_succ_le hk), ← MulOpposite.op_mul]
        refine congrArg MulOpposite.op ?_
        have fromPathX_trans : ∀ x y : Path.Homotopic.Quotient x₀ x₀,
            FundamentalGroup.fromPath (x.trans y) =
              FundamentalGroup.fromPath y * FundamentalGroup.fromPath x := by
          intro x y; rw [FundamentalGroup.mul_def]
        have hmul := fromPathX_trans
          ⟦((conn (p 0)).trans (subpath p 0 (t k) (ht.1 ▸ ht.2.1 (Nat.zero_le k)))).trans
            (conn (p (t k))).symm⟧
          ⟦((conn (p (t k))).trans (subpath p (t k) (t (k + 1)) (ht.2.1 (Nat.le_succ k)))).trans
            (conn (p (t (k + 1)))).symm⟧
        rw [← hmul]
        refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
        -- Standard concatenation of [0, t k] and [t k, t (k+1)]
        have hsub_cat := subpath_trans_homotopic p (ht.1 ▸ ht.2.1 (Nat.zero_le k))
          (ht.2.1 (Nat.le_succ k))
        have h_assoc1 : (((conn (p 0)).trans (subpath p 0 (t (k + 1)) _)).trans (conn (p (t (k + 1)))).symm).Homotopic
            (((conn (p 0)).trans ((subpath p 0 (t k) _).trans (subpath p (t k) (t (k + 1)) _))).trans
              (conn (p (t (k + 1)))).symm) :=
          ((Path.Homotopic.refl _).hcomp hsub_cat.symm).hcomp (Path.Homotopic.refl _)
        exact h_assoc1.trans (path_concat_reassoc (conn (p 0)) (subpath p 0 (t k) _)
          (subpath p (t k) (t (k + 1)) _) (conn (p (t k))) (conn (p (t (k + 1)))))
    have hN_α : MulOpposite.op α =
        monoidProd (fun m => if hm : m < N then
          MulOpposite.op (FundamentalGroup.fromPath ⟦((conn (p (t m))).trans
            (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))).trans
            (conn (p (t (m + 1)))).symm⟧ : FundamentalGroup X x₀)
          else 1) N := by
      rw [← h_decomp N le_rfl]
      refine congrArg MulOpposite.op ?_
      rw [show α = FundamentalGroup.fromPath α.asHom from rfl, ← hp]
      refine congrArg FundamentalGroup.fromPath (Quotient.sound ?_)
      exact (hN_loop_aux conn hconn_x₀ p (t N) ht.2.2.1 (ht.1 ▸ ht.2.1 (Nat.zero_le N))).symm
    have h_map : MulOpposite.op (Ψ α) =
        monoidProd (fun m => if hm : m < N then
          MulOpposite.op (Ψ (FundamentalGroup.fromPath ⟦((conn (p (t m))).trans
            (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))).trans
            (conn (p (t (m + 1)))).symm⟧))
          else 1) N := by
      let segLoop : ℕ → FundamentalGroup X x₀ := fun m =>
        if hm : m < N then
          FundamentalGroup.fromPath ⟦((conn (p (t m))).trans
            (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))).trans
            (conn (p (t (m + 1)))).symm⟧
        else 1
      have h_hom := monoidProd_op_map Ψ segLoop N
      have hN_α' : MulOpposite.op α = monoidProd (fun m => MulOpposite.op (segLoop m)) N := by
        rw [hN_α]
        refine monoidProd_congr _ _ N fun m hm => ?_
        dsimp [segLoop]; rw [ite_eq_left hm, ite_eq_left hm]
      rw [← hN_α', MulOpposite.unop_op] at h_hom
      rw [h_hom]
      refine monoidProd_congr _ _ N fun m hm => ?_
      dsimp [segLoop]; rw [ite_eq_left hm, ite_eq_left hm]
    have hΨ_eq : MulOpposite.op (Ψ α) = evalPart p t N ht := by
      rw [h_map]
      dsimp [evalPart]
      refine monoidProd_congr _ _ N fun m hm => ?_
      rw [ite_eq_left hm, dite_eq_left hm]
      rcases ht.2.2.2 m hm with hU_sub | hV_sub
      · rw [evalSeg_eq_U _ _ _ _ (Or.inl hU_sub) hU_sub]
        have h_in_U := loop_map_aux conn U hx₀U hconn_U
          (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))
          (fun u => hU_sub (subpath_mem_image p (ht.2.1 (Nat.le_succ m)) u))
        rw [show ((((Homotopic.Quotient.mk (conn (p (t m)))).trans
              (Homotopic.Quotient.mk (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m))))).trans
              (Homotopic.Quotient.mk (conn (p (t (m + 1))))).symm) : Path.Homotopic.Quotient x₀ x₀) =
            ⟦((conn (p (t m))).trans (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))).trans
              (conn (p (t (m + 1)))).symm⟧ from rfl, ← h_in_U]
        have h_app := congr_arg (fun f : FundamentalGroup U u₀ →* G =>
          f (loopU (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))
            (fun u => hU_sub (subpath_mem_image p (ht.2.1 (Nat.le_succ m)) u)))) hΨU
        rw [MonoidHom.comp_apply] at h_app
        exact congrArg MulOpposite.op h_app
      · rw [evalSeg_eq_V _ _ _ _ (Or.inr hV_sub) hV_sub]
        have h_in_V := loop_map_aux conn V hx₀V hconn_V
          (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))
          (fun u => hV_sub (subpath_mem_image p (ht.2.1 (Nat.le_succ m)) u))
        rw [show ((((Homotopic.Quotient.mk (conn (p (t m)))).trans
              (Homotopic.Quotient.mk (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m))))).trans
              (Homotopic.Quotient.mk (conn (p (t (m + 1))))).symm) : Path.Homotopic.Quotient x₀ x₀) =
            ⟦((conn (p (t m))).trans (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))).trans
              (conn (p (t (m + 1)))).symm⟧ from rfl, ← h_in_V]
        have h_app := congr_arg (fun f : FundamentalGroup V v₀ →* G =>
          f (loopV (subpath p (t m) (t (m + 1)) (ht.2.1 (Nat.le_succ m)))
            (fun u => hV_sub (subpath_mem_image p (ht.2.1 (Nat.le_succ m)) u)))) hΨV
        rw [MonoidHom.comp_apply] at h_app
        exact congrArg MulOpposite.op h_app
    exact MulOpposite.op_injective (hΨ_eq.trans hΦ_eq.symm)

end MainTheorem

end SeifertVanKampen
