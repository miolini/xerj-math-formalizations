module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Osterwalder-Schrader Reconstruction Theorem

Formalization of the Hilbert-space reconstruction and contraction semigroup theorem
from Osterwalder-Schrader Euclidean QFT:

1. Given a positive-time test space `V` with Schwinger two-point bilinear form `S` and
   time reflection `Θ : V →ₗ[ℝ] V`, define the reflection-positive bilinear form
   `B(f, g) = S(Θ f, g)` (`B(f, f) ≥ 0`, `B(f, g) = B(g, f)`).
2. Prove Cauchy-Schwarz `(B f g)^2 ≤ B f f * B g g`, deduce that the null space
   `ker B = {f | B f f = 0}` is a submodule, and construct the OS pre-Hilbert quotient
   `OSQuot = V ⧸ ker B` with strictly positive-definite inner product `osInner` and norm
   `osNorm`.
3. For a symmetric time-translation semigroup `T_t` (`t ≥ 0`) satisfying
   `B(T_t f, g) = B(f, T_t g)`, prove that `T_t` descends to `OSQuot` and satisfies the
   iterated Cauchy-Schwarz bound:
   `‖T_t u‖^(2^n) ≤ ‖u‖^(2^n - 1) * ‖T_{2^n t} u‖`.
4. Deduce the exponential growth bound `‖T_t u‖ ≤ exp(C * t) * ‖u‖` and, under a
   polynomial / tempered growth bound `‖T_s u‖ ≤ M * (1 + s)^k` (or uniform bound),
   the **Osterwalder-Schrader contraction semigroup theorem**: `‖T_t u‖ ≤ ‖u‖`.
-/

@[expose] public section

namespace OsterwalderSchrader

open scoped Topology

section ReflectionPositive

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Cauchy-Schwarz inequality** for any symmetric positive-semidefinite bilinear form
`B(f, g) = S(Θ f, g)`. -/
theorem os_cauchy_schwarz
    (S : V → V → ℝ) (Θ : V →ₗ[ℝ] V)
    (hadd : ∀ f₁ f₂ g, S (Θ (f₁ + f₂)) g = S (Θ f₁) g + S (Θ f₂) g)
    (hsmul : ∀ (c : ℝ) f g, S (Θ (c • f)) g = c * S (Θ f) g)
    (hsymm : ∀ f g, S (Θ f) g = S (Θ g) f)
    (hpos : ∀ f, 0 ≤ S (Θ f) f)
    (f g : V) :
    (S (Θ f) g) ^ 2 ≤ S (Θ f) f * S (Θ g) g := by
  let B : V → V → ℝ := fun u v => S (Θ u) v
  have hB_quad : ∀ r : ℝ, 0 ≤ B f f + 2 * r * B f g + r ^ 2 * B g g := by
    intro r
    have h0 := hpos (f + r • g)
    have hexp : B (f + r • g) (f + r • g) = B f f + 2 * r * B f g + r ^ 2 * B g g := by
      dsimp [B]
      rw [hadd f (r • g) (f + r • g), hsmul r g (f + r • g)]
      rw [hsymm f (f + r • g), hadd f (r • g) f, hsmul r g f]
      rw [hsymm g (f + r • g), hadd f (r • g) g, hsmul r g g]
      rw [hsymm g f]
      ring
    linarith
  by_cases hgg : B g g = 0
  · have hfg : B f g = 0 := by
      by_contra hne
      let r : ℝ := -(B f f + 1) / (2 * B f g)
      have hq := hB_quad r
      rw [hgg, mul_zero, add_zero] at hq
      have h2ne : 2 * B f g ≠ 0 := mul_ne_zero two_ne_zero hne
      have heq : B f f + 2 * r * B f g = -1 := by
        dsimp [r]
        field_simp [h2ne]
        ring
      linarith
    simp [B] at hfg hgg ⊢
    rw [hfg, hgg, mul_zero, sq, mul_zero]
  · have hgg_pos : 0 < B g g := lt_of_le_of_ne (hpos g) (Ne.symm hgg)
    have hq := hB_quad (-B f g / B g g)
    have hsimp : B f f + 2 * (-B f g / B g g) * B f g + (-B f g / B g g) ^ 2 * B g g =
        (B f f * B g g - B f g ^ 2) / B g g := by
      field_simp [hgg]
      ring
    rw [hsimp] at hq
    have hnum : 0 ≤ B f f * B g g - B f g ^ 2 := by
      have := mul_nonneg hq hgg_pos.le
      rw [div_mul_cancel₀ _ hgg] at this
      exact this
    linarith

/-- Characterization of the null space: `B f f = 0 ↔ ∀ g, B f g = 0`. -/
lemma mem_osKernel_iff
    (S : V → V → ℝ) (Θ : V →ₗ[ℝ] V)
    (hadd : ∀ f₁ f₂ g, S (Θ (f₁ + f₂)) g = S (Θ f₁) g + S (Θ f₂) g)
    (hsmul : ∀ (c : ℝ) f g, S (Θ (c • f)) g = c * S (Θ f) g)
    (hsymm : ∀ f g, S (Θ f) g = S (Θ g) f)
    (hpos : ∀ f, 0 ≤ S (Θ f) f)
    (f : V) :
    S (Θ f) f = 0 ↔ ∀ g : V, S (Θ f) g = 0 := by
  constructor
  · intro hf g
    have hcs := os_cauchy_schwarz S Θ hadd hsmul hsymm hpos f g
    rw [hf, zero_mul] at hcs
    have hsq0 : (S (Θ f) g) ^ 2 = 0 := le_antisymm hcs (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq0
  · intro hall
    exact hall f

/-- The reflection-positive null space `ker B = {f : V | S (Θ f) f = 0}` as a submodule
of `V`. -/
def osKernel
    (S : V → V → ℝ) (Θ : V →ₗ[ℝ] V)
    (hadd : ∀ f₁ f₂ g, S (Θ (f₁ + f₂)) g = S (Θ f₁) g + S (Θ f₂) g)
    (hsmul : ∀ (c : ℝ) f g, S (Θ (c • f)) g = c * S (Θ f) g)
    (hsymm : ∀ f g, S (Θ f) g = S (Θ g) f)
    (hpos : ∀ f, 0 ≤ S (Θ f) f) : Submodule ℝ V where
  carrier := {f : V | S (Θ f) f = 0}
  zero_mem' := by
    show S (Θ 0) 0 = 0
    have h := hsmul 0 0 0
    rw [zero_smul, zero_mul] at h
    exact h
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    have h1 := (mem_osKernel_iff S Θ hadd hsmul hsymm hpos f₁).mp hf₁
    have h2 := (mem_osKernel_iff S Θ hadd hsmul hsymm hpos f₂).mp hf₂
    show S (Θ (f₁ + f₂)) (f₁ + f₂) = 0
    rw [hadd f₁ f₂ (f₁ + f₂), h1 (f₁ + f₂), h2 (f₁ + f₂), add_zero]
  smul_mem' c {f} hf := by
    have h1 := (mem_osKernel_iff S Θ hadd hsmul hsymm hpos f).mp hf
    show S (Θ (c • f)) (c • f) = 0
    rw [hsmul c f (c • f), h1 (c • f), mul_zero]

/-- The Osterwalder-Schrader quotient space `ℋ = V ⧸ ker B`. -/
abbrev OSQuot
    (V : Type*) [AddCommGroup V] [Module ℝ V]
    (S : V → V → ℝ) (Θ : V →ₗ[ℝ] V)
    (hadd : ∀ f₁ f₂ g, S (Θ (f₁ + f₂)) g = S (Θ f₁) g + S (Θ f₂) g)
    (hsmul : ∀ (c : ℝ) f g, S (Θ (c • f)) g = c * S (Θ f) g)
    (hsymm : ∀ f g, S (Θ f) g = S (Θ g) f)
    (hpos : ∀ f, 0 ≤ S (Θ f) f) : Type _ :=
  V ⧸ osKernel S Θ hadd hsmul hsymm hpos

section QuotientInner

variable (S : V → V → ℝ) (Θ : V →ₗ[ℝ] V)
  (hadd : ∀ f₁ f₂ g, S (Θ (f₁ + f₂)) g = S (Θ f₁) g + S (Θ f₂) g)
  (hsmul : ∀ (c : ℝ) f g, S (Θ (c • f)) g = c * S (Θ f) g)
  (hsymm : ∀ f g, S (Θ f) g = S (Θ g) f)
  (hpos : ∀ f, 0 ≤ S (Θ f) f)

/-- Well-defined inner product on `OSQuot`: `osInner ⟦f⟧ ⟦g⟧ = S (Θ f) g`. -/
def osInner :
    OSQuot V S Θ hadd hsmul hsymm hpos → OSQuot V S Θ hadd hsmul hsymm hpos → ℝ :=
  Quotient.lift₂ (fun f g => S (Θ f) g) fun f₁ g₁ f₂ g₂ hf hg => by
    have hf' : f₁ - f₂ ∈ osKernel S Θ hadd hsmul hsymm hpos := (Submodule.quotientRel_def _).mp hf
    have hg' : g₁ - g₂ ∈ osKernel S Θ hadd hsmul hsymm hpos := (Submodule.quotientRel_def _).mp hg
    have hfk := (mem_osKernel_iff S Θ hadd hsmul hsymm hpos (f₁ - f₂)).mp hf'
    have hgk := (mem_osKernel_iff S Θ hadd hsmul hsymm hpos (g₁ - g₂)).mp hg'
    have hsub1 : S (Θ f₁) g₁ - S (Θ f₂) g₁ = S (Θ (f₁ - f₂)) g₁ := by
      have : f₁ = (f₁ - f₂) + f₂ := (sub_add_cancel f₁ f₂).symm
      conv_lhs => rw [this, hadd (f₁ - f₂) f₂ g₁]
      ring
    have hsub2 : S (Θ f₂) g₁ - S (Θ f₂) g₂ = S (Θ (g₁ - g₂)) f₂ := by
      rw [hsymm f₂ g₁, hsymm f₂ g₂]
      have : g₁ = (g₁ - g₂) + g₂ := (sub_add_cancel g₁ g₂).symm
      conv_lhs => rw [this, hadd (g₁ - g₂) g₂ f₂]
      ring
    rw [hfk g₁] at hsub1
    rw [hgk f₂] at hsub2
    linarith

@[simp]
lemma osInner_mk (f g : V) :
    osInner S Θ hadd hsmul hsymm hpos (Submodule.Quotient.mk f) (Submodule.Quotient.mk g) =
      S (Θ f) g := rfl

lemma osInner_symm (u v : OSQuot V S Θ hadd hsmul hsymm hpos) :
    osInner S Θ hadd hsmul hsymm hpos u v = osInner S Θ hadd hsmul hsymm hpos v u := by
  induction u using Submodule.Quotient.induction_on with | _ f =>
  induction v using Submodule.Quotient.induction_on with | _ g =>
  exact hsymm f g

lemma osInner_self_nonneg (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    0 ≤ osInner S Θ hadd hsmul hsymm hpos u u := by
  induction u using Submodule.Quotient.induction_on with | _ f =>
  exact hpos f

/-- Strict positive-definiteness on the OS quotient: `osInner u u = 0 ↔ u = 0`. -/
theorem osInner_self_eq_zero_iff (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    osInner S Θ hadd hsmul hsymm hpos u u = 0 ↔ u = 0 := by
  induction u using Submodule.Quotient.induction_on with | _ f =>
  rw [osInner_mk, Submodule.Quotient.mk_eq_zero]
  rfl

/-- Hilbert-space norm on `OSQuot`: `osNorm u = √(osInner u u)`. -/
noncomputable def osNorm (u : OSQuot V S Θ hadd hsmul hsymm hpos) : ℝ :=
  Real.sqrt (osInner S Θ hadd hsmul hsymm hpos u u)

lemma osNorm_nonneg (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    0 ≤ osNorm S Θ hadd hsmul hsymm hpos u :=
  Real.sqrt_nonneg _

lemma osNorm_sq (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    (osNorm S Θ hadd hsmul hsymm hpos u) ^ 2 = osInner S Θ hadd hsmul hsymm hpos u u :=
  Real.sq_sqrt (osInner_self_nonneg S Θ hadd hsmul hsymm hpos u)

theorem osNorm_eq_zero_iff (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    osNorm S Θ hadd hsmul hsymm hpos u = 0 ↔ u = 0 := by
  rw [osNorm, Real.sqrt_eq_zero (osInner_self_nonneg S Θ hadd hsmul hsymm hpos u),
    osInner_self_eq_zero_iff]

lemma osInner_le_osNorm_mul (u v : OSQuot V S Θ hadd hsmul hsymm hpos) :
    osInner S Θ hadd hsmul hsymm hpos u v ≤
      osNorm S Θ hadd hsmul hsymm hpos u * osNorm S Θ hadd hsmul hsymm hpos v := by
  induction u using Submodule.Quotient.induction_on with | _ f =>
  induction v using Submodule.Quotient.induction_on with | _ g =>
  calc osInner S Θ hadd hsmul hsymm hpos (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)
      ≤ |S (Θ f) g| := le_abs_self _
    _ = Real.sqrt ((S (Θ f) g) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (S (Θ f) f * S (Θ g) g) :=
        Real.sqrt_le_sqrt (os_cauchy_schwarz S Θ hadd hsmul hsymm hpos f g)
    _ = Real.sqrt (S (Θ f) f) * Real.sqrt (S (Θ g) g) := Real.sqrt_mul (hpos f) _
    _ = osNorm S Θ hadd hsmul hsymm hpos (Submodule.Quotient.mk f) *
          osNorm S Θ hadd hsmul hsymm hpos (Submodule.Quotient.mk g) := rfl

end QuotientInner

end ReflectionPositive

section Semigroup

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
  (S : V → V → ℝ) (Θ : V →ₗ[ℝ] V)
  (hadd : ∀ f₁ f₂ g, S (Θ (f₁ + f₂)) g = S (Θ f₁) g + S (Θ f₂) g)
  (hsmul : ∀ (c : ℝ) f g, S (Θ (c • f)) g = c * S (Θ f) g)
  (hsymm : ∀ f g, S (Θ f) g = S (Θ g) f)
  (hpos : ∀ f, 0 ≤ S (Θ f) f)

/-- Descend a symmetric time-translation operator `T t : V →ₗ[ℝ] V` to the OS quotient
`OSQuot`. -/
def osSemigroupQuot
    (T : ℝ → V →ₗ[ℝ] V)
    (_hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (t : ℝ) (ht : 0 ≤ t) :
    OSQuot V S Θ hadd hsmul hsymm hpos →ₗ[ℝ] OSQuot V S Θ hadd hsmul hsymm hpos :=
  Submodule.mapQ (osKernel S Θ hadd hsmul hsymm hpos)
    (osKernel S Θ hadd hsmul hsymm hpos) (T t) fun f hf => by
    have hfk := (mem_osKernel_iff S Θ hadd hsmul hsymm hpos f).mp hf
    show S (Θ (T t f)) (T t f) = 0
    rw [hT_symm t ht f (T t f), hfk (T t (T t f))]

@[simp]
lemma osSemigroupQuot_mk
    (T : ℝ → V →ₗ[ℝ] V)
    (hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (t : ℝ) (ht : 0 ≤ t) (f : V) :
    osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht
      (Submodule.Quotient.mk f) = Submodule.Quotient.mk (T t f) := rfl

lemma osSemigroupQuot_symm
    (T : ℝ → V →ₗ[ℝ] V)
    (hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (t : ℝ) (ht : 0 ≤ t)
    (u v : OSQuot V S Θ hadd hsmul hsymm hpos) :
    osInner S Θ hadd hsmul hsymm hpos
      (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u) v =
    osInner S Θ hadd hsmul hsymm hpos u
      (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht v) := by
  induction u using Submodule.Quotient.induction_on with | _ f =>
  induction v using Submodule.Quotient.induction_on with | _ g =>
  exact hT_symm t ht f g

lemma osSemigroupQuot_add
    (T : ℝ → V →ₗ[ℝ] V)
    (hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm (s + t) (add_nonneg hs ht) u =
    osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm s hs
      (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u) := by
  induction u using Submodule.Quotient.induction_on with | _ f =>
  simp only [osSemigroupQuot_mk]
  rw [hT_semigroup s t hs ht f]

/-- **Iterated Cauchy-Schwarz inequality** for the OS time-translation semigroup:
`‖T_t u‖^(2^n) ≤ ‖u‖^(2^n - 1) * ‖T_{2^n t} u‖`. -/
theorem os_iterated_cauchy_schwarz
    (T : ℝ → V →ₗ[ℝ] V)
    (hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (t : ℝ) (ht : 0 ≤ t) (u : OSQuot V S Θ hadd hsmul hsymm hpos) :
    ∀ n : ℕ,
      (osNorm S Θ hadd hsmul hsymm hpos
        (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u)) ^ (2 ^ n) ≤
      (osNorm S Θ hadd hsmul hsymm hpos u) ^ (2 ^ n - 1) *
        osNorm S Θ hadd hsmul hsymm hpos
          (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm
            ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht) u) := by
  let N := osNorm S Θ hadd hsmul hsymm hpos
  let Q := osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm
  have hQ_congr : ∀ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b), a = b → Q a ha u = Q b hb u := by
    rintro a b ha hb rfl; rfl
  have hstep : ∀ (s : ℝ) (hs : 0 ≤ s),
      (N (Q s hs u)) ^ 2 ≤ N u * N (Q (2 * s) (mul_nonneg zero_le_two hs) u) := by
    intro s hs
    calc (N (Q s hs u)) ^ 2
        = osInner S Θ hadd hsmul hsymm hpos (Q s hs u) (Q s hs u) := osNorm_sq _ _ _ _ _ _ _
      _ = osInner S Θ hadd hsmul hsymm hpos u (Q s hs (Q s hs u)) :=
          osSemigroupQuot_symm S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm s hs u (Q s hs u)
      _ = osInner S Θ hadd hsmul hsymm hpos u (Q (s + s) (add_nonneg hs hs) u) := by
          rw [← osSemigroupQuot_add]
      _ = osInner S Θ hadd hsmul hsymm hpos u (Q (2 * s) (mul_nonneg zero_le_two hs) u) := by
          rw [hQ_congr (add_nonneg hs hs) (mul_nonneg zero_le_two hs) (by ring)]
      _ ≤ N u * N (Q (2 * s) (mul_nonneg zero_le_two hs) u) :=
          osInner_le_osNorm_mul _ _ _ _ _ _ _ _
  intro n
  induction n with
  | zero =>
    have h0 : (2 ^ 0 : ℝ) * t = t := by simp
    have hq0 : Q ((2 ^ 0 : ℝ) * t) (mul_nonneg (by positivity) ht) u = Q t ht u :=
      hQ_congr (mul_nonneg (by positivity) ht) ht h0
    rw [hq0]
    simp only [pow_zero, pow_one, Nat.sub_self, one_mul]
    exact le_rfl
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n * 2 := by ring
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hsq_ih : (N (Q t ht u) ^ (2 ^ n)) ^ 2 ≤
        (N u ^ (2 ^ n - 1) * N (Q ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht) u)) ^ 2 := by
      exact pow_le_pow_left₀ (pow_nonneg (osNorm_nonneg _ _ _ _ _ _ _) _) ih 2
    have hstep_n := hstep ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht)
    have h2n1 : 2 * ((2 ^ n : ℝ) * t) = (2 ^ (n + 1) : ℝ) * t := by ring
    have h_eq_pow : (N u ^ (2 ^ n - 1)) ^ 2 * N u = N u ^ (2 ^ (n + 1) - 1) := by
      rw [← pow_mul, ← pow_succ]
      congr 1
      omega
    calc (N (Q t ht u)) ^ (2 ^ (n + 1))
        = ((N (Q t ht u)) ^ (2 ^ n)) ^ 2 := by rw [← pow_mul, hpow]
      _ ≤ (N u ^ (2 ^ n - 1) * N (Q ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht) u)) ^ 2 :=
          hsq_ih
      _ = (N u ^ (2 ^ n - 1)) ^ 2 * (N (Q ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht) u)) ^ 2 := by
          ring
      _ ≤ (N u ^ (2 ^ n - 1)) ^ 2 * (N u * N (Q (2 * ((2 ^ n : ℝ) * t))
            (mul_nonneg zero_le_two (mul_nonneg (by positivity) ht)) u)) := by
          exact mul_le_mul_of_nonneg_left hstep_n (sq_nonneg _)
      _ = ((N u ^ (2 ^ n - 1)) ^ 2 * N u) *
            N (Q ((2 ^ (n + 1) : ℝ) * t) (mul_nonneg (by positivity) ht) u) := by
          simp only [h2n1]; ring
      _ = N u ^ (2 ^ (n + 1) - 1) *
            N (Q ((2 ^ (n + 1) : ℝ) * t) (mul_nonneg (by positivity) ht) u) := by
          rw [h_eq_pow]

/-- **Osterwalder-Schrader Exponential Bound**:
if the semigroup has an exponential growth bound `‖T_s u‖ ≤ M * exp (C * s)`, then
iterated Cauchy-Schwarz upgrades it to `‖T_t u‖ ≤ exp (C * t) * ‖u‖` (with prefactor `1`). -/
theorem os_semigroup_exp_bound
    (T : ℝ → V →ₗ[ℝ] V)
    (hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (u : OSQuot V S Θ hadd hsmul hsymm hpos)
    (M C : ℝ)
    (hbound : ∀ (s : ℝ) (hs : 0 ≤ s),
      osNorm S Θ hadd hsmul hsymm hpos
        (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm s hs u) ≤
        M * Real.exp (C * s))
    (t : ℝ) (ht : 0 ≤ t) :
    osNorm S Θ hadd hsmul hsymm hpos
      (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u) ≤
      Real.exp (C * t) * osNorm S Θ hadd hsmul hsymm hpos u := by
  let N := osNorm S Θ hadd hsmul hsymm hpos
  let Q := osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm
  by_cases hu0 : N u = 0
  · have hu_zero : u = 0 := (osNorm_eq_zero_iff S Θ hadd hsmul hsymm hpos u).mp hu0
    rw [hu_zero, map_zero, (osNorm_eq_zero_iff S Θ hadd hsmul hsymm hpos 0).mpr rfl]
    positivity
  · by_contra hgt
    push Not at hgt
    have hu_pos : 0 < N u := lt_of_le_of_ne (osNorm_nonneg _ _ _ _ _ _ _) (Ne.symm hu0)
    have hexp_pos : 0 < Real.exp (C * t) := Real.exp_pos _
    let r : ℝ := N (Q t ht u) / (Real.exp (C * t) * N u)
    have hr_gt : 1 < r := (one_lt_div (mul_pos hexp_pos hu_pos)).mpr hgt
    have hlim : Filter.Tendsto (fun n : ℕ => r ^ (2 ^ n)) Filter.atTop Filter.atTop := by
      refine (tendsto_pow_atTop_atTop_of_one_lt hr_gt).comp ?_
      exact Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => le_trans hn Nat.lt_two_pow_self.le⟩
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp hlim (M / N u + 1)).exists
    have hiter := os_iterated_cauchy_schwarz S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u n
    have hbn := hbound ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht)
    have hexp_pow : Real.exp (C * ((2 ^ n : ℝ) * t)) = (Real.exp (C * t)) ^ (2 ^ n) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [hexp_pow] at hbn
    have hpow_ge : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hnu_pow : N u ^ (2 ^ n) = N u ^ (2 ^ n - 1) * N u := by
      rw [← pow_succ, Nat.sub_add_cancel hpow_ge]
    have hle1 : N (Q t ht u) ^ (2 ^ n) ≤ N u ^ (2 ^ n - 1) * (M * Real.exp (C * t) ^ (2 ^ n)) :=
      hiter.trans (mul_le_mul_of_nonneg_left hbn (pow_nonneg hu_pos.le _))
    have hden_pos : 0 < (Real.exp (C * t) * N u) ^ (2 ^ n) :=
      pow_pos (mul_pos hexp_pos hu_pos) _
    have hr_le : r ^ (2 ^ n) ≤ M / N u := by
      dsimp [r]
      rw [div_pow, div_le_iff₀ hden_pos]
      calc N (Q t ht u) ^ (2 ^ n)
          ≤ N u ^ (2 ^ n - 1) * (M * Real.exp (C * t) ^ (2 ^ n)) := hle1
        _ = (M / N u) * (Real.exp (C * t) * N u) ^ (2 ^ n) := by
            rw [mul_pow, hnu_pow]
            field_simp [hu0]
    linarith

/-- **Osterwalder-Schrader Contraction Semigroup Theorem**:
under a polynomial / tempered growth bound `‖T_s u‖ ≤ M * (1 + s) ^ k` for `s ≥ 0`,
`T_t` is a contraction on the OS Hilbert space: `‖T_t u‖ ≤ ‖u‖` for all `t ≥ 0`. -/
theorem os_semigroup_contraction
    (T : ℝ → V →ₗ[ℝ] V)
    (hT_semigroup : ∀ s t, 0 ≤ s → 0 ≤ t → ∀ f, T (s + t) f = T s (T t f))
    (hT_symm : ∀ t, 0 ≤ t → ∀ f g, S (Θ (T t f)) g = S (Θ f) (T t g))
    (u : OSQuot V S Θ hadd hsmul hsymm hpos)
    (M : ℝ) (k : ℕ)
    (hbound : ∀ (s : ℝ) (hs : 0 ≤ s),
      osNorm S Θ hadd hsmul hsymm hpos
        (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm s hs u) ≤
        M * (1 + s) ^ k)
    (t : ℝ) (ht : 0 ≤ t) :
    osNorm S Θ hadd hsmul hsymm hpos
      (osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u) ≤
      osNorm S Θ hadd hsmul hsymm hpos u := by
  let N := osNorm S Θ hadd hsmul hsymm hpos
  let Q := osSemigroupQuot S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm
  by_cases hu0 : N u = 0
  · have hu_zero : u = 0 := (osNorm_eq_zero_iff S Θ hadd hsmul hsymm hpos u).mp hu0
    rw [hu_zero, map_zero]
  · by_contra hgt
    push Not at hgt
    have hu_pos : 0 < N u := lt_of_le_of_ne (osNorm_nonneg _ _ _ _ _ _ _) (Ne.symm hu0)
    let r : ℝ := N (Q t ht u) / N u
    have hr_gt : 1 < r := (one_lt_div hu_pos).mpr hgt
    have hlim0 : Filter.Tendsto (fun m : ℕ => ((m : ℝ) ^ k) / r ^ m) Filter.atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt k hr_gt
    -- Since `(1 + m * t)^k ≤ (1 + t)^k * m^k` for `m ≥ 1`, `(1 + m*t)^k / r^m → 0`
    have hM_nonneg : 0 ≤ M := by
      have h0 := hbound 0 le_rfl
      have hn0 : 0 ≤ N (Q 0 le_rfl u) := osNorm_nonneg _ _ _ _ _ _ _
      simp only [add_zero, one_pow, mul_one] at h0
      exact hn0.trans h0
    let K : ℝ := (M / N u) * (1 + t) ^ k
    have hpos_eps : 0 < 1 / (K + 1) := by positivity
    rw [Metric.tendsto_atTop] at hlim0
    obtain ⟨m₀, hm₀⟩ := hlim0 (1 / (K + 1)) hpos_eps
    -- Pick `n` with `m₀ + 1 ≤ 2 ^ n`
    obtain ⟨n, hn_ge⟩ : ∃ n : ℕ, m₀ + 1 ≤ 2 ^ n :=
      ⟨m₀ + 1, Nat.lt_two_pow_self.le⟩
    let m : ℕ := 2 ^ n
    have hm_ge1 : 1 ≤ m := Nat.one_le_pow n 2 (by norm_num)
    have hm_ge_m0 : m₀ ≤ m := by omega
    have hdist := hm₀ m hm_ge_m0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg m) k)
      (pow_nonneg (by linarith) m))] at hdist
    have hiter := os_iterated_cauchy_schwarz S Θ hadd hsmul hsymm hpos T hT_semigroup hT_symm t ht u n
    have hbn := hbound ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht)
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge1
    have h1mt : 1 + (2 ^ n : ℝ) * t ≤ (1 + t) * (m : ℝ) := by
      have hm_cast : (m : ℝ) = (2 ^ n : ℝ) := by push_cast [m]; rfl
      rw [hm_cast] at hm_real ⊢
      nlinarith
    have hbn' : N (Q ((2 ^ n : ℝ) * t) (mul_nonneg (by positivity) ht) u) ≤
        M * ((1 + t) ^ k * (m : ℝ) ^ k) := by
      refine hbn.trans (mul_le_mul_of_nonneg_left ?_ hM_nonneg)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h1mt k
    have hnu_pow : N u ^ m = N u ^ (m - 1) * N u := by
      rw [← pow_succ, Nat.sub_add_cancel hm_ge1]
    have hr_le : r ^ m ≤ K * (m : ℝ) ^ k := by
      dsimp [r, K]
      rw [div_pow, div_le_iff₀ (pow_pos hu_pos _)]
      calc N (Q t ht u) ^ m
          ≤ N u ^ (m - 1) * (M * ((1 + t) ^ k * (m : ℝ) ^ k)) :=
            hiter.trans (mul_le_mul_of_nonneg_left hbn' (pow_nonneg hu_pos.le _))
        _ = (M / N u * (1 + t) ^ k * (m : ℝ) ^ k) * N u ^ m := by
            rw [hnu_pow]
            field_simp [hu0]
    have hr_pow_pos : 0 < r ^ m := pow_pos (by linarith) m
    have hdiv : 1 ≤ K * ((m : ℝ) ^ k / r ^ m) := by
      have := div_le_div_of_nonneg_right hr_le hr_pow_pos.le
      rw [div_self hr_pow_pos.ne', mul_div_assoc] at this
      exact this
    have hK_nonneg : 0 ≤ K := by positivity
    have hlt1 : K * ((m : ℝ) ^ k / r ^ m) < 1 := by
      calc K * ((m : ℝ) ^ k / r ^ m)
          ≤ K * (1 / (K + 1)) := mul_le_mul_of_nonneg_left hdist.le hK_nonneg
        _ < 1 := by
            rw [mul_one_div, div_lt_one (by linarith)]
            linarith
    linarith

end Semigroup

end OsterwalderSchrader

end
