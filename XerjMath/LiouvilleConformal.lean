module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Matrix.Basic

/-!
# Liouville's Theorem on Conformal Mappings (`n ≥ 3`)

This file formalizes **Liouville's theorem** on conformal mappings in dimension `n ≥ 3`:
1. **Conformal Killing PDE (`n ≥ 3`)**:
   If `X : (Fin n → ℝ) → (Fin n → ℝ)` is `C³` (`ContDiff ℝ 3 X`) and `φ : (Fin n → ℝ) → ℝ` is `C²`
   (`ContDiff ℝ 2 φ`) satisfying the conformal Killing equation
   `∂_i X_j(x) + ∂_j X_i(x) = 2 φ(x) δ_{ij}`, then:
   - `liouville_hessian_phi_eq_zero`: `∂_k ∂_l φ(x) = 0` everywhere (so `φ` is affine),
   - `liouville_third_deriv_eq_zero`: `∂_l ∂_j ∂_k X_i(x) = 0` everywhere,
   - `liouville_conformal_killing_form`: `X` takes the exact Möbius-generator form
     `X(x) = a + A *ᵥ x + lam • x + 2 * (dot b x) • x - (dot x x) • b`
     with skew-symmetric `A` (`Aᵀ = -A`).
2. **Inversion conformality (`invRn_conformal`)**:
   For `x ≠ 0`, the sphere inversion `invRn x = (dot x x)⁻¹ • x` is differentiable at `x`
   and its Fréchet derivative preserves inner products up to the positive conformal factor
   `(dot x x)⁻²`: `dot (fderiv ℝ invRn x u) (fderiv ℝ invRn x v) = (dot x x)⁻² * dot u v`.
-/

public section

namespace LiouvilleConformal

open MeasureTheory Set

section Helpers

/-- Standard Euclidean dot product on `Fin n → ℝ`. -/
def dot {n : ℕ} (x y : Fin n → ℝ) : ℝ := ∑ i : Fin n, x i * y i

/-- Directional partial derivative `∂_i f(x) = D f(x)(e_i)`. -/
noncomputable def pderiv {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i : Fin n) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  fderiv ℝ f x (Pi.single i 1)

lemma pderiv_add {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y + g y) x = pderiv i f x + pderiv i g x := by
  dsimp only [pderiv]
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x at h
  rw [h]
  rfl

lemma pderiv_sub {n : ℕ} (i : Fin n) {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv i (fun y => f y - g y) x = pderiv i f x - pderiv i g x := by
  dsimp only [pderiv]
  have h := (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (fun y => f y - g y) x = fderiv ℝ f x - fderiv ℝ g x at h
  rw [h]
  rfl

lemma pderiv_const_mul {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => c * f y) x = c * pderiv i f x := by
  dsimp only [pderiv]
  have h := (hf.hasFDerivAt.const_mul c).fderiv
  change fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x at h
  rw [h]
  simp [smul_eq_mul]

lemma pderiv_mul_const {n : ℕ} (i : Fin n) (c : ℝ) {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pderiv i (fun y => f y * c) x = pderiv i f x * c := by
  dsimp only [pderiv]
  have h := (hf.hasFDerivAt.mul_const c).fderiv
  change fderiv ℝ (fun y => f y * c) x = c • fderiv ℝ f x at h
  rw [h]
  simp [smul_eq_mul, mul_comm]

lemma pderiv_comm {n : ℕ} (i j : Fin n) {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (x : Fin n → ℝ) :
    pderiv i (pderiv j f) x = pderiv j (pderiv i f) x := by
  have h_diff : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h_symm := ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq
    (Pi.single i 1) (Pi.single j 1)
  have hi_eq : pderiv j f = (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))) ∘ fderiv ℝ f := rfl
  have hj_eq : pderiv i f = (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f := rfl
  have hi : fderiv ℝ (pderiv j f) x =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hi_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
      (h_diff x).hasFDerivAt).fderiv
  have hj : fderiv ℝ (pderiv i f) x =
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f) x) := by
    rw [hj_eq]
    exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp x
      (h_diff x).hasFDerivAt).fderiv
  dsimp only [pderiv]
  rw [hi, hj]
  simpa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using h_symm

lemma contDiff_pderiv {n : ℕ} {m : ℕ} (i : Fin n) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ (m + 1) f) : ContDiff ℝ m (pderiv i f) := by
  have h1 : ContDiff ℝ m (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff).comp h1

lemma contDiff_coord {n : ℕ} {m : ℕ∞} (i : Fin n) {X : (Fin n → ℝ) → (Fin n → ℝ)}
    (hX : ContDiff ℝ m X) : ContDiff ℝ m (fun y => X y i) := by
  simpa [Function.comp_def] using ((ContinuousLinearMap.proj (R := ℝ) i).contDiff).comp hX

end Helpers

section ConformalKilling

/-- **Second-derivative formula for a conformal Killing vector field**:
If `∂_i X_j + ∂_j X_i = 2 φ δ_{ij}`, then
`∂_j ∂_k X_i = ∂_k φ δ_{ij} + ∂_j φ δ_{ik} - ∂_i φ δ_{jk}`. -/
theorem conformal_killing_snd_pderiv {n : ℕ}
    {X : (Fin n → ℝ) → (Fin n → ℝ)} (hX : ContDiff ℝ 2 X)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (h_ck : ∀ x i j, pderiv i (fun y => X y j) x + pderiv j (fun y => X y i) x =
      2 * φ x * (if i = j then 1 else 0))
    (x : Fin n → ℝ) (i j k : Fin n) :
    pderiv j (pderiv k (fun y => X y i)) x =
      pderiv k φ x * (if i = j then 1 else 0) +
      pderiv j φ x * (if i = k then 1 else 0) -
      pderiv i φ x * (if j = k then 1 else 0) := by
  have hX_c1 : ∀ a b, DifferentiableAt ℝ (pderiv a (fun y => X y b)) x := fun a b =>
    (contDiff_pderiv a (contDiff_coord b hX)).differentiable one_ne_zero x
  have hφ_d : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero) x
  have h_eq : ∀ a b c : Fin n,
      pderiv c (pderiv a (fun y => X y b)) x + pderiv c (pderiv b (fun y => X y a)) x =
        2 * pderiv c φ x * (if a = b then 1 else 0) := by
    intro a b c
    have h1 : pderiv c (fun y => pderiv a (fun z => X z b) y + pderiv b (fun z => X z a) y) x =
        pderiv c (fun y => 2 * φ y * (if a = b then 1 else 0)) x := by
      congr 1; ext y; exact h_ck y a b
    rw [pderiv_add c (hX_c1 a b) (hX_c1 b a),
      pderiv_mul_const c _ (by fun_prop), pderiv_const_mul c 2 hφ_d] at h1
    exact h1
  have eq1 := h_eq i j k
  have eq2 := h_eq j k i
  have eq3 := h_eq k i j
  have hs1 : pderiv k (pderiv i (fun y => X y j)) x = pderiv i (pderiv k (fun y => X y j)) x :=
    pderiv_comm k i (contDiff_coord j hX) x
  have hs2 : pderiv j (pderiv i (fun y => X y k)) x = pderiv i (pderiv j (fun y => X y k)) x :=
    pderiv_comm j i (contDiff_coord k hX) x
  have hs3 : pderiv k (pderiv j (fun y => X y i)) x = pderiv j (pderiv k (fun y => X y i)) x :=
    pderiv_comm k j (contDiff_coord i hX) x
  have h_delta1 : (if j = k then (1 : ℝ) else 0) = (if j = k then 1 else 0) := rfl
  have h_delta2 : (if k = i then (1 : ℝ) else 0) = (if i = k then 1 else 0) := by
    simp only [eq_comm]
  rw [h_delta2] at eq3
  linarith

/-- **Liouville's Theorem (Affine Conformal Factor for `n ≥ 3`)**:
If `n ≥ 3`, `X` is `C³`, `φ` is `C²`, and `∂_i X_j + ∂_j X_i = 2 φ δ_{ij}`, then
`∂_l ∂_k φ = 0` everywhere on `Fin n → ℝ`. -/
theorem liouville_hessian_phi_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {X : (Fin n → ℝ) → (Fin n → ℝ)} (hX : ContDiff ℝ 3 X)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h_ck : ∀ x i j, pderiv i (fun y => X y j) x + pderiv j (fun y => X y i) x =
      2 * φ x * (if i = j then 1 else 0))
    (x : Fin n → ℝ) (k l : Fin n) :
    pderiv l (pderiv k φ) x = 0 := by
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ_c1 : ∀ a, DifferentiableAt ℝ (pderiv a φ) x := fun a =>
    (contDiff_pderiv a hφ).differentiable one_ne_zero x
  have h_third : ∀ i j a b : Fin n,
      pderiv b (pderiv j (pderiv a (fun y => X y i))) x =
        pderiv b (pderiv a φ) x * (if i = j then 1 else 0) +
        pderiv b (pderiv j φ) x * (if i = a then 1 else 0) -
        pderiv b (pderiv i φ) x * (if j = a then 1 else 0) := by
    intro i j a b
    have h_eq : pderiv b (pderiv j (pderiv a (fun y => X y i))) x =
        pderiv b (fun y =>
          pderiv a φ y * (if i = j then 1 else 0) +
          pderiv j φ y * (if i = a then 1 else 0) -
          pderiv i φ y * (if j = a then 1 else 0)) x := by
      congr 1; ext y; exact conformal_killing_snd_pderiv hX2 hφ1 h_ck y i j a
    rw [h_eq, pderiv_sub b (by fun_prop) (by fun_prop),
      pderiv_add b (by fun_prop) (by fun_prop),
      pderiv_mul_const b _ (hφ_c1 a), pderiv_mul_const b _ (hφ_c1 j),
      pderiv_mul_const b _ (hφ_c1 i)]
  have h_symm : ∀ i j a b : Fin n,
      pderiv b (pderiv a φ) x * (if i = j then 1 else 0) +
      pderiv b (pderiv j φ) x * (if i = a then 1 else 0) -
      pderiv b (pderiv i φ) x * (if j = a then 1 else 0) =
      pderiv j (pderiv a φ) x * (if i = b then 1 else 0) +
      pderiv j (pderiv b φ) x * (if i = a then 1 else 0) -
      pderiv j (pderiv i φ) x * (if b = a then 1 else 0) := by
    intro i j a b
    rw [← h_third i j a b, ← h_third i b a j]
    exact pderiv_comm b j (contDiff_pderiv a (contDiff_coord i hX)) x
  have h_diag_sum : ∀ i a : Fin n, i ≠ a →
      pderiv i (pderiv i φ) x + pderiv a (pderiv a φ) x = 0 := by
    intro i a hia
    have h := h_symm i i a a
    simp only [↓reduceIte, hia, mul_one, mul_zero, add_zero, sub_zero, zero_sub] at h
    linarith
  have h_diag_zero : ∀ i : Fin n, pderiv i (pderiv i φ) x = 0 := by
    intro i
    have h_pair : ∃ a b : Fin n, i ≠ a ∧ i ≠ b ∧ a ≠ b := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
        · intro heq; rw [hi0] at heq; exact absurd (congr_arg Fin.val heq) (by simp)
        · intro heq; rw [hi0] at heq; exact absurd (congr_arg Fin.val heq) (by simp)
        · intro heq; exact absurd (congr_arg Fin.val heq) (by simp)
      · by_cases hi1 : i = ⟨1, by omega⟩
        · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
          · intro heq; rw [hi1] at heq; exact absurd (congr_arg Fin.val heq) (by simp)
          · intro heq; rw [hi1] at heq; exact absurd (congr_arg Fin.val heq) (by simp)
          · intro heq; exact absurd (congr_arg Fin.val heq) (by simp)
        · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
          · intro heq; exact hi0 heq
          · intro heq; exact hi1 heq
          · intro heq; exact absurd (congr_arg Fin.val heq) (by simp)
    obtain ⟨a, b, hia, hib, hab⟩ := h_pair
    have h1 := h_diag_sum i a hia
    have h2 := h_diag_sum i b hib
    have h3 := h_diag_sum a b hab
    linarith
  by_cases hkl : k = l
  · subst hkl; exact h_diag_zero k
  · -- Pick `i : Fin n` distinct from both `k` and `l` (since `n ≥ 3`):
    have h_exists_third : ∃ i : Fin n, i ≠ k ∧ i ≠ l := by
      by_contra h_none
      push Not at h_none
      have h_sub : (Finset.univ : Finset (Fin n)) ⊆ {k, l} := by
        intro i _
        rw [Finset.mem_insert, Finset.mem_singleton]
        by_cases hik : i = k
        · exact Or.inl hik
        · exact Or.inr (h_none i hik)
      have h_card := Finset.card_le_card h_sub
      have h_le2 : ({k, l} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_univ, Fintype.card_fin] at h_card
      omega
    obtain ⟨i, hik, hil⟩ := h_exists_third
    have h := h_symm i i k l
    simp only [↓reduceIte, hik, hil, Ne.symm hkl, mul_one, mul_zero, add_zero, sub_zero,
      h_diag_zero i] at h
    exact h

/-- **Liouville's Theorem (Vanishing Third Derivatives for `n ≥ 3`)**:
Under the hypotheses of `liouville_hessian_phi_eq_zero`, all third partial derivatives of `X`
vanish identically: `∂_l ∂_j ∂_k X_i(x) = 0`. -/
theorem liouville_third_deriv_eq_zero {n : ℕ} (hn : 3 ≤ n)
    {X : (Fin n → ℝ) → (Fin n → ℝ)} (hX : ContDiff ℝ 3 X)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h_ck : ∀ x i j, pderiv i (fun y => X y j) x + pderiv j (fun y => X y i) x =
      2 * φ x * (if i = j then 1 else 0))
    (x : Fin n → ℝ) (i j k l : Fin n) :
    pderiv l (pderiv j (pderiv k (fun y => X y i))) x = 0 := by
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hφ_c1 : ∀ a, DifferentiableAt ℝ (pderiv a φ) x := fun a =>
    (contDiff_pderiv a hφ).differentiable one_ne_zero x
  have h_eq : pderiv l (pderiv j (pderiv k (fun y => X y i))) x =
      pderiv l (fun y =>
        pderiv k φ y * (if i = j then 1 else 0) +
        pderiv j φ y * (if i = k then 1 else 0) -
        pderiv i φ y * (if j = k then 1 else 0)) x := by
    congr 1; ext y; exact conformal_killing_snd_pderiv hX2 hφ1 h_ck y i j k
  rw [h_eq, pderiv_sub l (by fun_prop) (by fun_prop),
    pderiv_add l (by fun_prop) (by fun_prop),
    pderiv_mul_const l _ (hφ_c1 k), pderiv_mul_const l _ (hφ_c1 j),
    pderiv_mul_const l _ (hφ_c1 i),
    liouville_hessian_phi_eq_zero hn hX hφ h_ck x k l,
    liouville_hessian_phi_eq_zero hn hX hφ h_ck x j l,
    liouville_hessian_phi_eq_zero hn hX hφ h_ck x i l]
  ring

private lemma radial_ftc {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ContDiff ℝ 1 f) (x : Fin n → ℝ) :
    f x - f 0 = ∫ t in (0 : ℝ)..1, ∑ k : Fin n, x k * pderiv k f (t • x) := by
  have h_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (s • x))
      (∑ k : Fin n, x k * pderiv k f (t • x)) t := by
    intro t
    have h_line : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    have h_comp := (hf.differentiable one_ne_zero (t • x)).hasFDerivAt.comp_hasDerivAt t h_line
    have hx_sum : x = ∑ k : Fin n, x k • (Pi.single k (1 : ℝ) : Fin n → ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    have h_rhs : fderiv ℝ f (t • x) x = ∑ k : Fin n, x k * pderiv k f (t • x) := by
      conv_lhs => arg 2; rw [hx_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      rfl
    rw [← h_rhs]
    exact h_comp
  have h_cont : Continuous (fun t : ℝ => ∑ k : Fin n, x k * pderiv k f (t • x)) := by
    have h_each : ∀ k : Fin n, Continuous (fun t : ℝ => x k * pderiv k f (t • x)) := fun k =>
      continuous_const.mul ((contDiff_pderiv k hf).continuous.comp (continuous_id.smul continuous_const))
    fun_prop
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => h_deriv t) (h_cont.intervalIntegrable 0 1)
  simpa using h_ftc.symm

/-- **Liouville's Theorem (Möbius-Generator Form for Conformal Killing Fields, `n ≥ 3`)**:
Every `C³` conformal Killing vector field `X : (Fin n → ℝ) → (Fin n → ℝ)` (`n ≥ 3`) with `C²`
conformal factor `φ` takes the exact Möbius-generator form
`X(x) = a + A *ᵥ x + lam • x + 2 * (dot b x) • x - (dot x x) • b`
for some `a b : Fin n → ℝ`, `lam : ℝ`, and skew-symmetric matrix `A` (`Aᵀ = -A`). -/
theorem liouville_conformal_killing_form {n : ℕ} (hn : 3 ≤ n)
    {X : (Fin n → ℝ) → (Fin n → ℝ)} (hX : ContDiff ℝ 3 X)
    {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h_ck : ∀ x i j, pderiv i (fun y => X y j) x + pderiv j (fun y => X y i) x =
      2 * φ x * (if i = j then 1 else 0)) :
    ∃ (a b : Fin n → ℝ) (lam : ℝ) (A : Matrix (Fin n) (Fin n) ℝ),
      A.transpose = -A ∧ ∀ x : Fin n → ℝ,
        X x = a + A.mulVec x + lam • x + (2 * dot b x) • x - (dot x x) • b := by
  have hX2 : ContDiff ℝ 2 X := hX.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let a : Fin n → ℝ := X 0
  let lam : ℝ := φ 0
  let b : Fin n → ℝ := fun i => (1 / 2 : ℝ) * pderiv i φ 0
  let A : Matrix (Fin n) (Fin n) ℝ := fun i k =>
    pderiv k (fun y => X y i) 0 - lam * (if i = k then 1 else 0)
  have hA_skew : A.transpose = -A := by
    ext i k
    dsimp only [Matrix.transpose_apply, Matrix.neg_apply]
    dsimp only [A]
    have h0 := h_ck 0 i k
    have h_delta : (if k = i then (1 : ℝ) else 0) = (if i = k then 1 else 0) := by
      simp only [eq_comm]
    rw [h_delta]
    dsimp only [lam]
    linarith
  have hpderiv_phi_const : ∀ k y, pderiv k φ y = 2 * b k := by
    intro k y
    have h_ftc := radial_ftc (contDiff_pderiv k hφ) y
    have h_zero : ∀ t : ℝ, ∑ l : Fin n, y l * pderiv l (pderiv k φ) (t • y) = 0 := fun t =>
      Finset.sum_eq_zero fun l _ => by
        rw [liouville_hessian_phi_eq_zero hn hX hφ h_ck (t • y) k l, mul_zero]
    simp_rw [h_zero, intervalIntegral.integral_zero] at h_ftc
    dsimp only [b]
    linarith
  have hpderiv_X_form : ∀ i k y,
      pderiv k (fun z => X z i) y =
        A i k + lam * (if i = k then 1 else 0) +
        2 * b k * y i + (2 * dot b y) * (if i = k then 1 else 0) - 2 * b i * y k := by
    intro i k y
    have h_ftc := radial_ftc (contDiff_pderiv k (contDiff_coord i hX2)) y
    have h_snd : ∀ t : ℝ, ∑ j : Fin n, y j * pderiv j (pderiv k (fun z => X z i)) (t • y) =
        2 * b k * y i + (2 * dot b y) * (if i = k then 1 else 0) - 2 * b i * y k := by
      intro t
      have h_each : ∀ j : Fin n,
          y j * pderiv j (pderiv k (fun z => X z i)) (t • y) =
            2 * b k * y j * (if i = j then 1 else 0) +
            2 * b j * y j * (if i = k then 1 else 0) -
            2 * b i * y j * (if j = k then 1 else 0) := by
        intro j
        rw [conformal_killing_snd_pderiv hX2 hφ1 h_ck (t • y) i j k,
          hpderiv_phi_const k, hpderiv_phi_const j, hpderiv_phi_const i]
        ring
      simp_rw [h_each, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : (∑ j : Fin n, 2 * b k * y j * (if i = j then 1 else 0)) = 2 * b k * y i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro h_abs; exact absurd (Finset.mem_univ i) h_abs
      have h2 : (∑ j : Fin n, 2 * b j * y j * (if i = k then 1 else 0)) =
          (2 * dot b y) * (if i = k then 1 else 0) := by
        dsimp only [dot]
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have h3 : (∑ j : Fin n, 2 * b i * y j * (if j = k then 1 else 0)) = 2 * b i * y k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [hjk]
        · intro h_abs; exact absurd (Finset.mem_univ k) h_abs
      rw [h1, h2, h3]
    simp_rw [h_snd, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at h_ftc
    dsimp only [A]
    linarith
  refine ⟨a, b, lam, A, hA_skew, fun x => ?_⟩
  ext i
  have h_ftc := radial_ftc (contDiff_coord i (hX2.of_le (by norm_num))) x
  have h_integrand : ∀ t : ℝ,
      ∑ k : Fin n, x k * pderiv k (fun z => X z i) (t • x) =
        (∑ k : Fin n, A i k * x k + lam * x i) +
        t * (2 * (2 * dot b x) * x i - 2 * dot x x * b i) := by
    intro t
    have h_each : ∀ k : Fin n,
        x k * pderiv k (fun z => X z i) (t • x) =
          (A i k * x k + lam * x k * (if i = k then 1 else 0)) +
          t * (2 * b k * x k * x i + 2 * dot b x * x k * (if i = k then 1 else 0) -
            2 * b i * x k * x k) := by
      intro k
      rw [hpderiv_X_form i k (t • x)]
      have h_dot : dot b (t • x) = t * dot b x := by
        dsimp only [dot]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [h_dot]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp_rw [h_each, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    have h_lam : (∑ k : Fin n, lam * x k * (if i = k then 1 else 0)) = lam * x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h_abs; exact absurd (Finset.mem_univ i) h_abs
    have h_b1 : (∑ k : Fin n, 2 * b k * x k * x i) = 2 * dot b x * x i := by
      dsimp only [dot]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have h_b2 : (∑ k : Fin n, 2 * dot b x * x k * (if i = k then 1 else 0)) = 2 * dot b x * x i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki.symm]
      · intro h_abs; exact absurd (Finset.mem_univ i) h_abs
    have h_b3 : (∑ k : Fin n, 2 * b i * x k * x k) = 2 * dot x x * b i := by
      dsimp only [dot]; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h_lam, h_b1, h_b2, h_b3]
    ring
  simp_rw [h_integrand] at h_ftc
  have h_int_lin : (∫ t in (0 : ℝ)..1,
      ((∑ k : Fin n, A i k * x k + lam * x i) +
        t * (2 * (2 * dot b x) * x i - 2 * dot x x * b i))) =
      (∑ k : Fin n, A i k * x k + lam * x i) +
        (1 / 2 : ℝ) * (2 * (2 * dot b x) * x i - 2 * dot x x * b i) := by
    have h_id_int : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t * t / 2)
        (f' := fun t : ℝ => t)
        (fun t _ => by
          have hd := ((hasDerivAt_id t).fun_mul (hasDerivAt_id t)).div_const 2
          dsimp [id] at hd
          rwa [show (1 * t + t * 1) / 2 = t by ring] at hd)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    rw [intervalIntegral.integral_add
      (f := fun _ => ∑ k : Fin n, A i k * x k + lam * x i)
      (g := fun t => t * (2 * (2 * dot b x) * x i - 2 * dot x x * b i))
      (continuous_const.intervalIntegrable 0 1)
      ((continuous_id.mul continuous_const).intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
      intervalIntegral.integral_mul_const, h_id_int]
  rw [h_int_lin] at h_ftc
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  dsimp only [a] at h_ftc ⊢
  linarith

end ConformalKilling

section InversionConformal

/-- Sphere inversion `invRn(x) = (dot x x)⁻¹ • x` in `Fin n → ℝ`. -/
noncomputable def invRn {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (dot x x)⁻¹ • x

/-- **Conformality of Sphere Inversion in `ℝ^n`**:
At every `x ≠ 0`, `invRn` is differentiable and its Fréchet derivative `fderiv ℝ invRn x`
scales inner products by `(dot x x) ^ (-2 : ℤ)`:
`dot (fderiv ℝ invRn x u) (fderiv ℝ invRn x v) = (dot x x) ^ (-2 : ℤ) * dot u v`. -/
theorem invRn_conformal {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    DifferentiableAt ℝ (invRn (n := n)) x ∧
      ∀ u v : Fin n → ℝ,
        dot (fderiv ℝ (invRn (n := n)) x u) (fderiv ℝ (invRn (n := n)) x v) =
          (dot x x) ^ (-2 : ℤ) * dot u v := by
  have hx_dot_pos : 0 < dot x x := by
    have hne : ∃ i, x i ≠ 0 := by
      by_contra h0; push Not at h0; exact hx (funext h0)
    obtain ⟨i, hi⟩ := hne
    have h1 : 0 < x i * x i := mul_self_pos.mpr hi
    have h2 : x i * x i ≤ ∑ j : Fin n, x j * x j :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
    exact lt_of_lt_of_le h1 h2
  have h_dot_fderiv : HasFDerivAt (fun y : Fin n → ℝ => dot y y)
      (∑ i : Fin n, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
    have h_each : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ => y i * y i)
        ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
      intro i
      have hp : HasFDerivAt (fun y : Fin n → ℝ => y i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      convert hp.mul hp using 1
      ext u
      simp [two_mul]
      ring
    have h_sum : ∀ s : Finset (Fin n),
        HasFDerivAt (fun y : Fin n → ℝ => ∑ i ∈ s, y i * y i)
          (∑ i ∈ s, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) x := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hasFDerivAt_const (0 : ℝ) x
      | @insert a s has ih =>
        have h1 := (h_each a).add ih
        simp only [Finset.sum_insert has]
        exact h1
    simpa [dot] using h_sum Finset.univ
  have h_inv_fderiv := HasFDerivAt.comp (f := fun y : Fin n → ℝ => dot y y) x
    (hasFDerivAt_inv hx_dot_pos.ne') h_dot_fderiv
  have h_invRn_fderiv : HasFDerivAt (invRn (n := n))
      ((dot x x)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(dot x x ^ 2)⁻¹)).comp
          (∑ i : Fin n, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).smulRight x)
      x := h_inv_fderiv.smul (hasFDerivAt_id x)
  refine ⟨h_invRn_fderiv.differentiableAt, fun u v => ?_⟩
  rw [h_invRn_fderiv.fderiv]
  have h_eval : ∀ w : Fin n → ℝ,
      ((dot x x)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ) +
        ((ContinuousLinearMap.toSpanSingleton ℝ (-(dot x x ^ 2)⁻¹)).comp
          (∑ i : Fin n, (2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i)).smulRight x) w =
        (dot x x)⁻¹ • w - (2 * dot x w / (dot x x) ^ 2) • x := by
    intro w
    ext j
    have h_sum : (∑ i : Fin n, (2 * x i) * w i) = 2 * dot x w := by
      dsimp only [dot]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    simp [smul_eq_mul, h_sum]
    ring
  rw [h_eval u, h_eval v]
  have h_bilin : dot ((dot x x)⁻¹ • u - (2 * dot x u / (dot x x) ^ 2) • x)
      ((dot x x)⁻¹ • v - (2 * dot x v / (dot x x) ^ 2) • x) =
      (dot x x)⁻¹ ^ 2 * dot u v := by
    dsimp only [dot]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ i,
        ((dot x x)⁻¹ * u i - 2 * (∑ j, x j * u j) / dot x x ^ 2 * x i) *
          ((dot x x)⁻¹ * v i - 2 * (∑ j, x j * v j) / dot x x ^ 2 * x i) =
        (dot x x)⁻¹ ^ 2 * (u i * v i) -
          (2 * (∑ j, x j * u j) / (dot x x) ^ 3) * (x i * v i) -
          (2 * (∑ j, x j * v j) / (dot x x) ^ 3) * (x i * u i) +
          (4 * (∑ j, x j * u j) * (∑ j, x j * v j) / (dot x x) ^ 4) * (x i * x i) := by
      intro i
      field_simp [hx_dot_pos.ne']
      ring
    dsimp only [dot] at h1
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [dot] at hx_dot_pos ⊢
    have h_sq_pos : (∑ i : Fin n, x i ^ 2) ≠ 0 := by simpa [sq] using hx_dot_pos.ne'
    field_simp [hx_dot_pos.ne', h_sq_pos]
    ring
  rw [h_bilin, zpow_neg, zpow_two, inv_pow]
  ring

end InversionConformal

end LiouvilleConformal
