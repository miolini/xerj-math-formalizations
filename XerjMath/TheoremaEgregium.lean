module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace TheoremaEgregium

open Real Matrix Topology

/-! ### Partial Derivatives on ℝ² and Cross Product in ℝ³ -/

/-- Partial derivative `∂f/∂u` of `f : ℝ × ℝ → E` at `(u, v)`. -/
noncomputable def partialU {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (1, 0)

/-- Partial derivative `∂f/∂v` of `f : ℝ × ℝ → E` at `(u, v)`. -/
noncomputable def partialV {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  fderiv ℝ f p (0, 1)

/-- 3D cross product `a × b` on `Fin 3 → ℝ`. -/
def cross (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma dotProduct_cross_eq_det (a b c : Fin 3 → ℝ) :
    a ⬝ᵥ cross b c = Matrix.det (Matrix.of ![a, b, c]) := by
  simp [cross, dotProduct, Fin.sum_univ_three, Matrix.det_fin_three]
  ring

lemma cross_dot_cross (a b : Fin 3 → ℝ) :
    cross a b ⬝ᵥ cross a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) - (a ⬝ᵥ b) ^ 2 := by
  simp [cross, dotProduct, Fin.sum_univ_three]
  ring

lemma det_fin_three_mul (a₁ a₂ b₁ b₂ c₁ c₂ : Fin 3 → ℝ) :
    Matrix.det (Matrix.of ![a₁, b₁, c₁]) * Matrix.det (Matrix.of ![a₂, b₂, c₂]) =
      Matrix.det (Matrix.of ![![a₁ ⬝ᵥ a₂, a₁ ⬝ᵥ b₂, a₁ ⬝ᵥ c₂],
                   ![b₁ ⬝ᵥ a₂, b₁ ⬝ᵥ b₂, b₁ ⬝ᵥ c₂],
                   ![c₁ ⬝ᵥ a₂, c₁ ⬝ᵥ b₂, c₁ ⬝ᵥ c₂]]) := by
  rw [← Matrix.det_transpose (Matrix.of ![a₂, b₂, c₂]), ← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, dotProduct, Fin.sum_univ_three]

lemma partialU_dot {f g : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialU (fun q => f q ⬝ᵥ g q) p = partialU f p ⬝ᵥ g p + f p ⬝ᵥ partialU g p := by
  unfold partialU
  have h_comp : ∀ i : Fin 3, DifferentiableAt ℝ (fun q => f q i * g q i) p := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p hf).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p hg)
  have hsum : HasFDerivAt (fun q => ∑ i : Fin 3, f q i * g q i)
      (∑ i : Fin 3, ((g p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ f p) +
        (f p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ g p))) p := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hf_i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p hf.hasFDerivAt
    have hg_i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p hg.hasFDerivAt
    have hmul := hf_i.mul hg_i
    convert hmul using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp [add_comm]
  have hfd := hsum.fderiv
  change fderiv ℝ (fun q => ∑ i : Fin 3, f q i * g q i) p (1, 0) = _
  rw [hfd]
  simp [dotProduct, Fin.sum_univ_three]
  ring

lemma partialV_dot {f g : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialV (fun q => f q ⬝ᵥ g q) p = partialV f p ⬝ᵥ g p + f p ⬝ᵥ partialV g p := by
  unfold partialV
  have hsum : HasFDerivAt (fun q => ∑ i : Fin 3, f q i * g q i)
      (∑ i : Fin 3, ((g p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ f p) +
        (f p i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ g p))) p := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have hf_i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p hf.hasFDerivAt
    have hg_i := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp p hg.hasFDerivAt
    have hmul := hf_i.mul hg_i
    convert hmul using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro v
      simp [add_comm]
  have hfd := hsum.fderiv
  change fderiv ℝ (fun q => ∑ i : Fin 3, f q i * g q i) p (0, 1) = _
  rw [hfd]
  simp [dotProduct, Fin.sum_univ_three]
  ring

lemma partialU_partialV_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × ℝ → E} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialU (partialV f) p = partialV (partialU f) p := by
  unfold partialU partialV
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ f) p := by
    have h1 := hf.fderiv_right (m := 1) (by decide)
    exact h1.differentiableAt (by decide)
  have h1 : fderiv ℝ (fun q => fderiv ℝ f q (0, 1)) p (1, 0) =
      fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    rw [fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun q => fderiv ℝ f q (1, 0)) p (0, 1) =
      fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    rw [fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-! ### First and Second Fundamental Forms and Gaussian Curvature -/

/-- First fundamental form coefficient `E = ⟨X_u, X_u⟩`. -/
noncomputable def coeffE (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU X p ⬝ᵥ partialU X p

/-- First fundamental form coefficient `F = ⟨X_u, X_v⟩`. -/
noncomputable def coeffF (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU X p ⬝ᵥ partialV X p

/-- First fundamental form coefficient `G = ⟨X_v, X_v⟩`. -/
noncomputable def coeffG (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV X p ⬝ᵥ partialV X p

/-- Unit normal `n = (X_u × X_v) / ‖X_u × X_v‖`. -/
noncomputable def unitNormal (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (coeffE X p * coeffG X p - coeffF X p ^ 2))⁻¹ •
    cross (partialU X p) (partialV X p)

/-- Second fundamental form coefficient `L = ⟨X_{uu}, n⟩`. -/
noncomputable def coeffL (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialU (partialU X) p ⬝ᵥ unitNormal X p

/-- Second fundamental form coefficient `M = ⟨X_{uv}, n⟩`. -/
noncomputable def coeffM (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV (partialU X) p ⬝ᵥ unitNormal X p

/-- Second fundamental form coefficient `N = ⟨X_{vv}, n⟩`. -/
noncomputable def coeffN (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  partialV (partialV X) p ⬝ᵥ unitNormal X p

/-- Gaussian curvature `K = (L N - M^2) / (E G - F^2)`. -/
noncomputable def gaussianCurvature (X : ℝ × ℝ → Fin 3 → ℝ) (p : ℝ × ℝ) : ℝ :=
  (coeffL X p * coeffN X p - coeffM X p ^ 2) / (coeffE X p * coeffG X p - coeffF X p ^ 2)

/-- Intrinsic Brioschi curvature expression in terms of `E, F, G` and their first and
second partial derivatives. -/
noncomputable def brioschiCurvature (E F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (Matrix.det (Matrix.of ![![-(1 / 2 : ℝ) * partialV (partialV E) p + partialV (partialU F) p -
      (1 / 2 : ℝ) * partialU (partialU G) p,
      (1 / 2 : ℝ) * partialU E p,
      partialU F p - (1 / 2 : ℝ) * partialV E p],
    ![partialV F p - (1 / 2 : ℝ) * partialU G p, E p, F p],
    ![(1 / 2 : ℝ) * partialV G p, F p, G p]]) -
   Matrix.det (Matrix.of ![![0, (1 / 2 : ℝ) * partialV E p, (1 / 2 : ℝ) * partialU G p],
    ![(1 / 2 : ℝ) * partialV E p, E p, F p],
    ![(1 / 2 : ℝ) * partialU G p, F p, G p]])) / (E p * G p - F p ^ 2) ^ 2

/-! ### Brioschi's Formula and Gauss's Theorema Egregium -/

/-- **Brioschi's formula**: For any `C³` regular surface patch `X : ℝ² → ℝ³`
(`E G - F^2 > 0`), the Gaussian curvature `K = (L N - M^2)/(E G - F^2)` equals
`brioschiCurvature (coeffE X) (coeffF X) (coeffG X) p`, which depends ONLY on
`E, F, G` and their first and second partial derivatives. -/
theorem brioschi_formula {X : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hX : ContDiff ℝ 3 X)
    (hreg : 0 < coeffE X p * coeffG X p - coeffF X p ^ 2) :
    gaussianCurvature X p = brioschiCurvature (coeffE X) (coeffF X) (coeffG X) p := by
  have hX_c2 : ContDiff ℝ 2 X := hX.of_le (by decide)
  have hXu_c2 : ContDiff ℝ 2 (partialU X) := by
    unfold partialU
    exact (hX.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hXv_c2 : ContDiff ℝ 2 (partialV X) := by
    unfold partialV
    exact (hX.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hXu_d : ∀ q, DifferentiableAt ℝ (partialU X) q := fun q =>
    hXu_c2.differentiable (by decide) q
  have hXv_d : ∀ q, DifferentiableAt ℝ (partialV X) q := fun q =>
    hXv_c2.differentiable (by decide) q
  have hXuu_d : DifferentiableAt ℝ (partialU (partialU X)) p :=
    ((hXu_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
      (by decide) p
  have hXuv_d : DifferentiableAt ℝ (partialV (partialU X)) p :=
    ((hXu_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
      (by decide) p
  have hXvv_d : DifferentiableAt ℝ (partialV (partialV X)) p :=
    ((hXv_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable
      (by decide) p
  have h_comm : ∀ q, partialU (partialV X) q = partialV (partialU X) q := fun q =>
    partialU_partialV_comm (hX_c2.contDiffAt (x := q))
  have h_comm_u : partialU (partialV (partialU X)) p = partialV (partialU (partialU X)) p :=
    partialU_partialV_comm (hXu_c2.contDiffAt (x := p))
  have h_comm_v : partialU (partialV (partialV X)) p = partialV (partialU (partialV X)) p :=
    partialU_partialV_comm (hXv_c2.contDiffAt (x := p))
  -- First-order derivative identities for E, F, G
  have hEu : partialU (coeffE X) p = 2 * (partialU (partialU X) p ⬝ᵥ partialU X p) := by
    unfold coeffE
    rw [partialU_dot (hXu_d p) (hXu_d p), dotProduct_comm (partialU X p)]
    ring
  have hEv : ∀ q, partialV (coeffE X) q = 2 * (partialV (partialU X) q ⬝ᵥ partialU X q) := by
    intro q
    unfold coeffE
    rw [partialV_dot (hXu_d q) (hXu_d q), dotProduct_comm (partialU X q)]
    ring
  have hGu : ∀ q, partialU (coeffG X) q = 2 * (partialU (partialV X) q ⬝ᵥ partialV X q) := by
    intro q
    unfold coeffG
    rw [partialU_dot (hXv_d q) (hXv_d q), dotProduct_comm (partialV X q)]
    ring
  have hGv : partialV (coeffG X) p = 2 * (partialV (partialV X) p ⬝ᵥ partialV X p) := by
    unfold coeffG
    rw [partialV_dot (hXv_d p) (hXv_d p), dotProduct_comm (partialV X p)]
    ring
  have hFu : ∀ q, partialU (coeffF X) q =
      partialU (partialU X) q ⬝ᵥ partialV X q + partialU X q ⬝ᵥ partialU (partialV X) q := by
    intro q
    unfold coeffF
    exact partialU_dot (hXu_d q) (hXv_d q)
  have hFv : partialV (coeffF X) p =
      partialV (partialU X) p ⬝ᵥ partialV X p + partialU X p ⬝ᵥ partialV (partialV X) p := by
    unfold coeffF
    exact partialV_dot (hXu_d p) (hXv_d p)
  -- Second-order derivative identities for E_{vv}, G_{uu}, F_{uv}
  have hEvv : partialV (partialV (coeffE X)) p =
      2 * (partialV (partialU X) p ⬝ᵥ partialV (partialU X) p +
        partialV (partialV (partialU X)) p ⬝ᵥ partialU X p) := by
    have heq : partialV (coeffE X) = fun q => 2 * (partialV (partialU X) q ⬝ᵥ partialU X q) :=
      funext hEv
    rw [heq]
    have h_dot_diff : DifferentiableAt ℝ (fun q => partialV (partialU X) q ⬝ᵥ partialU X q) p := by
      refine DifferentiableAt.fun_sum fun i _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p hXuv_d).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p (hXu_d p))
    have h_sc : partialV (fun q => (2 : ℝ) * (partialV (partialU X) q ⬝ᵥ partialU X q)) p =
        2 * partialV (fun q => partialV (partialU X) q ⬝ᵥ partialU X q) p := by
      unfold partialV
      have hfd := (h_dot_diff.hasFDerivAt.const_smul (2 : ℝ)).fderiv
      change fderiv ℝ ((2 : ℝ) • fun q => partialV (partialU X) q ⬝ᵥ partialU X q) p (0, 1) = _
      rw [hfd]
      simp [smul_eq_mul]
      rfl
    rw [h_sc, partialV_dot hXuv_d (hXu_d p)]
    ring
  have hGuu : partialU (partialU (coeffG X)) p =
      2 * (partialU (partialV X) p ⬝ᵥ partialU (partialV X) p +
        partialU (partialU (partialV X)) p ⬝ᵥ partialV X p) := by
    have heq : partialU (coeffG X) = fun q => 2 * (partialU (partialV X) q ⬝ᵥ partialV X q) :=
      funext hGu
    rw [heq]
    have hXu_Xv_d : DifferentiableAt ℝ (partialU (partialV X)) p := by
      rw [show partialU (partialV X) = partialV (partialU X) from funext h_comm]
      exact hXuv_d
    have h_dot_diff : DifferentiableAt ℝ (fun q => partialU (partialV X) q ⬝ᵥ partialV X q) p := by
      refine DifferentiableAt.fun_sum fun i _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p hXu_Xv_d).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p (hXv_d p))
    have h_sc : partialU (fun q => (2 : ℝ) * (partialU (partialV X) q ⬝ᵥ partialV X q)) p =
        2 * partialU (fun q => partialU (partialV X) q ⬝ᵥ partialV X q) p := by
      unfold partialU
      have hfd := (h_dot_diff.hasFDerivAt.const_smul (2 : ℝ)).fderiv
      change fderiv ℝ ((2 : ℝ) • fun q => partialU (partialV X) q ⬝ᵥ partialV X q) p (1, 0) = _
      rw [hfd]
      simp [smul_eq_mul]
      rfl
    rw [h_sc, partialU_dot hXu_Xv_d (hXv_d p)]
    ring
  have hFuv : partialV (partialU (coeffF X)) p =
      partialV (partialU (partialU X)) p ⬝ᵥ partialV X p +
        partialU (partialU X) p ⬝ᵥ partialV (partialV X) p +
        partialV (partialU X) p ⬝ᵥ partialU (partialV X) p +
        partialU X p ⬝ᵥ partialV (partialU (partialV X)) p := by
    have heq : partialU (coeffF X) = fun q =>
        partialU (partialU X) q ⬝ᵥ partialV X q + partialU X q ⬝ᵥ partialU (partialV X) q :=
      funext hFu
    rw [heq]
    have hXu_Xv_d : DifferentiableAt ℝ (partialU (partialV X)) p := by
      rw [show partialU (partialV X) = partialV (partialU X) from funext h_comm]
      exact hXuv_d
    have h_d1 : DifferentiableAt ℝ (fun q => partialU (partialU X) q ⬝ᵥ partialV X q) p := by
      refine DifferentiableAt.fun_sum fun i _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p hXuu_d).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p (hXv_d p))
    have h_d2 : DifferentiableAt ℝ (fun q => partialU X q ⬝ᵥ partialU (partialV X) q) p := by
      refine DifferentiableAt.fun_sum fun i _ => ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p (hXu_d p)).mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).differentiableAt.comp p hXu_Xv_d)
    have h_add : partialV (fun q => partialU (partialU X) q ⬝ᵥ partialV X q +
          partialU X q ⬝ᵥ partialU (partialV X) q) p =
        partialV (fun q => partialU (partialU X) q ⬝ᵥ partialV X q) p +
          partialV (fun q => partialU X q ⬝ᵥ partialU (partialV X) q) p := by
      change fderiv ℝ ((fun q => partialU (partialU X) q ⬝ᵥ partialV X q) +
        (fun q => partialU X q ⬝ᵥ partialU (partialV X) q)) p (0, 1) = _
      rw [fderiv_add h_d1 h_d2]
      rfl
    rw [h_add, partialV_dot hXuu_d (hXv_d p), partialV_dot (hXu_d p) hXu_Xv_d]
    ring
  -- Express (L N - M^2) * D via determinants
  set D := coeffE X p * coeffG X p - coeffF X p ^ 2 with hD_def
  have hD_pos : 0 < D := hreg
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hL : coeffL X p =
      Matrix.det (Matrix.of ![partialU (partialU X) p, partialU X p, partialV X p]) / Real.sqrt D := by
    unfold coeffL unitNormal
    rw [dotProduct_smul, smul_eq_mul, dotProduct_cross_eq_det, mul_comm, div_eq_mul_inv]
  have hM : coeffM X p =
      Matrix.det (Matrix.of ![partialV (partialU X) p, partialU X p, partialV X p]) / Real.sqrt D := by
    unfold coeffM unitNormal
    rw [dotProduct_smul, smul_eq_mul, dotProduct_cross_eq_det, mul_comm, div_eq_mul_inv]
  have hN : coeffN X p =
      Matrix.det (Matrix.of ![partialV (partialV X) p, partialU X p, partialV X p]) / Real.sqrt D := by
    unfold coeffN unitNormal
    rw [dotProduct_smul, smul_eq_mul, dotProduct_cross_eq_det, mul_comm, div_eq_mul_inv]
  have hLN_M2 : coeffL X p * coeffN X p - coeffM X p ^ 2 =
      (Matrix.det (Matrix.of ![partialU (partialU X) p, partialU X p, partialV X p]) *
        Matrix.det (Matrix.of ![partialV (partialV X) p, partialU X p, partialV X p]) -
        Matrix.det (Matrix.of ![partialV (partialU X) p, partialU X p, partialV X p]) ^ 2) / D := by
    rw [hL, hM, hN]
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD_pos.le
    field_simp
    rw [hsq]
    ring
  -- Apply det_fin_three_mul and match entries
  have hdet1 := det_fin_three_mul (partialU (partialU X) p) (partialV (partialV X) p)
    (partialU X p) (partialU X p) (partialV X p) (partialV X p)
  have hdet2 := det_fin_three_mul (partialV (partialU X) p) (partialV (partialU X) p)
    (partialU X p) (partialU X p) (partialV X p) (partialV X p)
  have h_entry_00 :
      partialU (partialU X) p ⬝ᵥ partialV (partialV X) p -
        partialV (partialU X) p ⬝ᵥ partialV (partialU X) p =
      -(1 / 2 : ℝ) * partialV (partialV (coeffE X)) p +
        partialV (partialU (coeffF X)) p -
        (1 / 2 : ℝ) * partialU (partialU (coeffG X)) p := by
    have h_uuv : partialU (partialU (partialV X)) p = partialV (partialU (partialU X)) p := by
      rw [show partialU (partialV X) = partialV (partialU X) from funext h_comm, h_comm_u]
    have h_vvu : partialV (partialU (partialV X)) p = partialV (partialV (partialU X)) p := by
      rw [show partialU (partialV X) = partialV (partialU X) from funext h_comm]
    rw [hEvv, hGuu, hFuv, h_comm p, h_uuv, h_vvu,
      dotProduct_comm (partialU X p) (partialV (partialV (partialU X)) p),
      dotProduct_comm (partialV (partialU (partialU X)) p) (partialV X p)]
    ring
  have h_entry_01 : partialU (partialU X) p ⬝ᵥ partialU X p = (1 / 2 : ℝ) * partialU (coeffE X) p := by
    rw [hEu]; ring
  have h_entry_02 : partialU (partialU X) p ⬝ᵥ partialV X p =
      partialU (coeffF X) p - (1 / 2 : ℝ) * partialV (coeffE X) p := by
    rw [hFu p, hEv p, h_comm p, dotProduct_comm (partialU X p)]; ring
  have h_entry_10 : partialU X p ⬝ᵥ partialV (partialV X) p =
      partialV (coeffF X) p - (1 / 2 : ℝ) * partialU (coeffG X) p := by
    rw [hFv, hGu p, h_comm p, dotProduct_comm (partialV (partialU X) p)]; ring
  have h_entry_20 : partialV X p ⬝ᵥ partialV (partialV X) p = (1 / 2 : ℝ) * partialV (coeffG X) p := by
    rw [hGv, dotProduct_comm]; ring
  have h_entry_uv_u : partialV (partialU X) p ⬝ᵥ partialU X p = (1 / 2 : ℝ) * partialV (coeffE X) p := by
    rw [hEv p]; ring
  have h_entry_uv_v : partialV (partialU X) p ⬝ᵥ partialV X p = (1 / 2 : ℝ) * partialU (coeffG X) p := by
    rw [hGu p, h_comm p]; ring
  have h_num : Matrix.det (Matrix.of ![partialU (partialU X) p, partialU X p, partialV X p]) *
      Matrix.det (Matrix.of ![partialV (partialV X) p, partialU X p, partialV X p]) -
      Matrix.det (Matrix.of ![partialV (partialU X) p, partialU X p, partialV X p]) ^ 2 =
      Matrix.det (Matrix.of ![![-(1 / 2 : ℝ) * partialV (partialV (coeffE X)) p +
          partialV (partialU (coeffF X)) p - (1 / 2 : ℝ) * partialU (partialU (coeffG X)) p,
          (1 / 2 : ℝ) * partialU (coeffE X) p,
          partialU (coeffF X) p - (1 / 2 : ℝ) * partialV (coeffE X) p],
        ![partialV (coeffF X) p - (1 / 2 : ℝ) * partialU (coeffG X) p, coeffE X p, coeffF X p],
        ![(1 / 2 : ℝ) * partialV (coeffG X) p, coeffF X p, coeffG X p]]) -
      Matrix.det (Matrix.of ![![0, (1 / 2 : ℝ) * partialV (coeffE X) p, (1 / 2 : ℝ) * partialU (coeffG X) p],
        ![(1 / 2 : ℝ) * partialV (coeffE X) p, coeffE X p, coeffF X p],
        ![(1 / 2 : ℝ) * partialU (coeffG X) p, coeffF X p, coeffG X p]]) := by
    rw [pow_two, hdet1, hdet2]
    simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hE_def : coeffE X p = partialU X p ⬝ᵥ partialU X p := rfl
    have hF_def : coeffF X p = partialU X p ⬝ᵥ partialV X p := rfl
    have hF_comm : partialV X p ⬝ᵥ partialU X p = coeffF X p := by
      rw [dotProduct_comm]; rfl
    have hG_def : coeffG X p = partialV X p ⬝ᵥ partialV X p := rfl
    have h_uv_u' : partialU X p ⬝ᵥ partialV (partialU X) p = (1 / 2 : ℝ) * partialV (coeffE X) p := by
      rw [dotProduct_comm]; exact h_entry_uv_u
    have h_uv_v' : partialV X p ⬝ᵥ partialV (partialU X) p = (1 / 2 : ℝ) * partialU (coeffG X) p := by
      rw [dotProduct_comm]; exact h_entry_uv_v
    rw [h_entry_01, h_entry_02, h_entry_10, h_entry_20, h_entry_uv_u, h_entry_uv_v,
      h_uv_u', h_uv_v', hF_comm, ← hE_def, ← hF_def, ← hG_def]
    linear_combination (coeffE X p * coeffG X p - coeffF X p ^ 2) * h_entry_00
  unfold gaussianCurvature brioschiCurvature
  rw [hLN_M2, h_num, ← hD_def, div_div, ← pow_two]

/-- **Gauss's Theorema Egregium**:
If two `C³` regular surface patches `X, Y : ℝ² → ℝ³` have the same first fundamental form
`(E, F, G)` on a neighborhood of `p` (a local isometry), then they have the same Gaussian
curvature at `p`: `gaussianCurvature X p = gaussianCurvature Y p`. -/
theorem theorema_egregium {X Y : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hX : ContDiff ℝ 3 X) (hY : ContDiff ℝ 3 Y)
    (hreg : 0 < coeffE X p * coeffG X p - coeffF X p ^ 2)
    (hE : ∀ᶠ q in 𝓝 p, coeffE X q = coeffE Y q)
    (hF : ∀ᶠ q in 𝓝 p, coeffF X q = coeffF Y q)
    (hG : ∀ᶠ q in 𝓝 p, coeffG X q = coeffG Y q) :
    gaussianCurvature X p = gaussianCurvature Y p := by
  have hregY : 0 < coeffE Y p * coeffG Y p - coeffF Y p ^ 2 := by
    rwa [← hE.self_of_nhds, ← hF.self_of_nhds, ← hG.self_of_nhds]
  rw [brioschi_formula hX hreg, brioschi_formula hY hregY]
  have hE_eq : coeffE X p = coeffE Y p := hE.self_of_nhds
  have hF_eq : coeffF X p = coeffF Y p := hF.self_of_nhds
  have hG_eq : coeffG X p = coeffG Y p := hG.self_of_nhds
  have hEu : partialU (coeffE X) p = partialU (coeffE Y) p := by
    unfold partialU
    rw [Filter.EventuallyEq.fderiv_eq hE]
  have hEv : partialV (coeffE X) p = partialV (coeffE Y) p := by
    unfold partialV
    rw [Filter.EventuallyEq.fderiv_eq hE]
  have hFu : partialU (coeffF X) p = partialU (coeffF Y) p := by
    unfold partialU
    rw [Filter.EventuallyEq.fderiv_eq hF]
  have hFv : partialV (coeffF X) p = partialV (coeffF Y) p := by
    unfold partialV
    rw [Filter.EventuallyEq.fderiv_eq hF]
  have hGu : partialU (coeffG X) p = partialU (coeffG Y) p := by
    unfold partialU
    rw [Filter.EventuallyEq.fderiv_eq hG]
  have hGv : partialV (coeffG X) p = partialV (coeffG Y) p := by
    unfold partialV
    rw [Filter.EventuallyEq.fderiv_eq hG]
  have hEvv : partialV (partialV (coeffE X)) p = partialV (partialV (coeffE Y)) p := by
    unfold partialV
    have h1 : (fun q => fderiv ℝ (coeffE X) q (0, 1)) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ (coeffE Y) q (0, 1)) := by
      filter_upwards [hE.eventually_nhds] with q hq
      rw [Filter.EventuallyEq.fderiv_eq hq]
    rw [h1.fderiv_eq]
  have hFuv : partialV (partialU (coeffF X)) p = partialV (partialU (coeffF Y)) p := by
    unfold partialV partialU
    have h1 : (fun q => fderiv ℝ (coeffF X) q (1, 0)) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ (coeffF Y) q (1, 0)) := by
      filter_upwards [hF.eventually_nhds] with q hq
      rw [Filter.EventuallyEq.fderiv_eq hq]
    rw [h1.fderiv_eq]
  have hGuu : partialU (partialU (coeffG X)) p = partialU (partialU (coeffG Y)) p := by
    unfold partialU
    have h1 : (fun q => fderiv ℝ (coeffG X) q (1, 0)) =ᶠ[𝓝 p]
        (fun q => fderiv ℝ (coeffG Y) q (1, 0)) := by
      filter_upwards [hG.eventually_nhds] with q hq
      rw [Filter.EventuallyEq.fderiv_eq hq]
    rw [h1.fderiv_eq]
  unfold brioschiCurvature
  rw [hE_eq, hF_eq, hG_eq, hEu, hEv, hFu, hFv, hGu, hGv, hEvv, hFuv, hGuu]

/-- **Gauss's orthogonal-patch formula (`F = 0`)**:
When `F = 0` on a neighborhood of `p` (`E > 0`, `G > 0`),
`K = -(1 / (2 √(E G))) * (∂_u (G_u / √(E G)) + ∂_v (E_v / √(E G)))`. -/
theorem gauss_orthogonal_formula {X : ℝ × ℝ → Fin 3 → ℝ} {p : ℝ × ℝ}
    (hX : ContDiff ℝ 3 X)
    (hE_pos : 0 < coeffE X p) (hG_pos : 0 < coeffG X p)
    (hF0 : ∀ᶠ q in 𝓝 p, coeffF X q = 0) :
    gaussianCurvature X p =
      -(1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) *
        (partialU (fun q => partialU (coeffG X) q / Real.sqrt (coeffE X q * coeffG X q)) p +
         partialV (fun q => partialV (coeffE X) q / Real.sqrt (coeffE X q * coeffG X q)) p) := by
  have hFp : coeffF X p = 0 := hF0.self_of_nhds
  have hreg : 0 < coeffE X p * coeffG X p - coeffF X p ^ 2 := by
    rw [hFp]; nlinarith
  rw [brioschi_formula hX hreg]
  have hFu : partialU (coeffF X) p = 0 := by
    unfold partialU
    rw [Filter.EventuallyEq.fderiv_eq hF0]; simp
  have hFv : partialV (coeffF X) p = 0 := by
    unfold partialV
    rw [Filter.EventuallyEq.fderiv_eq hF0]; simp
  have hFuv : partialV (partialU (coeffF X)) p = 0 := by
    unfold partialV partialU
    have h1 : (fun q => fderiv ℝ (coeffF X) q (1, 0)) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hF0.eventually_nhds] with q hq
      rw [Filter.EventuallyEq.fderiv_eq hq]; simp
    rw [h1.fderiv_eq]; simp
  have hX_c2 : ContDiff ℝ 2 X := hX.of_le (by decide)
  have hXu_c2 : ContDiff ℝ 2 (partialU X) := by
    unfold partialU; exact (hX.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hXv_c2 : ContDiff ℝ 2 (partialV X) := by
    unfold partialV; exact (hX.fderiv_right (m := 2) (by decide)).clm_apply contDiff_const
  have hE_c2 : ContDiff ℝ 2 (coeffE X) := by
    unfold coeffE dotProduct
    refine ContDiff.sum fun i _ => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hXu_c2).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hXu_c2)
  have hG_c2 : ContDiff ℝ 2 (coeffG X) := by
    unfold coeffG dotProduct
    refine ContDiff.sum fun i _ => ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hXv_c2).mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hXv_c2)
  have hE_d : DifferentiableAt ℝ (coeffE X) p := hE_c2.differentiable (by decide) p
  have hG_d : DifferentiableAt ℝ (coeffG X) p := hG_c2.differentiable (by decide) p
  have hEv_d : DifferentiableAt ℝ (partialV (coeffE X)) p :=
    ((hE_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable (by decide) p
  have hGu_d : DifferentiableAt ℝ (partialU (coeffG X)) p :=
    ((hG_c2.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).differentiable (by decide) p
  have hEG_pos : 0 < coeffE X p * coeffG X p := mul_pos hE_pos hG_pos
  have hEG_d : HasFDerivAt (fun q => coeffE X q * coeffG X q)
      (coeffG X p • fderiv ℝ (coeffE X) p + coeffE X p • fderiv ℝ (coeffG X) p) p := by
    convert hE_d.hasFDerivAt.mul hG_d.hasFDerivAt using 1
    exact add_comm _ _
  have hsqrt_d : HasFDerivAt (fun q => Real.sqrt (coeffE X q * coeffG X q))
      ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) •
        (coeffG X p • fderiv ℝ (coeffE X) p + coeffE X p • fderiv ℝ (coeffG X) p)) p :=
    hEG_d.sqrt hEG_pos.ne'
  have hsqrt_ne : Real.sqrt (coeffE X p * coeffG X p) ≠ 0 := (Real.sqrt_pos.mpr hEG_pos).ne'
  have hGu_div : partialU (fun q => partialU (coeffG X) q / Real.sqrt (coeffE X q * coeffG X q)) p =
      (partialU (partialU (coeffG X)) p * Real.sqrt (coeffE X p * coeffG X p) -
        partialU (coeffG X) p * ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) *
          (coeffG X p * partialU (coeffE X) p + coeffE X p * partialU (coeffG X) p))) /
        (Real.sqrt (coeffE X p * coeffG X p) ^ 2) := by
    have h_line : HasDerivAt (fun t : ℝ => (p.1 + t, p.2)) ((1, 0) : ℝ × ℝ) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).const_add p.1).prodMk (hasDerivAt_const 0 p.2)
      rw [HasDerivAt, HasDerivAtFilter]
      convert h using 2
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp
    have hp_eq : (p.1 + 0, p.2) = p := by simp
    have h1 : HasDerivAt (fun t : ℝ => partialU (coeffG X) (p.1 + t, p.2))
        (partialU (partialU (coeffG X)) p) 0 := by
      have hg' : HasFDerivAt (partialU (coeffG X)) (fderiv ℝ (partialU (coeffG X)) p) (p.1 + 0, p.2) := by
        rw [hp_eq]; exact hGu_d.hasFDerivAt
      exact (hg'.comp_hasDerivAt 0 h_line).congr_deriv rfl
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (coeffE X (p.1 + t, p.2) * coeffG X (p.1 + t, p.2)))
        ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) *
          (coeffG X p * partialU (coeffE X) p + coeffE X p * partialU (coeffG X) p)) 0 := by
      have hs' : HasFDerivAt (fun q => Real.sqrt (coeffE X q * coeffG X q))
          ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) •
            (coeffG X p • fderiv ℝ (coeffE X) p + coeffE X p • fderiv ℝ (coeffG X) p))
          (p.1 + 0, p.2) := by
        rw [hp_eq]; exact hsqrt_d
      refine (hs'.comp_hasDerivAt 0 h_line).congr_deriv ?_
      dsimp only [partialU]
      simp [smul_eq_mul]
      ring
    have hdiv := h1.div h2 (by simpa [hp_eq] using hsqrt_ne)
    rw [hp_eq] at hdiv
    have h_inv_d : DifferentiableAt ℝ (fun q => (Real.sqrt (coeffE X q * coeffG X q))⁻¹) p :=
      hsqrt_d.differentiableAt.fun_inv hsqrt_ne
    have h_diff_div : DifferentiableAt ℝ
        (fun q => partialU (coeffG X) q / Real.sqrt (coeffE X q * coeffG X q)) p := by
      simp only [div_eq_mul_inv]
      exact hGu_d.fun_mul h_inv_d
    have h_self : HasDerivAt
        (fun t : ℝ => partialU (coeffG X) (p.1 + t, p.2) /
          Real.sqrt (coeffE X (p.1 + t, p.2) * coeffG X (p.1 + t, p.2)))
        (partialU (fun q => partialU (coeffG X) q / Real.sqrt (coeffE X q * coeffG X q)) p) 0 := by
      have hd' : HasFDerivAt (fun q => partialU (coeffG X) q / Real.sqrt (coeffE X q * coeffG X q))
          (fderiv ℝ (fun q => partialU (coeffG X) q / Real.sqrt (coeffE X q * coeffG X q)) p)
          (p.1 + 0, p.2) := by
        rw [hp_eq]; exact h_diff_div.hasFDerivAt
      exact (hd'.comp_hasDerivAt 0 h_line).congr_deriv rfl
    exact h_self.unique hdiv
  have hEv_div : partialV (fun q => partialV (coeffE X) q / Real.sqrt (coeffE X q * coeffG X q)) p =
      (partialV (partialV (coeffE X)) p * Real.sqrt (coeffE X p * coeffG X p) -
        partialV (coeffE X) p * ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) *
          (coeffG X p * partialV (coeffE X) p + coeffE X p * partialV (coeffG X) p))) /
        (Real.sqrt (coeffE X p * coeffG X p) ^ 2) := by
    have h_line : HasDerivAt (fun t : ℝ => (p.1, p.2 + t)) ((0, 1) : ℝ × ℝ) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) p.1).prodMk ((hasDerivAt_id (0 : ℝ)).const_add p.2)
      rw [HasDerivAt, HasDerivAtFilter]
      convert h using 2
      · rfl
      · apply ContinuousLinearMap.ext
        intro x
        simp
    have hp_eq : (p.1, p.2 + 0) = p := by simp
    have h1 : HasDerivAt (fun t : ℝ => partialV (coeffE X) (p.1, p.2 + t))
        (partialV (partialV (coeffE X)) p) 0 := by
      have he' : HasFDerivAt (partialV (coeffE X)) (fderiv ℝ (partialV (coeffE X)) p) (p.1, p.2 + 0) := by
        rw [hp_eq]; exact hEv_d.hasFDerivAt
      exact (he'.comp_hasDerivAt 0 h_line).congr_deriv rfl
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (coeffE X (p.1, p.2 + t) * coeffG X (p.1, p.2 + t)))
        ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) *
          (coeffG X p * partialV (coeffE X) p + coeffE X p * partialV (coeffG X) p)) 0 := by
      have hs' : HasFDerivAt (fun q => Real.sqrt (coeffE X q * coeffG X q))
          ((1 / (2 * Real.sqrt (coeffE X p * coeffG X p))) •
            (coeffG X p • fderiv ℝ (coeffE X) p + coeffE X p • fderiv ℝ (coeffG X) p))
          (p.1, p.2 + 0) := by
        rw [hp_eq]; exact hsqrt_d
      refine (hs'.comp_hasDerivAt 0 h_line).congr_deriv ?_
      dsimp only [partialV]
      simp [smul_eq_mul]
      ring
    have hdiv := h1.div h2 (by simpa [hp_eq] using hsqrt_ne)
    rw [hp_eq] at hdiv
    have h_inv_d : DifferentiableAt ℝ (fun q => (Real.sqrt (coeffE X q * coeffG X q))⁻¹) p :=
      hsqrt_d.differentiableAt.fun_inv hsqrt_ne
    have h_diff_div : DifferentiableAt ℝ
        (fun q => partialV (coeffE X) q / Real.sqrt (coeffE X q * coeffG X q)) p := by
      simp only [div_eq_mul_inv]
      exact hEv_d.fun_mul h_inv_d
    have h_self : HasDerivAt
        (fun t : ℝ => partialV (coeffE X) (p.1, p.2 + t) /
          Real.sqrt (coeffE X (p.1, p.2 + t) * coeffG X (p.1, p.2 + t)))
        (partialV (fun q => partialV (coeffE X) q / Real.sqrt (coeffE X q * coeffG X q)) p) 0 := by
      have hd' : HasFDerivAt (fun q => partialV (coeffE X) q / Real.sqrt (coeffE X q * coeffG X q))
          (fderiv ℝ (fun q => partialV (coeffE X) q / Real.sqrt (coeffE X q * coeffG X q)) p)
          (p.1, p.2 + 0) := by
        rw [hp_eq]; exact h_diff_div.hasFDerivAt
      exact (hd'.comp_hasDerivAt 0 h_line).congr_deriv rfl
    exact h_self.unique hdiv
  unfold brioschiCurvature
  rw [hFp, hFu, hFv, hFuv, hGu_div, hEv_div]
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  have hsq : Real.sqrt (coeffE X p * coeffG X p) ^ 2 = coeffE X p * coeffG X p :=
    Real.sq_sqrt hEG_pos.le
  have hsq4 : Real.sqrt (coeffE X p * coeffG X p) ^ 4 = (coeffE X p * coeffG X p) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq]
  have hE_ne : coeffE X p ≠ 0 := hE_pos.ne'
  have hG_ne : coeffG X p ≠ 0 := hG_pos.ne'
  field_simp [hsqrt_ne, hE_ne, hG_ne]
  rw [hsq, hsq4]
  ring

end TheoremaEgregium
