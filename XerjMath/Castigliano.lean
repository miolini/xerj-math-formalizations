module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

namespace Castigliano

open Matrix

/-- Quadratic elastic strain energy `U(q) = (1 / 2) * (q ⬝ᵥ (K *ᵥ q))` for a stiffness
matrix `K` and generalized displacement vector `q`. -/
noncomputable def quadraticEnergy {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (q ⬝ᵥ (K *ᵥ q))

/-- General complementary strain energy defined via the Legendre transform
`U^*(P) = P ⬝ᵥ q(P) - U(q(P))`. -/
noncomputable def complementaryEnergy {n : ℕ} (U : (Fin n → ℝ) → ℝ)
    (q_of_P : (Fin n → ℝ) → (Fin n → ℝ)) (P : Fin n → ℝ) : ℝ :=
  P ⬝ᵥ q_of_P P - U (q_of_P P)

private lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i 1) t := by
  have h_aff : (fun s : ℝ => Function.update x i s) =
      fun s : ℝ => Function.update x i 0 + s • Pi.single i 1 := by
    funext s k
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [h_aff]
  have h1 : HasDerivAt (fun s : ℝ => s • (Pi.single i (1 : ℝ) : Fin n → ℝ))
      (Pi.single i (1 : ℝ) : Fin n → ℝ) t := by
    simpa only [one_smul] using (hasDerivAt_id' t).smul_const (Pi.single i (1 : ℝ) : Fin n → ℝ)
  exact h1.const_add (Function.update x i 0)

private lemma hasFDerivAt_quadraticEnergy {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = K) (q : Fin n → ℝ) :
    HasFDerivAt (quadraticEnergy K)
      (∑ j : Fin n, (K *ᵥ q) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) q := by
  have h_term : ∀ j k : Fin n,
      HasFDerivAt (fun x : Fin n → ℝ => K j k * (x j * x k))
        (K j k • (q j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k +
          q k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j)) q := by
    intro j k
    have hj : HasFDerivAt (fun x : Fin n → ℝ => x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).hasFDerivAt
    have hk : HasFDerivAt (fun x : Fin n → ℝ => x k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k) q :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k).hasFDerivAt
    exact (hj.mul hk).const_mul (K j k)
  have h_inner : ∀ j : Fin n,
      HasFDerivAt (fun x : Fin n → ℝ => ∑ k : Fin n, K j k * (x j * x k))
        (∑ k : Fin n, K j k • (q j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k +
          q k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j)) q := by
    intro j
    convert HasFDerivAt.sum fun k _ => h_term j k using 1
    funext x
    simp
  have h_double :
      HasFDerivAt (fun x : Fin n → ℝ => ∑ j : Fin n, ∑ k : Fin n, K j k * (x j * x k))
        (∑ j : Fin n, ∑ k : Fin n,
          K j k • (q j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) k +
            q k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j)) q := by
    convert HasFDerivAt.sum fun j _ => h_inner j using 1
    funext x
    simp
  have h_eq_quad : quadraticEnergy K =
      fun x : Fin n → ℝ => (1 / 2 : ℝ) * ∑ j : Fin n, ∑ k : Fin n, K j k * (x j * x k) := by
    funext x
    simp only [quadraticEnergy, dotProduct, mulVec, Finset.mul_sum]
    congr 1
    ext j
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h_eq_quad]
  convert h_double.const_mul (1 / 2 : ℝ) using 1
  ext h
  simp [mulVec, dotProduct]
  have h_sym : ∀ j k : Fin n, K k j = K j k := fun j k => by
    have := congr_fun (congr_fun hK j) k
    simpa [transpose_apply] using this
  symm
  calc
    (2 : ℝ)⁻¹ * ∑ j : Fin n, ∑ k : Fin n, (K j k * (q j * h k) + K j k * (q k * h j))
        = (2 : ℝ)⁻¹ * ((∑ j : Fin n, ∑ k : Fin n, K j k * q j * h k) +
            (∑ j : Fin n, ∑ k : Fin n, K j k * q k * h j)) := by
          congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = (2 : ℝ)⁻¹ * ((∑ k : Fin n, ∑ j : Fin n, K k j * q j * h k) +
            (∑ j : Fin n, ∑ k : Fin n, K j k * q k * h j)) := by
          congr 2
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [h_sym k j]
    _ = ∑ j : Fin n, (∑ k : Fin n, K j k * q k) * h j := by
          simp only [← Finset.sum_mul]
          ring

private lemma hasFDerivAt_dotProduct_right {n : ℕ}
    (g : (Fin n → ℝ) → (Fin n → ℝ)) (P : Fin n → ℝ)
    (hg : DifferentiableAt ℝ g P) :
    HasFDerivAt (fun x : Fin n → ℝ => x ⬝ᵥ g x)
      ((∑ i : Fin n, g P i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) +
        (∑ i : Fin n, P i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
          (fderiv ℝ g P)))) P := by
  have h_term : ∀ i : Fin n,
      HasFDerivAt (fun x : Fin n → ℝ => x i * g x i)
        (g P i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i +
          P i • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
            (fderiv ℝ g P))) P := by
    intro i
    have hx : HasFDerivAt (fun x : Fin n → ℝ => x i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i) P :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).hasFDerivAt
    have hg_i : HasFDerivAt (fun x : Fin n → ℝ => g x i)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp (fderiv ℝ g P)) P :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).hasFDerivAt.comp P hg.hasFDerivAt
    convert hx.mul hg_i using 1
    ext h
    simp
    ring
  have h_sum := HasFDerivAt.sum fun i (_ : i ∈ Finset.univ) => h_term i
  convert h_sum using 1
  · funext x; simp [dotProduct]
  · ext h; simp [← Finset.sum_add_distrib]

/-! ### Part 1: Castigliano's First Theorem -/

/-- **Castigliano's first theorem (quadratic strain energy)**:
For a symmetric stiffness matrix `K` (`Kᵀ = K`) and an equilibrium displacement-load pair
`K *ᵥ q = P`, the partial derivative of the strain energy `U(q) = ½ qᵀ K q` with respect to
the `i`-th generalized displacement equals the `i`-th generalized force `P_i`. -/
theorem castigliano_first_quadratic {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = K) (q P : Fin n → ℝ) (heq : K *ᵥ q = P) (i : Fin n) :
    fderiv ℝ (quadraticEnergy K) q (Pi.single i 1) = P i ∧
      HasDerivAt (fun t : ℝ => quadraticEnergy K (Function.update q i t)) (P i) (q i) := by
  have hU := hasFDerivAt_quadraticEnergy K hK q
  have hfderiv : fderiv ℝ (quadraticEnergy K) q (Pi.single i 1) = P i := by
    rw [hU.fderiv]
    simp [heq, Pi.single_apply]
  have hderiv : HasDerivAt (fun t : ℝ => quadraticEnergy K (Function.update q i t)) (P i) (q i) := by
    have hU' : HasFDerivAt (quadraticEnergy K)
        (∑ j : Fin n, (K *ᵥ q) j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j)
        (Function.update q i (q i)) := by
      simpa [Function.update_eq_self] using hU
    have hd := hU'.comp_hasDerivAt (q i) (hasDerivAt_update q i (q i))
    have h_eq_d : (∑ j : Fin n, (K *ᵥ q) j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) (Pi.single i 1) = P i := by
      simp [heq, Pi.single_apply]
    rw [← h_eq_d]
    exact hd
  exact ⟨hfderiv, hderiv⟩

/-- **Castigliano's first theorem (general conservative / virtual-work form)**:
If the strain energy `U : (Fin n → ℝ) → ℝ` is differentiable at `q` and satisfies the
principle of virtual work `fderiv ℝ U q δq = P ⬝ᵥ δq` for every virtual displacement `δq`,
then `∂U/∂q_i = P_i` for every coordinate `i`. -/
theorem castigliano_first_general {n : ℕ} (U : (Fin n → ℝ) → ℝ)
    (q P : Fin n → ℝ) (hU : DifferentiableAt ℝ U q)
    (hVW : ∀ δq : Fin n → ℝ, fderiv ℝ U q δq = P ⬝ᵥ δq) (i : Fin n) :
    fderiv ℝ U q (Pi.single i 1) = P i ∧
      HasDerivAt (fun t : ℝ => U (Function.update q i t)) (P i) (q i) := by
  have hfderiv : fderiv ℝ U q (Pi.single i 1) = P i := by
    rw [hVW (Pi.single i 1)]
    simp [dotProduct, Pi.single_apply]
  have hderiv : HasDerivAt (fun t : ℝ => U (Function.update q i t)) (P i) (q i) := by
    have hU' : HasFDerivAt U (fderiv ℝ U q) (Function.update q i (q i)) := by
      simpa [Function.update_eq_self] using hU.hasFDerivAt
    have hd := hU'.comp_hasDerivAt (q i) (hasDerivAt_update q i (q i))
    rw [← hfderiv]
    exact hd
  exact ⟨hfderiv, hderiv⟩

/-! ### Part 2: Castigliano's Second Theorem -/

/-- **Castigliano's second theorem (quadratic complementary strain energy)**:
For a symmetric invertible stiffness matrix `K` (`Kᵀ = K`, `IsUnit K.det`) and an
equilibrium pair `K *ᵥ q = P`, the partial derivative of the complementary strain energy
`U^*(P) = ½ Pᵀ K⁻¹ P` with respect to the `i`-th generalized force equals the `i`-th
generalized displacement `q_i`. -/
theorem castigliano_second_quadratic {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ)
    (hK : Kᵀ = K) (hK_det : IsUnit K.det) (q P : Fin n → ℝ) (heq : K *ᵥ q = P) (i : Fin n) :
    fderiv ℝ (quadraticEnergy K⁻¹) P (Pi.single i 1) = q i ∧
      HasDerivAt (fun t : ℝ => quadraticEnergy K⁻¹ (Function.update P i t)) (q i) (P i) := by
  have hKinv_sym : (K⁻¹)ᵀ = K⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hK]
  have hq : K⁻¹ *ᵥ P = q := by
    rw [← heq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hK_det, Matrix.one_mulVec]
  exact castigliano_first_quadratic K⁻¹ hKinv_sym P q hq i

/-- **Castigliano's second theorem (general Legendre-dual form)**:
If `q_of_P` is differentiable at `P`, `U` is differentiable at `q_of_P P`, and
`∇U(q_of_P P) = P` (in the sense `∀ δq, fderiv ℝ U (q_of_P P) δq = P ⬝ᵥ δq`), then
the partial derivative of the complementary strain energy
`U^*(P') = P' ⬝ᵥ q_of_P P' - U(q_of_P P')` with respect to `P_i` equals `q_of_P P i`. -/
theorem castigliano_second_general {n : ℕ} (U : (Fin n → ℝ) → ℝ)
    (q_of_P : (Fin n → ℝ) → (Fin n → ℝ)) (P : Fin n → ℝ)
    (hq : DifferentiableAt ℝ q_of_P P) (hU : DifferentiableAt ℝ U (q_of_P P))
    (h_eq : ∀ δq : Fin n → ℝ, fderiv ℝ U (q_of_P P) δq = P ⬝ᵥ δq) (i : Fin n) :
    fderiv ℝ (complementaryEnergy U q_of_P) P (Pi.single i 1) = q_of_P P i ∧
      HasDerivAt (fun t : ℝ => complementaryEnergy U q_of_P (Function.update P i t))
        (q_of_P P i) (P i) := by
  have h_dot := hasFDerivAt_dotProduct_right q_of_P P hq
  have h_comp : HasFDerivAt (fun x : Fin n → ℝ => U (q_of_P x))
      ((fderiv ℝ U (q_of_P P)).comp (fderiv ℝ q_of_P P)) P :=
    hU.hasFDerivAt.comp P hq.hasFDerivAt
  have hUstar : HasFDerivAt (complementaryEnergy U q_of_P)
      (∑ j : Fin n, q_of_P P j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) P := by
    have h_sub : HasFDerivAt (complementaryEnergy U q_of_P)
        (((∑ j : Fin n, q_of_P P j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) +
          (∑ j : Fin n, P j • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).comp
            (fderiv ℝ q_of_P P)))) -
          ((fderiv ℝ U (q_of_P P)).comp (fderiv ℝ q_of_P P))) P :=
      h_dot.sub h_comp
    convert h_sub using 1
    ext h
    simp [h_eq (fderiv ℝ q_of_P P h), dotProduct]
  have hfderiv : fderiv ℝ (complementaryEnergy U q_of_P) P (Pi.single i 1) = q_of_P P i := by
    rw [hUstar.fderiv]
    simp [Pi.single_apply]
  have hderiv : HasDerivAt (fun t : ℝ => complementaryEnergy U q_of_P (Function.update P i t))
      (q_of_P P i) (P i) := by
    have hUstar' : HasFDerivAt (complementaryEnergy U q_of_P)
        (∑ j : Fin n, q_of_P P j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j)
        (Function.update P i (P i)) := by
      simpa [Function.update_eq_self] using hUstar
    have hd := hUstar'.comp_hasDerivAt (P i) (hasDerivAt_update P i (P i))
    have h_eq_d : (∑ j : Fin n, q_of_P P j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) (Pi.single i 1) = q_of_P P i := by
      simp [Pi.single_apply]
    rw [← h_eq_d]
    exact hd
  exact ⟨hfderiv, hderiv⟩

end Castigliano
