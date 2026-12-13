module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem

@[expose] public section

namespace PoyntingTheorem

open Matrix MeasureTheory
open scoped BigOperators

/-- Divergence of a vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `x`,
defined as the trace of its Fréchet derivative: `∑ i, (∂_i F_i)(x)`. -/
noncomputable def divergence (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, fderiv ℝ F x (Pi.single i 1) i

/-- Curl of a vector field `F : (Fin 3 → ℝ) → (Fin 3 → ℝ)` at `x`. -/
noncomputable def curl (F : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![fderiv ℝ F x (Pi.single 1 1) 2 - fderiv ℝ F x (Pi.single 2 1) 1,
    fderiv ℝ F x (Pi.single 2 1) 0 - fderiv ℝ F x (Pi.single 0 1) 2,
    fderiv ℝ F x (Pi.single 0 1) 1 - fderiv ℝ F x (Pi.single 1 1) 0]

/-- Electromagnetic energy density `u = ½ (ε₀ ‖E‖² + μ₀⁻¹ ‖B‖²)`. -/
noncomputable def energyDensity (ε₀ μ₀ : ℝ) (E B : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (ε₀ * (E t x ⬝ᵥ E t x) + μ₀⁻¹ * (B t x ⬝ᵥ B t x))

/-- Poynting vector `S = μ₀⁻¹ (E × B)`. -/
noncomputable def poyntingVector (μ₀ : ℝ) (E B : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  μ₀⁻¹ • (E t x ⨯₃ B t x)

private lemma hasFDerivAt_component {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (k : Fin 3) :
    HasFDerivAt (fun y => F y k) ((ContinuousLinearMap.proj k).comp (fderiv ℝ F x)) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp x
    hF.hasFDerivAt

private lemma fderiv_crossProduct {E B : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => E y ⨯₃ B y) x v =
      (fderiv ℝ E x v) ⨯₃ B x + E x ⨯₃ (fderiv ℝ B x v) := by
  have h12 := (hasFDerivAt_component hE 1).mul (hasFDerivAt_component hB 2)
  have h21 := (hasFDerivAt_component hE 2).mul (hasFDerivAt_component hB 1)
  have h20 := (hasFDerivAt_component hE 2).mul (hasFDerivAt_component hB 0)
  have h02 := (hasFDerivAt_component hE 0).mul (hasFDerivAt_component hB 2)
  have h01 := (hasFDerivAt_component hE 0).mul (hasFDerivAt_component hB 1)
  have h10 := (hasFDerivAt_component hE 1).mul (hasFDerivAt_component hB 0)
  have h0 : HasFDerivAt (fun y => (E y ⨯₃ B y) 0) _ x := h12.sub h21
  have h1 : HasFDerivAt (fun y => (E y ⨯₃ B y) 1) _ x := h20.sub h02
  have h2 : HasFDerivAt (fun y => (E y ⨯₃ B y) 2) _ x := h01.sub h10
  have hdiff : DifferentiableAt ℝ (fun y => E y ⨯₃ B y) x := by
    rw [differentiableAt_pi]
    intro k
    fin_cases k
    · exact h0.differentiableAt
    · exact h1.differentiableAt
    · exact h2.differentiableAt
  have hproj : ∀ k : Fin 3,
      fderiv ℝ (fun y => E y ⨯₃ B y) x v k = fderiv ℝ (fun y => (E y ⨯₃ B y) k) x v := by
    intro k
    have hk := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    exact congrArg (fun L => L v) hk.symm
  ext k
  fin_cases k
  · dsimp; rw [hproj 0, h0.fderiv]
    simp [cross_apply]
    ring
  · dsimp; rw [hproj 1, h1.fderiv]
    simp [cross_apply]
    ring
  · dsimp; rw [hproj 2, h2.fderiv]
    simp [cross_apply]
    ring

/-- Vector calculus identity for the divergence of a cross product:
`∇ · (E × B) = B · (∇ × E) - E · (∇ × B)`. -/
theorem divergence_crossProduct {E B : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hE : DifferentiableAt ℝ E x) (hB : DifferentiableAt ℝ B x) :
    divergence (fun y => E y ⨯₃ B y) x = B x ⬝ᵥ curl E x - E x ⬝ᵥ curl B x := by
  rw [divergence]
  simp_rw [fderiv_crossProduct hE hB]
  simp [Fin.sum_univ_three, cross_apply, dotProduct, curl]
  ring

private lemma fderiv_smul_apply {c : ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) (v : Fin 3 → ℝ) :
    fderiv ℝ (fun y => c • F y) x v = c • fderiv ℝ F x v := by
  have h : fderiv ℝ (fun y => c • F y) x = c • fderiv ℝ F x :=
    (hF.hasFDerivAt.const_smul c).fderiv
  rw [h]
  rfl

private lemma divergence_smul {c : ℝ} {F : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => c • F y) x = c * divergence F x := by
  simp only [divergence, fderiv_smul_apply hF, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

private lemma deriv_dotProduct_self {F : ℝ → (Fin 3 → ℝ)} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) :
    deriv (fun s => F s ⬝ᵥ F s) t = 2 * (F t ⬝ᵥ deriv F t) := by
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun s => F s i) (deriv F t i) t := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hF.hasDerivAt
  have hdot : HasDerivAt (fun s => F s ⬝ᵥ F s)
      (∑ i : Fin 3, (deriv F t i * F t i + F t i * deriv F t i)) t := by
    simp_rw [dotProduct]
    exact HasDerivAt.fun_sum fun i _ => (hcomp i).mul (hcomp i)
  rw [hdot.deriv, dotProduct]
  simp only [Fin.sum_univ_three]
  ring

private lemma deriv_energyDensity (ε₀ μ₀ : ℝ) {E B : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {t : ℝ} {x : Fin 3 → ℝ}
    (hEt : DifferentiableAt ℝ (fun s => E s x) t)
    (hBt : DifferentiableAt ℝ (fun s => B s x) t) :
    deriv (fun s => energyDensity ε₀ μ₀ E B s x) t =
      ε₀ * (E t x ⬝ᵥ deriv (fun s => E s x) t) + μ₀⁻¹ * (B t x ⬝ᵥ deriv (fun s => B s x) t) := by
  have hEcomp : ∀ i : Fin 3, HasDerivAt (fun s => E s x i) (deriv (fun s => E s x) t i) t :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hEt.hasDerivAt
  have hBcomp : ∀ i : Fin 3, HasDerivAt (fun s => B s x i) (deriv (fun s => B s x) t i) t :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt
      t hBt.hasDerivAt
  have hE2 : DifferentiableAt ℝ (fun s => E s x ⬝ᵥ E s x) t := by
    simp_rw [dotProduct]
    exact (HasDerivAt.fun_sum fun i _ => (hEcomp i).mul (hEcomp i)).differentiableAt
  have hB2 : DifferentiableAt ℝ (fun s => B s x ⬝ᵥ B s x) t := by
    simp_rw [dotProduct]
    exact (HasDerivAt.fun_sum fun i _ => (hBcomp i).mul (hBcomp i)).differentiableAt
  have h : HasDerivAt (fun s => energyDensity ε₀ μ₀ E B s x)
      ((1 / 2 : ℝ) * (ε₀ * deriv (fun s => E s x ⬝ᵥ E s x) t +
        μ₀⁻¹ * deriv (fun s => B s x ⬝ᵥ B s x) t)) t :=
    ((hE2.hasDerivAt.const_mul ε₀).add (hB2.hasDerivAt.const_mul μ₀⁻¹)).const_mul (1 / 2 : ℝ)
  rw [h.deriv, deriv_dotProduct_self hEt, deriv_dotProduct_self hBt]
  ring

/-- **Poynting's differential theorem**:
Assuming Faraday's law `∇ × E = -∂B/∂t` and Ampère-Maxwell's law `∇ × B = μ₀ J + μ₀ ε₀ ∂E/∂t`,
the electromagnetic energy density `u` and Poynting vector `S` satisfy
`∂u/∂t + ∇ · S = -J · E`. -/
theorem poynting_differential (ε₀ μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0)
    {E B J : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {x : Fin 3 → ℝ}
    (hEx : DifferentiableAt ℝ (E t) x) (hBx : DifferentiableAt ℝ (B t) x)
    (hEt : DifferentiableAt ℝ (fun s => E s x) t) (hBt : DifferentiableAt ℝ (fun s => B s x) t)
    (hFaraday : curl (E t) x = -deriv (fun s => B s x) t)
    (hAmpere : curl (B t) x = μ₀ • J t x + (μ₀ * ε₀) • deriv (fun s => E s x) t) :
    deriv (fun s => energyDensity ε₀ μ₀ E B s x) t +
        divergence (poyntingVector μ₀ E B t) x =
      -(J t x ⬝ᵥ E t x) := by
  have hcross : DifferentiableAt ℝ (fun y => E t y ⨯₃ B t y) x := by
    rw [differentiableAt_pi]
    intro k
    fin_cases k
    · exact ((hasFDerivAt_component hEx 1).mul (hasFDerivAt_component hBx 2)).sub
        ((hasFDerivAt_component hEx 2).mul (hasFDerivAt_component hBx 1)) |>.differentiableAt
    · exact ((hasFDerivAt_component hEx 2).mul (hasFDerivAt_component hBx 0)).sub
        ((hasFDerivAt_component hEx 0).mul (hasFDerivAt_component hBx 2)) |>.differentiableAt
    · exact ((hasFDerivAt_component hEx 0).mul (hasFDerivAt_component hBx 1)).sub
        ((hasFDerivAt_component hEx 1).mul (hasFDerivAt_component hBx 0)) |>.differentiableAt
  rw [deriv_energyDensity ε₀ μ₀ hEt hBt]
  unfold poyntingVector
  rw [divergence_smul hcross, divergence_crossProduct hEx hBx, hFaraday, hAmpere]
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
    Fin.sum_univ_three]
  field_simp [hμ₀]
  ring

/-- **Poynting's integral theorem** over a 3D box `Icc a b`:
the rate of change of electromagnetic energy inside `Icc a b` plus the net outward
Poynting flux across the boundary faces equals `-∫_{Icc a b} J · E`. -/
theorem poynting_integral (ε₀ μ₀ : ℝ) (hμ₀ : μ₀ ≠ 0)
    {E B J : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {t : ℝ} {a b : Fin 3 → ℝ} (hle : a ≤ b)
    (hS_cont : ContinuousOn (poyntingVector μ₀ E B t) (Set.Icc a b))
    (hEx : ∀ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i), DifferentiableAt ℝ (E t) x)
    (hBx : ∀ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i), DifferentiableAt ℝ (B t) x)
    (hEt : ∀ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i),
      DifferentiableAt ℝ (fun s => E s x) t)
    (hBt : ∀ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i),
      DifferentiableAt ℝ (fun s => B s x) t)
    (hFaraday : ∀ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i),
      curl (E t) x = -deriv (fun s => B s x) t)
    (hAmpere : ∀ x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i),
      curl (B t) x = μ₀ • J t x + (μ₀ * ε₀) • deriv (fun s => E s x) t)
    (hu_int : IntegrableOn (fun x => deriv (fun s => energyDensity ε₀ μ₀ E B s x) t) (Set.Icc a b))
    (hdiv_int : IntegrableOn (fun x => divergence (poyntingVector μ₀ E B t) x) (Set.Icc a b)) :
    (∫ x in Set.Icc a b, deriv (fun s => energyDensity ε₀ μ₀ E B s x) t) +
        ∑ i : Fin 3,
          ((∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
              poyntingVector μ₀ E B t (Fin.insertNth i (b i) y) i) -
            ∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
              poyntingVector μ₀ E B t (Fin.insertNth i (a i) y) i) =
      ∫ x in Set.Icc a b, -(J t x ⬝ᵥ E t x) := by
  have hS_fderiv : ∀ x ∈ (Set.pi Set.univ fun i => Set.Ioo (a i) (b i)) \ ∅,
      HasFDerivAt (poyntingVector μ₀ E B t) (fderiv ℝ (poyntingVector μ₀ E B t) x) x := by
    intro x hx
    have hx' : x ∈ Set.pi Set.univ fun i => Set.Ioo (a i) (b i) := hx.1
    have hcross : DifferentiableAt ℝ (fun y => E t y ⨯₃ B t y) x := by
      rw [differentiableAt_pi]
      intro k
      fin_cases k
      · exact ((hasFDerivAt_component (hEx x hx') 1).mul
          (hasFDerivAt_component (hBx x hx') 2)).sub
          ((hasFDerivAt_component (hEx x hx') 2).mul
          (hasFDerivAt_component (hBx x hx') 1)) |>.differentiableAt
      · exact ((hasFDerivAt_component (hEx x hx') 2).mul
          (hasFDerivAt_component (hBx x hx') 0)).sub
          ((hasFDerivAt_component (hEx x hx') 0).mul
          (hasFDerivAt_component (hBx x hx') 2)) |>.differentiableAt
      · exact ((hasFDerivAt_component (hEx x hx') 0).mul
          (hasFDerivAt_component (hBx x hx') 1)).sub
          ((hasFDerivAt_component (hEx x hx') 1).mul
          (hasFDerivAt_component (hBx x hx') 0)) |>.differentiableAt
    exact (hcross.const_smul μ₀⁻¹).hasFDerivAt
  have hdiv_thm :
      (∫ x in Set.Icc a b, divergence (poyntingVector μ₀ E B t) x) =
        ∑ i : Fin 3,
          ((∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
              poyntingVector μ₀ E B t (Fin.insertNth i (b i) y) i) -
            ∫ y in Set.Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
              poyntingVector μ₀ E B t (Fin.insertNth i (a i) y) i) := by
    simpa [divergence] using
      MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable a b hle
        (poyntingVector μ₀ E B t) (fderiv ℝ (poyntingVector μ₀ E B t))
        ∅ Set.countable_empty hS_cont hS_fderiv hdiv_int
  rw [← hdiv_thm, ← MeasureTheory.integral_add hu_int hdiv_int]
  have hset : (Set.Icc a b : Set (Fin 3 → ℝ)) =ᵐ[volume]
      Set.pi Set.univ fun i => Set.Ioo (a i) (b i) := by
    rw [MeasureTheory.volume_pi]
    exact (MeasureTheory.Measure.univ_pi_Ioo_ae_eq_Icc
      (μ := fun _ : Fin 3 => (volume : Measure ℝ))).symm
  rw [MeasureTheory.setIntegral_congr_set hset, MeasureTheory.setIntegral_congr_set hset]
  refine MeasureTheory.setIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ => measurableSet_Ioo) fun x hx => ?_
  exact poynting_differential ε₀ μ₀ hμ₀ (hEx x hx) (hBx x hx) (hEt x hx) (hBt x hx)
    (hFaraday x hx) (hAmpere x hx)

end PoyntingTheorem
