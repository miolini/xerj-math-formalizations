module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace HelmholtzVortex

open Real Matrix Filter
open scoped BigOperators

/-! ### 3D Vector Calculus Primitives -/

/-- Partial derivative `∂f/∂xᵢ` on `ℝ³`. -/
noncomputable def partialDeriv (f : (Fin 3 → ℝ) → ℝ) (i : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Divergence `∇·v` on `ℝ³`. -/
noncomputable def div (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, partialDeriv (fun y => v y i) i x

/-- Curl `∇ × v` on `ℝ³`. -/
noncomputable def curl (v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv (fun y => v y 2) 1 x - partialDeriv (fun y => v y 1) 2 x,
    partialDeriv (fun y => v y 0) 2 x - partialDeriv (fun y => v y 2) 0 x,
    partialDeriv (fun y => v y 1) 0 x - partialDeriv (fun y => v y 0) 1 x]

/-- Gradient `∇h` on `ℝ³`. -/
noncomputable def grad (h : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => partialDeriv h i x

/-- Advection `(u·∇)v` on `ℝ³`. -/
noncomputable def advect (u v : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j : Fin 3, u x j * partialDeriv (fun y => v y i) j x

lemma partialDeriv_add {f g : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y => f y + g y) i x = partialDeriv f i x + partialDeriv g i x := by
  unfold partialDeriv
  change fderiv ℝ (f + g) x (Pi.single i 1) = _
  rw [fderiv_add hf hg]
  simp

lemma partialDeriv_sub {f g : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y => f y - g y) i x = partialDeriv f i x - partialDeriv g i x := by
  unfold partialDeriv
  change fderiv ℝ (f - g) x (Pi.single i 1) = _
  rw [fderiv_sub hf hg]
  simp

lemma partialDeriv_mul {f g : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partialDeriv (fun y => f y * g y) i x =
      partialDeriv f i x * g x + f x * partialDeriv g i x := by
  unfold partialDeriv
  change fderiv ℝ (f * g) x (Pi.single i 1) = _
  rw [fderiv_mul hf hg]
  simp
  ring

lemma partialDeriv_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → ℝ}
    {k : Fin 3} {x : Fin 3 → ℝ} (hf : ∀ j ∈ s, DifferentiableAt ℝ (f j) x) :
    partialDeriv (fun y => ∑ j ∈ s, f j y) k x = ∑ j ∈ s, partialDeriv (f j) k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [partialDeriv]
  | @insert a s ha ih =>
    have ha_d := hf a (Finset.mem_insert_self a s)
    have hs_d : DifferentiableAt ℝ (fun y => ∑ j ∈ s, f j y) x :=
      DifferentiableAt.fun_sum fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun y => ∑ j ∈ insert a s, f j y) = fun y => f a y + ∑ j ∈ s, f j y := by
      ext y; exact Finset.sum_insert ha
    rw [heq, partialDeriv_add ha_d hs_d, Finset.sum_insert ha,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

lemma partialDeriv_comm {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiff ℝ 2 f) (i j : Fin 3) :
    partialDeriv (partialDeriv f i) j x = partialDeriv (partialDeriv f j) i x := by
  unfold partialDeriv
  have hf_diff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) x
  have h1 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single i 1)) x (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
    rw [fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun y => fderiv ℝ f y (Pi.single j 1)) x (Pi.single i 1) =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    rw [fderiv_clm_apply hf_diff (differentiableAt_const _)]
    simp
  rw [h1, h2]
  exact ((hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)).eq (Pi.single j 1) (Pi.single i 1)

lemma curl_grad_eq_zero {h : (Fin 3 → ℝ) → ℝ} (hh : ContDiff ℝ 2 h) (x : Fin 3 → ℝ) :
    curl (grad h) x = 0 := by
  ext k
  fin_cases k <;>
  · simp [curl, grad]
    rw [partialDeriv_comm hh]
    ring

/-! ### Helmholtz's First Theorem (Solenoidality of Vorticity and Flux Conservation) -/

/-- **Helmholtz's first theorem (solenoidality)**: `∇ · (∇ × v) = 0` for any `C²` velocity field `v`. -/
theorem div_curl_eq_zero {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hv : ContDiff ℝ 2 v)
    (x : Fin 3 → ℝ) :
    div (curl v) x = 0 := by
  have hv_comp : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => v y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hv
  have h_diff : ∀ i j : Fin 3, DifferentiableAt ℝ (partialDeriv (fun y => v y i) j) x := by
    intro i j
    have hd := ((hv_comp i).fderiv_right (m := 1) (by decide)).differentiable (by decide) x
    exact hd.clm_apply (differentiableAt_const _)
  unfold div
  rw [Fin.sum_univ_three]
  simp only [curl, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [partialDeriv_sub (h_diff 2 1) (h_diff 1 2),
      partialDeriv_sub (h_diff 0 2) (h_diff 2 0),
      partialDeriv_sub (h_diff 1 0) (h_diff 0 1),
      partialDeriv_comm (hv_comp 2) 1 0,
      partialDeriv_comm (hv_comp 1) 2 0,
      partialDeriv_comm (hv_comp 0) 2 1]
  ring

/-- **Helmholtz's first theorem (vortex-tube flux conservation)**:
For any vortex tube `Ω` bounded by two cross-sections `S₁, S₂` and lateral surface `S_side`
(where `ω · n = 0` on `S_side`), if the divergence theorem holds on `Ω` for `ω = curl v`,
then the vortex flux is constant along the tube: `∫_{S₁} ω · n = ∫_{S₂} ω · n`. -/
theorem helmholtz_first_flux_conservation {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    (hv : ContDiff ℝ 2 v) (μ : MeasureTheory.Measure (Fin 3 → ℝ)) (Ω : Set (Fin 3 → ℝ))
    (flux₁ flux₂ flux_side : ℝ)
    (h_div_thm : flux₂ - flux₁ + flux_side = ∫ x in Ω, div (curl v) x ∂μ)
    (h_side : flux_side = 0) :
    flux₁ = flux₂ := by
  have h0 : (∫ x in Ω, div (curl v) x ∂μ) = 0 := by
    simp [div_curl_eq_zero hv]
  linarith

/-! ### Vorticity Transport Equation -/

/-- Vector calculus identity for advection:
`∇ × ((v·∇)v) = (v·∇)ω - (ω·∇)v + (∇·v) ω` where `ω = ∇ × v`. -/
theorem curl_advect_self {v : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hv : ContDiff ℝ 2 v)
    (x : Fin 3 → ℝ) :
    curl (advect v v) x =
      advect v (curl v) x - advect (curl v) v x + div v x • curl v x := by
  have hv_comp : ∀ i : Fin 3, ContDiff ℝ 2 (fun y => v y i) := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.comp hv
  have hv_d : ∀ i : Fin 3, DifferentiableAt ℝ (fun y => v y i) x := fun i =>
    (hv_comp i).differentiable (by decide) x
  have hpd_d : ∀ i j : Fin 3, DifferentiableAt ℝ (partialDeriv (fun y => v y i) j) x := by
    intro i j
    have hd := ((hv_comp i).fderiv_right (m := 1) (by decide)).differentiable (by decide) x
    exact hd.clm_apply (differentiableAt_const _)
  have hadv_d : ∀ i k : Fin 3,
      partialDeriv (fun y => advect v v y i) k x =
        ∑ j : Fin 3, (partialDeriv (fun y => v y j) k x * partialDeriv (fun y => v y i) j x +
          v x j * partialDeriv (partialDeriv (fun y => v y i) j) k x) := by
    intro i k
    unfold advect
    rw [partialDeriv_sum Finset.univ
      (f := fun j y => v y j * partialDeriv (fun z => v z i) j y)
      fun j _ => (hv_d j).mul (hpd_d i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact partialDeriv_mul (hv_d j) (hpd_d i j)
  ext m
  fin_cases m
  · dsimp
    simp only [curl, Matrix.cons_val_zero]
    rw [hadv_d 2 1, hadv_d 1 2]
    simp only [advect, curl, div, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_sub (hpd_d 2 1) (hpd_d 1 2),
        partialDeriv_sub (hpd_d 2 1) (hpd_d 1 2),
        partialDeriv_sub (hpd_d 2 1) (hpd_d 1 2)]
    rw [partialDeriv_comm (hv_comp 2) 0 1, partialDeriv_comm (hv_comp 1) 0 2,
        partialDeriv_comm (hv_comp 2) 2 1, partialDeriv_comm (hv_comp 1) 1 2]
    ring
  · dsimp
    simp only [curl, Matrix.cons_val_one]
    rw [hadv_d 0 2, hadv_d 2 0]
    simp only [advect, curl, div, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_sub (hpd_d 0 2) (hpd_d 2 0),
        partialDeriv_sub (hpd_d 0 2) (hpd_d 2 0),
        partialDeriv_sub (hpd_d 0 2) (hpd_d 2 0)]
    rw [partialDeriv_comm (hv_comp 0) 0 2, partialDeriv_comm (hv_comp 2) 1 0,
        partialDeriv_comm (hv_comp 0) 1 2, partialDeriv_comm (hv_comp 2) 2 0]
    ring
  · dsimp
    simp only [curl, Matrix.cons_val]
    rw [hadv_d 1 0, hadv_d 0 1]
    simp only [advect, curl, div, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    rw [partialDeriv_sub (hpd_d 1 0) (hpd_d 0 1),
        partialDeriv_sub (hpd_d 1 0) (hpd_d 0 1),
        partialDeriv_sub (hpd_d 1 0) (hpd_d 0 1)]
    rw [partialDeriv_comm (hv_comp 1) 1 0, partialDeriv_comm (hv_comp 0) 2 1,
        partialDeriv_comm (hv_comp 1) 2 0, partialDeriv_comm (hv_comp 0) 0 1]
    ring

/-- **Vorticity transport equation**:
For a 3D incompressible (`∇·v = 0`) inviscid barotropic flow satisfying Euler's equation
`∂v/∂t + (v·∇)v = -∇h`, the vorticity `ω = ∇ × v` satisfies
`∂ω/∂t + (v·∇)ω = (ω·∇)v`. -/
theorem vorticity_transport_equation
    {v : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {v_t : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ω_t : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {h : ℝ → (Fin 3 → ℝ) → ℝ}
    (hv_c2 : ∀ t, ContDiff ℝ 2 (v t))
    (hh_c2 : ∀ t, ContDiff ℝ 2 (h t))
    (h_incomp : ∀ t x, div (v t) x = 0)
    (h_euler : ∀ t x, v_t t x + advect (v t) (v t) x = -grad (h t) x)
    (h_curl_t : ∀ t x, ω_t t x = curl (v_t t) x)
    (h_curl_lin : ∀ t x, curl (fun y => v_t t y + advect (v t) (v t) y) x =
      curl (v_t t) x + curl (advect (v t) (v t)) x)
    (h_curl_neg : ∀ t x, curl (fun y => -grad (h t) y) x = -curl (grad (h t)) x)
    (t : ℝ) (x : Fin 3 → ℝ) :
    ω_t t x + advect (v t) (curl (v t)) x = advect (curl (v t)) (v t) x := by
  have h1 : curl (fun y => v_t t y + advect (v t) (v t) y) x =
      curl (fun y => -grad (h t) y) x := by
    have heq : (fun y => v_t t y + advect (v t) (v t) y) = fun y => -grad (h t) y := by
      ext y i; exact congrFun (h_euler t y) i
    rw [heq]
  rw [h_curl_lin, h_curl_neg, curl_grad_eq_zero (hh_c2 t) x, neg_zero,
    ← h_curl_t, curl_advect_self (hv_c2 t) x, h_incomp t x, zero_smul, add_zero] at h1
  ext i
  have hi := congrFun h1 i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
  linarith

/-! ### Helmholtz's Second & Third Theorems (Cauchy's Vorticity Formula) -/

/-- **Cauchy's vorticity formula (Helmholtz's second and third theorems)**:
If `w(t) = ω(t, Φ(t, X))` and `u(t) = F(t, X) *ᵥ ω₀(X)` both satisfy the linear ODE
`dy/dt = Dv(t) *ᵥ y(t)` on `[0, T]` with the same initial value `w(0) = u(0) = ω₀(X)`
(where `Dv(t)` has entries bounded by `C`), then `ω(t, Φ(t, X)) = F(t, X) *ᵥ ω₀(X)`
for all `t ∈ [0, T]`. -/
theorem cauchy_vorticity_formula {T C : ℝ} (hC : 0 ≤ C)
    {w u : ℝ → Fin 3 → ℝ} {Dv : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hw : ∀ t, ∀ i : Fin 3, HasDerivAt (fun s => w s i) ((Dv t *ᵥ w t) i) t)
    (hu : ∀ t, ∀ i : Fin 3, HasDerivAt (fun s => u s i) ((Dv t *ᵥ u t) i) t)
    (h_bdd : ∀ t ∈ Set.Icc 0 T, ∀ i j : Fin 3, |Dv t i j| ≤ C)
    (h0 : w 0 = u 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    w t = u t := by
  let y : ℝ → Fin 3 → ℝ := fun s => w s - u s
  have hy0 : y 0 = 0 := by simp [y, h0]
  have hy_deriv : ∀ s, ∀ i : Fin 3, HasDerivAt (fun r => y r i) ((Dv s *ᵥ y s) i) s := by
    intro s i
    have hsub := (hw s i).sub (hu s i)
    refine hsub.congr_deriv ?_
    simp only [y, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply]
    ring
  let M : ℝ := 3 * C
  have hM : 0 ≤ M := by positivity
  let g : ℝ → ℝ := fun s => Real.exp (-2 * M * s) * (y s ⬝ᵥ y s)
  have hg_deriv : ∀ s ∈ Set.Icc 0 T,
      HasDerivAt g (Real.exp (-2 * M * s) *
        (2 * (y s ⬝ᵥ (Dv s *ᵥ y s)) - 2 * M * (y s ⬝ᵥ y s))) s := by
    intro s _
    have hexp : HasDerivAt (fun r => Real.exp (-2 * M * r))
        (Real.exp (-2 * M * s) * (-2 * M)) s := by
      simpa using ((hasDerivAt_id s).const_mul (-2 * M)).exp
    have hdot : HasDerivAt (fun r => y r ⬝ᵥ y r) (2 * (y s ⬝ᵥ (Dv s *ᵥ y s))) s := by
      have hd : HasDerivAt (fun r => ∑ i : Fin 3, y r i * y r i)
          (∑ i : Fin 3, ((Dv s *ᵥ y s) i * y s i + y s i * (Dv s *ᵥ y s) i)) s :=
        HasDerivAt.fun_sum fun i _ => (hy_deriv s i).mul (hy_deriv s i)
      refine hd.congr_deriv ?_
      simp only [dotProduct, Fin.sum_univ_three]
      ring
    have hmul := hexp.mul hdot
    refine hmul.congr_deriv ?_
    ring
  have hg_nonpos : ∀ s ∈ Set.Icc 0 T, deriv g s ≤ 0 := by
    intro s hs
    rw [(hg_deriv s hs).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    have h_cs : |y s ⬝ᵥ (Dv s *ᵥ y s)| ≤ M * (y s ⬝ᵥ y s) := by
      have h_entry : ∀ i j : Fin 3, |y s i * Dv s i j * y s j| ≤
          C * ((y s i ^ 2 + y s j ^ 2) / 2) := by
        intro i j
        have hDv := h_bdd s hs i j
        have h_abs : |y s i * Dv s i j * y s j| = |Dv s i j| * (|y s i| * |y s j|) := by
          rw [abs_mul, abs_mul]; ring
        rw [h_abs]
        have h_amgm : |y s i| * |y s j| ≤ (y s i ^ 2 + y s j ^ 2) / 2 := by
          nlinarith [sq_nonneg (|y s i| - |y s j|), sq_abs (y s i), sq_abs (y s j)]
        calc |Dv s i j| * (|y s i| * |y s j|)
            ≤ C * (|y s i| * |y s j|) := mul_le_mul_of_nonneg_right hDv (by positivity)
          _ ≤ C * ((y s i ^ 2 + y s j ^ 2) / 2) := mul_le_mul_of_nonneg_left h_amgm hC
      have hsum_eq : y s ⬝ᵥ (Dv s *ᵥ y s) =
          ∑ i : Fin 3, ∑ j : Fin 3, y s i * Dv s i j * y s j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsum_eq]
      calc |∑ i : Fin 3, ∑ j : Fin 3, y s i * Dv s i j * y s j|
          ≤ ∑ i : Fin 3, |∑ j : Fin 3, y s i * Dv s i j * y s j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |y s i * Dv s i j * y s j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, C * ((y s i ^ 2 + y s j ^ 2) / 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h_entry i j
        _ = M * (y s ⬝ᵥ y s) := by
          simp only [M, dotProduct, Fin.sum_univ_three]
          ring
    linarith [(abs_le.mp h_cs).2]
  have hg0 : g 0 = 0 := by simp [g, hy0]
  have hg_le : g t ≤ 0 := by
    refine image_le_of_deriv_right_le_deriv_boundary
      (f := g)
      (f' := fun s => Real.exp (-2 * M * s) *
        (2 * (y s ⬝ᵥ (Dv s *ᵥ y s)) - 2 * M * (y s ⬝ᵥ y s)))
      (a := 0) (b := T)
      (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hg_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (B := fun _ => 0) (B' := fun _ => 0)
      hg0.le continuousOn_const
      (fun s _ => (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt)
      (fun s hs => ?_) ht
    have hns := hg_nonpos s ⟨hs.1, hs.2.le⟩
    rwa [(hg_deriv s ⟨hs.1, hs.2.le⟩).deriv] at hns
  have hg_nonneg : 0 ≤ g t := mul_nonneg (Real.exp_pos _).le (by
    simp only [dotProduct, Fin.sum_univ_three]
    nlinarith [mul_self_nonneg (y t 0), mul_self_nonneg (y t 1), mul_self_nonneg (y t 2)])
  have hg_eq : g t = 0 := le_antisymm hg_le hg_nonneg
  have hdot0 : y t ⬝ᵥ y t = 0 := (mul_eq_zero.mp hg_eq).resolve_left (Real.exp_pos _).ne'
  have hy_t : y t = 0 := by
    ext i
    simp only [dotProduct, Fin.sum_univ_three] at hdot0
    fin_cases i <;> dsimp <;>
      nlinarith [mul_self_nonneg (y t 0), mul_self_nonneg (y t 1), mul_self_nonneg (y t 2)]
  exact sub_eq_zero.mp hy_t

/-- **Helmholtz's third theorem (vortex-line freezing)**:
If `ω(t, Φ(t, X)) = D_X Φ(t, X) *ᵥ ω₀(X)` (Cauchy's vorticity formula) and a material curve
`X(s)` is initially tangent to `ω₀` (`X'(s) = λ • ω₀(X(s))`), then the advected curve
`s ↦ Φ(t, X(s))` is tangent to `ω(t, ·)` with the same scalar factor `λ`. -/
theorem vortex_line_freezing
    {Φ : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {ω : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)} {ω₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ)}
    {X_curve : ℝ → Fin 3 → ℝ} {t s lam : ℝ}
    (h_cauchy : ω t (Φ t (X_curve s)) =
      LinearMap.toMatrix' (fderiv ℝ (Φ t) (X_curve s)).toLinearMap *ᵥ ω₀ (X_curve s))
    (h_tang : ∀ i : Fin 3, HasDerivAt (fun r => X_curve r i) (lam * ω₀ (X_curve s) i) s)
    (hΦ_diff : DifferentiableAt ℝ (Φ t) (X_curve s)) :
    HasDerivAt (fun r => Φ t (X_curve r)) (lam • ω t (Φ t (X_curve s))) s := by
  have hX_deriv : HasDerivAt X_curve (lam • ω₀ (X_curve s)) s := by
    have hfd : HasFDerivAt X_curve
        (ContinuousLinearMap.pi fun i =>
          ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (lam * ω₀ (X_curve s) i)) s :=
      hasFDerivAt_pi.mpr fun i => (h_tang i).hasFDerivAt
    exact hfd.hasDerivAt.congr_deriv (by ext i; simp [smul_eq_mul])
  have hcomp := hΦ_diff.hasFDerivAt.comp_hasDerivAt s hX_deriv
  refine hcomp.congr_deriv ?_
  rw [h_cauchy]
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  have h_sum : lam • ω₀ (X_curve s) =
      ∑ j : Fin 3, (lam * ω₀ (X_curve s) j) • Pi.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  rw [h_sum]
  change (fderiv ℝ (Φ t) (X_curve s)).toLinearMap
      (∑ j : Fin 3, (lam * ω₀ (X_curve s) j) • Pi.single j (1 : ℝ)) i = _
  rw [map_sum]
  simp [map_smul, Finset.sum_apply, LinearMap.toMatrix'_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

end HelmholtzVortex
