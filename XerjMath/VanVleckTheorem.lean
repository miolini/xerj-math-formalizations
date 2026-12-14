module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Jacobi's Determinant Derivative Formula and Van Vleck's Theorem

Formalization of:
1. **Jacobi's determinant derivative formula** (`hasDerivAt_det_adjugate`, `jacobi_det_deriv`):
   for a differentiable family of matrices `A : ℝ → Matrix (Fin n) (Fin n) ℝ`,
   `(d/dt) det A(t) = tr(adj(A(t)) A'(t))`, and when `A(t)` is invertible,
   `(d/dt) det A(t) = det A(t) · tr(A(t)⁻¹ A'(t))`.
2. **Van Vleck's theorem** (`van_vleck_continuity`):
   for a `C³` solution `S(q, q₀, t)` of the Hamilton-Jacobi equation
   `∂_t S + (1/2) ‖∇_q S‖² + V(q) = 0`
   with invertible mixed Hessian `M_{ij} = -∂²S / (∂q_i ∂q_{0,j})`, the Van Vleck
   determinant `D = det M` satisfies the continuity equation
   `∂_t D + ∑_i ∂_{q_i} (D · ∂_{q_i} S) = 0`.
-/

noncomputable section

open Matrix Finset Filter Topology

public section

namespace VanVleckTheorem

section JacobiFormula

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) {t₀ : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t₀) :
    HasDerivAt (fun t => ∏ i ∈ s, f i t)
      (∑ j ∈ s, f' j * ∏ i ∈ s.erase j, f i t₀) t₀ := by
  induction s using Finset.induction with
  | empty =>
    simp [hasDerivAt_const]
  | @insert a s ha ih =>
    have hfa : HasDerivAt (f a) (f' a) t₀ := hf a (mem_insert_self a s)
    have hfs : HasDerivAt (fun t => ∏ i ∈ s, f i t)
        (∑ j ∈ s, f' j * ∏ i ∈ s.erase j, f i t₀) t₀ :=
      ih fun i hi => hf i (mem_insert_of_mem hi)
    have hprod := hfa.mul hfs
    have hfn : (fun t => ∏ i ∈ insert a s, f i t) = fun t => f a t * ∏ i ∈ s, f i t := by
      ext t; rw [prod_insert ha]
    rw [hfn]
    convert hprod using 1
    rw [sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    refine sum_congr rfl fun j hj => ?_
    have hne : a ≠ j := fun h => ha (h ▸ hj)
    rw [erase_insert_of_ne hne, prod_insert (fun h => ha (mem_of_mem_erase h))]
    ring

private lemma det_updateCol_eq_sum_adjugate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (v : Fin n → ℝ) :
    (A.updateCol j v).det = ∑ k : Fin n, v k * A.adjugate j k := by
  have h1 : (A.updateCol j v).det = ((A.updateCol j v)ᵀ).det := (det_transpose _).symm
  have htr : (A.updateCol j v)ᵀ = Aᵀ.updateRow j v := by
    ext r c
    by_cases hr : r = j <;> simp [hr]
  have hv : v = ∑ k ∈ (univ : Finset (Fin n)), v k • Pi.single k (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h_sum_row : ∀ s : Finset (Fin n),
      (Aᵀ.updateRow j (∑ k ∈ s, v k • Pi.single k (1 : ℝ))).det =
        ∑ k ∈ s, (Aᵀ.updateRow j (v k • Pi.single k (1 : ℝ))).det := by
    intro s
    induction s using Finset.induction with
    | empty =>
      simp only [sum_empty]
      rw [← zero_smul ℝ (0 : Fin n → ℝ), det_updateRow_smul]
      simp
    | @insert k s hk ih =>
      rw [sum_insert hk, det_updateRow_add, ih, sum_insert hk]
  conv_lhs => rw [h1, htr, hv, h_sum_row univ]
  refine sum_congr rfl fun k _ => ?_
  rw [det_updateRow_smul, ← adjugate_apply, ← adjugate_transpose]
  rfl

/-- **Jacobi's determinant derivative formula (adjugate form)**:
for a differentiable matrix family `A : ℝ → Matrix (Fin n) (Fin n) ℝ`,
`(d/dt) det A(t) = tr(adj(A(t)) A'(t))`. -/
theorem hasDerivAt_det_adjugate {n : ℕ}
    (A A' : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun t => A t i j) (A' t₀ i j) t₀) :
    HasDerivAt (fun t => (A t).det) (Matrix.trace ((A t₀).adjugate * A' t₀)) t₀ := by
  have h_sum : HasDerivAt
      (fun t => ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A t (σ i) i)
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          ∑ j : Fin n, A' t₀ (σ j) j * ∏ i ∈ univ.erase j, A t₀ (σ i) i)
      t₀ := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    exact (hasDerivAt_finset_prod univ (fun i t => A t (σ i) i)
      (fun i => A' t₀ (σ i) i) fun i _ => hA (σ i) i).const_mul _
  have h_det_fn : (fun t => (A t).det) = fun t =>
      ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, A t (σ i) i := by
    ext t
    rw [det_apply]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Units.smul_def, zsmul_eq_mul]
  rw [h_det_fn]
  convert h_sum using 1
  have h_swap : (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, A' t₀ (σ j) j * ∏ i ∈ univ.erase j, A t₀ (σ i) i) =
      ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (A' t₀ (σ j) j * ∏ i ∈ univ.erase j, A t₀ (σ i) i) := by
    simp_rw [mul_sum]
    exact sum_comm
  rw [h_swap]
  have h_col : ∀ j : Fin n,
      (∑ σ : Equiv.Perm (Fin n),
        (Equiv.Perm.sign σ : ℝ) *
          (A' t₀ (σ j) j * ∏ i ∈ univ.erase j, A t₀ (σ i) i)) =
      ((A t₀).updateCol j (fun k => A' t₀ k j)).det := by
    intro j
    rw [det_apply]
    refine sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    congr 1
    rw [← mul_prod_erase univ (fun i => (A t₀).updateCol j (fun k => A' t₀ k j) (σ i) i) (mem_univ j)]
    congr 1
    · simp
    · refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := ne_of_mem_erase hi
      simp [hne]
  simp_rw [h_col, det_updateCol_eq_sum_adjugate]
  dsimp [Matrix.trace, Matrix.diag]
  simp_rw [Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  refine sum_congr rfl fun k _ => ?_
  ring

/-- **Jacobi's determinant derivative formula**:
when `A(t₀)` is invertible (`IsUnit (A t₀).det`),
`(d/dt) det A(t) = det A(t) · tr(A(t)⁻¹ A'(t))`. -/
theorem jacobi_det_deriv {n : ℕ}
    (A A' : ℝ → Matrix (Fin n) (Fin n) ℝ) {t₀ : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun t => A t i j) (A' t₀ i j) t₀)
    (hinv : IsUnit (A t₀).det) :
    HasDerivAt (fun t => (A t).det)
      ((A t₀).det * Matrix.trace ((A t₀)⁻¹ * A' t₀)) t₀ := by
  have h := hasDerivAt_det_adjugate A A' hA
  convert h using 1
  have hadj : (A t₀).adjugate = (A t₀).det • (A t₀)⁻¹ := by
    have hmul : A t₀ * (A t₀)⁻¹ = 1 := mul_nonsing_inv _ hinv
    have h1 := adjugate_mul (A t₀)
    have h2 : (A t₀).adjugate * (A t₀ * (A t₀)⁻¹) =
        ((A t₀).det • (1 : Matrix (Fin n) (Fin n) ℝ)) * (A t₀)⁻¹ := by
      rw [← mul_assoc, h1, smul_mul_assoc, one_mul]
    rwa [hmul, mul_one, smul_mul_assoc, one_mul] at h2
  rw [hadj, smul_mul_assoc, trace_smul, smul_eq_mul]

end JacobiFormula

section VanVleck

/-- Coordinate direction `∂_{q_i}` in `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def eqDir {n : ℕ} (i : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
  (Pi.single i 1, 0, 0)

/-- Coordinate direction `∂_{q_{0,j}}` in `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def eq0Dir {n : ℕ} (j : Fin n) : (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
  (0, Pi.single j 1, 0)

/-- Time direction `∂_t` in `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`. -/
def etDir {n : ℕ} : (Fin n → ℝ) × (Fin n → ℝ) × ℝ :=
  (0, 0, 1)

private lemma contDiff_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m : ℕ∞} (hf : ContDiff ℝ (m + 1) f) (u : E) :
    ContDiff ℝ m (fun p => fderiv ℝ f p u) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

private lemma hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : Differentiable ℝ f) (p e : E) :
    HasDerivAt (fun s : ℝ => f (p + s • e)) (fderiv ℝ f p e) 0 := by
  have hline : HasDerivAt (fun s : ℝ => p + s • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add p
  have hcomp := (hf (p + 0 • e)).hasFDerivAt.comp_hasDerivAt 0 hline
  convert hcomp using 1
  · rfl
  · simp

private lemma fderiv_second_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (p u w : E) :
    fderiv ℝ (fun x => fderiv ℝ f x u) p w =
      fderiv ℝ (fun x => fderiv ℝ f x w) p u := by
  have h_diff : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable (by decide) p
  have h1 : fderiv ℝ (fun x => fderiv ℝ f x u) p w = (fderiv ℝ (fderiv ℝ f) p w) u := by
    have hd : HasFDerivAt (fun x => fderiv ℝ f x u) ((fderiv ℝ (fderiv ℝ f) p).flip u) p :=
      (h_diff.hasFDerivAt.clm_apply (hasFDerivAt_const u p)).congr_fderiv (by ext v; simp)
    simpa using congrArg (fun L => L w) hd.fderiv
  have h2 : fderiv ℝ (fun x => fderiv ℝ f x w) p u = (fderiv ℝ (fderiv ℝ f) p u) w := by
    have hd : HasFDerivAt (fun x => fderiv ℝ f x w) ((fderiv ℝ (fderiv ℝ f) p).flip w) p :=
      (h_diff.hasFDerivAt.clm_apply (hasFDerivAt_const w p)).congr_fderiv (by ext v; simp)
    simpa using congrArg (fun L => L u) hd.fderiv
  rw [h1, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq w u

private lemma differentiable_finset_prod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    Differentiable ℝ (fun p => ∏ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction with
  | empty => simp [differentiable_const]
  | @insert a s ha ih =>
    have hfn : (fun p => ∏ i ∈ insert a s, f i p) = fun p => f a p * ∏ i ∈ s, f i p := by
      ext p; rw [prod_insert ha]
    rw [hfn]
    exact (hf a (mem_insert_self a s)).mul (ih fun i hi => hf i (mem_insert_of_mem hi))

/-- **Van Vleck's Theorem**:
For a `C³` solution `S(q, q₀, t)` (uncurried on `(Fin n → ℝ) × (Fin n → ℝ) × ℝ`)
of the Hamilton-Jacobi equation `∂_t S + (1/2) ∑_i (∂_{q_i} S)² + V(q) = 0`
in a neighborhood of `p₀ = (q, q₀, t)`, if the mixed Hessian `M_{ij} = -∂²S / (∂q_i ∂q_{0,j})`
is invertible at `p₀`, then the Van Vleck determinant `D = det M` satisfies
the continuity equation `∂_t D + ∑_i ∂_{q_i} (D · ∂_{q_i} S) = 0`. -/
theorem van_vleck_continuity {n : ℕ}
    (S : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ)
    (V : (Fin n → ℝ) → ℝ)
    (p₀ : (Fin n → ℝ) × (Fin n → ℝ) × ℝ)
    (hS : ContDiff ℝ 3 S)
    (hHJ : ∀ᶠ p in nhds p₀,
      fderiv ℝ S p etDir +
        (1 / 2 : ℝ) * ∑ i : Fin n, (fderiv ℝ S p (eqDir i)) ^ 2 + V p.1 = 0) :
    let v : Fin n → ((Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ) := fun i p => fderiv ℝ S p (eqDir i)
    let M : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → Matrix (Fin n) (Fin n) ℝ := fun p i j =>
      -(fderiv ℝ (fun x => fderiv ℝ S x (eqDir i)) p (eq0Dir j))
    let D : (Fin n → ℝ) × (Fin n → ℝ) × ℝ → ℝ := fun p => (M p).det
    IsUnit (M p₀).det →
      fderiv ℝ D p₀ etDir +
        ∑ i : Fin n, fderiv ℝ (fun p => D p * v i p) p₀ (eqDir i) = 0 := by
  intro v M D hinv
  have hS2 : ContDiff ℝ 2 S := hS.of_le (by norm_num)
  have hS1 : ContDiff ℝ 1 S := hS.of_le (by norm_num)
  have hS_diff : Differentiable ℝ S := hS1.differentiable (by decide)
  have h_df_cont2 : ∀ u, ContDiff ℝ 2 (fun p => fderiv ℝ S p u) :=
    fun u => contDiff_fderiv_apply (m := 2) hS u
  have h_df_diff : ∀ u, Differentiable ℝ (fun p => fderiv ℝ S p u) :=
    fun u => ((h_df_cont2 u).of_le (m := 1) (by norm_num)).differentiable (by decide)
  have h_ddf_cont1 : ∀ u w, ContDiff ℝ 1 (fun p => fderiv ℝ (fun x => fderiv ℝ S x u) p w) :=
    fun u w => contDiff_fderiv_apply (m := 1) (h_df_cont2 u) w
  have h_ddf_diff : ∀ u w, Differentiable ℝ (fun p => fderiv ℝ (fun x => fderiv ℝ S x u) p w) :=
    fun u w => (h_ddf_cont1 u w).differentiable (by decide)
  -- Step 1: Differentiate HJ along `eq0Dir j` in a neighborhood of `p₀` (eliminating `V`)
  have hHJ_q0 : ∀ j : Fin n, ∀ᶠ p in nhds p₀,
      fderiv ℝ (fun x => fderiv ℝ S x etDir) p (eq0Dir j) +
        ∑ k : Fin n, fderiv ℝ S p (eqDir k) *
          fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p (eq0Dir j) = 0 := by
    intro j
    filter_upwards [hHJ.eventually_nhds] with p hp
    have h_zero_line : ∀ᶠ s : ℝ in nhds 0,
        fderiv ℝ S (p + s • eq0Dir j) etDir +
          (1 / 2 : ℝ) * ∑ k : Fin n, (fderiv ℝ S (p + s • eq0Dir j) (eqDir k)) ^ 2 +
          V p.1 = 0 := by
      have h_tend : Tendsto (fun s : ℝ => p + s • eq0Dir j) (nhds 0) (nhds p) := by
        have hc : ContinuousAt (fun s : ℝ => p + s • eq0Dir j) 0 :=
          (((continuous_id (X := ℝ)).smul continuous_const).const_add p).continuousAt
        rw [ContinuousAt, zero_smul, add_zero] at hc
        exact hc
      filter_upwards [h_tend.eventually hp] with s hs
      simpa [eq0Dir] using hs
    have h_deriv_line : HasDerivAt
        (fun s : ℝ => fderiv ℝ S (p + s • eq0Dir j) etDir +
          (1 / 2 : ℝ) * ∑ k : Fin n, (fderiv ℝ S (p + s • eq0Dir j) (eqDir k)) ^ 2 + V p.1)
        (fderiv ℝ (fun x => fderiv ℝ S x etDir) p (eq0Dir j) +
          ∑ k : Fin n, fderiv ℝ S p (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p (eq0Dir j)) 0 := by
      have ht : HasDerivAt (fun s : ℝ => fderiv ℝ S (p + s • eq0Dir j) etDir)
          (fderiv ℝ (fun x => fderiv ℝ S x etDir) p (eq0Dir j)) 0 :=
        hasDerivAt_line (h_df_diff etDir) p (eq0Dir j)
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ k : Fin n, (fderiv ℝ S (p + s • eq0Dir j) (eqDir k)) ^ 2)
          (∑ k : Fin n, 2 * fderiv ℝ S p (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p (eq0Dir j)) 0 := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hk := hasDerivAt_line (h_df_diff (eqDir k)) p (eq0Dir j)
        convert hk.mul hk using 1
        · ext s; simp [sq]
        · simp; ring
      have htot := (ht.add (hsum.const_mul (1 / 2 : ℝ))).add (hasDerivAt_const 0 (V p.1))
      convert htot using 1
      rw [mul_sum, add_zero]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      ring
    have h_deriv_zero : HasDerivAt
        (fun s : ℝ => fderiv ℝ S (p + s • eq0Dir j) etDir +
          (1 / 2 : ℝ) * ∑ k : Fin n, (fderiv ℝ S (p + s • eq0Dir j) (eqDir k)) ^ 2 + V p.1)
        0 0 :=
      (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq h_zero_line
    exact h_deriv_line.unique h_deriv_zero
  -- Step 2: Differentiate `hHJ_q0 j` at `p₀` along `eqDir i` to get the PDE for `M`
  let H : Matrix (Fin n) (Fin n) ℝ := fun i k =>
    fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eqDir i)
  have hM_deriv_eq : ∀ (e : (Fin n → ℝ) × (Fin n → ℝ) × ℝ) (i j : Fin n),
      HasDerivAt (fun s : ℝ => M (p₀ + s • e) i j)
        (-(fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir i)) x (eq0Dir j)) p₀ e)) 0 := by
    intro e i j
    exact (hasDerivAt_line (h_ddf_diff (eqDir i) (eq0Dir j)) p₀ e).neg
  have hM_pde : ∀ i j : Fin n,
      fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir i)) x (eq0Dir j)) p₀ etDir +
        ∑ k : Fin n, v k p₀ *
          fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir i)) x (eq0Dir j)) p₀ (eqDir k) -
        ∑ k : Fin n, H i k * M p₀ k j = 0 := by
    intro i j
    have h_zero_line : ∀ᶠ s : ℝ in nhds 0,
        fderiv ℝ (fun x => fderiv ℝ S x etDir) (p₀ + s • eqDir i) (eq0Dir j) +
          ∑ k : Fin n, fderiv ℝ S (p₀ + s • eqDir i) (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) (p₀ + s • eqDir i) (eq0Dir j) = 0 := by
      have h_tend : Tendsto (fun s : ℝ => p₀ + s • eqDir i) (nhds 0) (nhds p₀) := by
        have hc : ContinuousAt (fun s : ℝ => p₀ + s • eqDir i) 0 :=
          (((continuous_id (X := ℝ)).smul continuous_const).const_add p₀).continuousAt
        rw [ContinuousAt, zero_smul, add_zero] at hc
        exact hc
      exact h_tend.eventually (hHJ_q0 j)
    have h_deriv_line : HasDerivAt
        (fun s : ℝ => fderiv ℝ (fun x => fderiv ℝ S x etDir) (p₀ + s • eqDir i) (eq0Dir j) +
          ∑ k : Fin n, fderiv ℝ S (p₀ + s • eqDir i) (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) (p₀ + s • eqDir i) (eq0Dir j))
        (fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y etDir) x (eq0Dir j)) p₀ (eqDir i) +
          ∑ k : Fin n,
            (fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eqDir i) *
              fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eq0Dir j) +
            fderiv ℝ S p₀ (eqDir k) *
              fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir k)) x (eq0Dir j)) p₀ (eqDir i)))
        0 := by
      have ht := hasDerivAt_line (h_ddf_diff etDir (eq0Dir j)) p₀ (eqDir i)
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ k : Fin n, fderiv ℝ S (p₀ + s • eqDir i) (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) (p₀ + s • eqDir i) (eq0Dir j))
          (∑ k : Fin n,
            (fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eqDir i) *
              fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eq0Dir j) +
            fderiv ℝ S p₀ (eqDir k) *
              fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir k)) x (eq0Dir j)) p₀ (eqDir i)))
          0 := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        convert (hasDerivAt_line (h_df_diff (eqDir k)) p₀ (eqDir i)).mul
          (hasDerivAt_line (h_ddf_diff (eqDir k) (eq0Dir j)) p₀ (eqDir i)) using 1
        · simp
      exact ht.add hsum
    have h_deriv_zero : HasDerivAt
        (fun s : ℝ => fderiv ℝ (fun x => fderiv ℝ S x etDir) (p₀ + s • eqDir i) (eq0Dir j) +
          ∑ k : Fin n, fderiv ℝ S (p₀ + s • eqDir i) (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) (p₀ + s • eqDir i) (eq0Dir j))
        0 0 :=
      (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq h_zero_line
    have h_eq := h_deriv_line.unique h_deriv_zero
    -- Symmetrize the mixed third derivatives and second derivatives
    have h_symm12 : ∀ a b c,
        fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y a) x b) p₀ c =
          fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y b) x a) p₀ c := by
      intro a b c
      have h_fn : (fun x => fderiv ℝ (fun y => fderiv ℝ S y a) x b) =
          fun x => fderiv ℝ (fun y => fderiv ℝ S y b) x a := by
        ext x; exact fderiv_second_symm hS2 x a b
      rw [h_fn]
    have h_symm23 : ∀ a b c,
        fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y a) x b) p₀ c =
          fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y a) x c) p₀ b :=
      fun a b c => fderiv_second_symm (h_df_cont2 a) p₀ b c
    have h_symm13 : ∀ a b c,
        fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y a) x b) p₀ c =
          fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y c) x b) p₀ a := by
      intro a b c
      rw [h_symm12 a b c, h_symm23 b a c, h_symm12 b c a]
    have h_symm1 := h_symm13 etDir (eq0Dir j) (eqDir i)
    rw [h_symm1] at h_eq
    have h_sum_eq :
        (∑ k : Fin n,
          (fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eqDir i) *
            fderiv ℝ (fun x => fderiv ℝ S x (eqDir k)) p₀ (eq0Dir j) +
          fderiv ℝ S p₀ (eqDir k) *
            fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir k)) x (eq0Dir j)) p₀ (eqDir i))) =
        (∑ k : Fin n, v k p₀ *
          fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir i)) x (eq0Dir j)) p₀ (eqDir k)) -
        ∑ k : Fin n, H i k * M p₀ k j := by
      rw [sum_add_distrib, add_comm, sub_eq_add_neg, ← sum_neg_distrib]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine sum_congr rfl fun k _ => ?_
        rw [h_symm13 (eqDir k) (eq0Dir j) (eqDir i)]
      · refine sum_congr rfl fun k _ => ?_
        dsimp [H, M]
        ring
    linarith
  -- Step 3: Differentiate `M` and `D` along any direction `e` via Jacobi's formula
  let dM : ((Fin n → ℝ) × (Fin n → ℝ) × ℝ) → Matrix (Fin n) (Fin n) ℝ := fun e i j =>
    -(fderiv ℝ (fun x => fderiv ℝ (fun y => fderiv ℝ S y (eqDir i)) x (eq0Dir j)) p₀ e)
  have hD_diff : Differentiable ℝ D := by
    have h_fn : D = fun p =>
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin n, M p (σ i) i := by
      ext p; dsimp [D]; rw [det_apply]; refine sum_congr rfl fun σ _ => ?_
      simp only [Units.smul_def, zsmul_eq_mul]
    rw [h_fn]
    refine Differentiable.fun_sum fun σ _ => ?_
    refine (differentiable_finset_prod univ (fun i p => M p (σ i) i) fun i _ => ?_).const_mul _
    exact (h_ddf_diff (eqDir (σ i)) (eq0Dir i)).neg
  have hD_deriv : ∀ e, fderiv ℝ D p₀ e = D p₀ * Matrix.trace ((M p₀)⁻¹ * dM e) := by
    intro e
    have hJ := jacobi_det_deriv (fun s => M (p₀ + s • e)) (fun _ => dM e)
      (fun i j => hM_deriv_eq e i j) (by simpa using hinv)
    simp only [zero_smul, add_zero] at hJ
    have hD_line := hasDerivAt_line hD_diff p₀ e
    exact hD_line.unique hJ
  have h_pde_mat : dM etDir + ∑ k : Fin n, v k p₀ • dM (eqDir k) = -(H * M p₀) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.neg_apply, Matrix.mul_apply]
    dsimp [dM]
    simp only [mul_neg, sum_neg_distrib]
    linarith [hM_pde i j]
  have h_tr_pde : fderiv ℝ D p₀ etDir + ∑ k : Fin n, v k p₀ * fderiv ℝ D p₀ (eqDir k) =
      -(D p₀ * Matrix.trace H) := by
    rw [hD_deriv etDir]
    simp_rw [hD_deriv]
    have h1 : D p₀ * Matrix.trace ((M p₀)⁻¹ * dM etDir) +
        ∑ k : Fin n, v k p₀ * (D p₀ * Matrix.trace ((M p₀)⁻¹ * dM (eqDir k))) =
        D p₀ * Matrix.trace ((M p₀)⁻¹ * (dM etDir + ∑ k : Fin n, v k p₀ • dM (eqDir k))) := by
      rw [mul_add, Matrix.mul_sum, trace_add, trace_sum]
      simp_rw [mul_smul_comm, trace_smul, smul_eq_mul]
      rw [mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      ring
    rw [h1, h_pde_mat, mul_neg, trace_neg, mul_neg]
    congr 2
    rw [← mul_assoc, trace_mul_cycle, mul_nonsing_inv _ hinv, one_mul]
  have h_div_v : ∀ i : Fin n,
      fderiv ℝ (fun p => D p * v i p) p₀ (eqDir i) =
        fderiv ℝ D p₀ (eqDir i) * v i p₀ + D p₀ * H i i := by
    intro i
    have h_mul : HasFDerivAt (fun p => D p * v i p)
        (D p₀ • fderiv ℝ (v i) p₀ + v i p₀ • fderiv ℝ D p₀) p₀ :=
      (hD_diff p₀).hasFDerivAt.mul ((h_df_diff (eqDir i) p₀).hasFDerivAt)
    have h_val := congrArg (fun L => L (eqDir i)) h_mul.fderiv
    simp at h_val
    rw [h_val]
    dsimp [H, v]
    ring
  simp_rw [h_div_v, sum_add_distrib]
  have h_trH : (∑ i : Fin n, D p₀ * H i i) = D p₀ * Matrix.trace H := by
    rw [← mul_sum]
    rfl
  rw [h_trH]
  have h_comm_sum : (∑ i : Fin n, fderiv ℝ D p₀ (eqDir i) * v i p₀) =
      ∑ k : Fin n, v k p₀ * fderiv ℝ D p₀ (eqDir k) := by
    refine sum_congr rfl fun k _ => mul_comm _ _
  linarith [h_tr_pde, h_comm_sum]

end VanVleck

end VanVleckTheorem

end

end