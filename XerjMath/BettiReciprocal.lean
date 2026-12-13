module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace BettiReciprocal

open Matrix MeasureTheory intervalIntegral

private lemma integrableOn_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    IntegrableOn (fun x => ∑ i ∈ t, f i x) s μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_sum {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (t : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ t, IntegrableOn (f i) s μ) :
    (∑ i ∈ t, ∫ x in s, f i x ∂μ) = ∫ x in s, (∑ i ∈ t, f i x) ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [Finset.sum_insert ha, ih fun i hi => hf i (Finset.mem_insert_of_mem hi), h_eq,
        MeasureTheory.integral_add (hf a (Finset.mem_insert_self a t))
          (integrableOn_sum t fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma continuous_sum {α ι : Type*} [TopologicalSpace α]
    (t : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ t, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a t ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
        funext x; exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-! ### Part 1: Discrete Linear Elasticity (Betti & Maxwell Reciprocity) -/

/-- **Betti's reciprocal theorem (discrete finite-dimensional elasticity)**:
For a symmetric stiffness matrix `K : Matrix (Fin n) (Fin n) ℝ` (`Kᵀ = K`) and two
equilibrium displacement-load pairs `K *ᵥ u₁ = f₁` and `K *ᵥ u₂ = f₂`, the virtual work
of `f₁` on `u₂` equals the virtual work of `f₂` on `u₁`: `f₁ ⬝ᵥ u₂ = f₂ ⬝ᵥ u₁`. -/
theorem betti_discrete {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = K)
    (u₁ u₂ f₁ f₂ : Fin n → ℝ)
    (heq₁ : K *ᵥ u₁ = f₁) (heq₂ : K *ᵥ u₂ = f₂) :
    dotProduct f₁ u₂ = dotProduct f₂ u₁ := by
  rw [← heq₁, ← heq₂, dotProduct_comm (K *ᵥ u₁) u₂, dotProduct_mulVec,
    ← hK, vecMul_transpose, hK, dotProduct_comm]

/-- **Maxwell's reciprocity theorem (discrete)**:
If `u₁` is the displacement under unit load `e_i` and `u₂` is the displacement under
unit load `e_j`, then `u₁ j = u₂ i`. -/
theorem maxwell_reciprocity_discrete {n : ℕ} (K : Matrix (Fin n) (Fin n) ℝ) (hK : Kᵀ = K)
    (i j : Fin n) (u₁ u₂ : Fin n → ℝ)
    (heq₁ : K *ᵥ u₁ = Pi.single i 1) (heq₂ : K *ᵥ u₂ = Pi.single j 1) :
    u₂ i = u₁ j := by
  have h := betti_discrete K hK u₁ u₂ (Pi.single i 1) (Pi.single j 1) heq₁ heq₂
  simpa [dotProduct_single, single_dotProduct] using h

/-! ### Part 2: Continuum Linear Elasticity Tensor & Symmetry -/

/-- Fourth-order linear elasticity tensor `C_{ijkl}` on `ℝ^d` with major symmetry
`C_{ijkl} = C_{klij}` and minor symmetries `C_{ijkl} = C_{jikl} = C_{ijlk}`. -/
structure ElasticityTensor (d : ℕ) where
  C : Fin d → Fin d → Fin d → Fin d → ℝ
  major_symm : ∀ i j k l, C i j k l = C k l i j
  minor_symm_left : ∀ i j k l, C i j k l = C j i k l
  minor_symm_right : ∀ i j k l, C i j k l = C i j l k

/-- Frobenius inner product (double contraction) `A : B = ∑_{i,j} A_{ij} B_{ij}`. -/
def doubleDot {d : ℕ} (A B : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, A i j * B i j

/-- Constitutive stress tensor `σ_{ij} = ∑_{k,l} C_{ijkl} ε_{kl}`. -/
def stress {d : ℕ} (T : ElasticityTensor d) (ε : Fin d → Fin d → ℝ) : Fin d → Fin d → ℝ :=
  fun i j => ∑ k : Fin d, ∑ l : Fin d, T.C i j k l * ε k l

lemma stress_symm {d : ℕ} (T : ElasticityTensor d) (ε : Fin d → Fin d → ℝ) (i j : Fin d) :
    stress T ε i j = stress T ε j i := by
  simp only [stress]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [T.minor_symm_left i j k l]

/-- **Elasticity reciprocity**: `σ(ε₁) : ε₂ = σ(ε₂) : ε₁` by major symmetry of `C`. -/
theorem doubleDot_stress_symm {d : ℕ} (T : ElasticityTensor d)
    (ε₁ ε₂ : Fin d → Fin d → ℝ) :
    doubleDot (stress T ε₁) ε₂ = doubleDot (stress T ε₂) ε₁ := by
  simp only [doubleDot, stress, Finset.sum_mul]
  calc ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, T.C i j k l * ε₁ k l * ε₂ i j
      = ∑ i : Fin d, ∑ k : Fin d, ∑ j : Fin d, ∑ l : Fin d, T.C i j k l * ε₁ k l * ε₂ i j :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d, T.C i j k l * ε₁ k l * ε₂ i j :=
          Finset.sum_comm
    _ = ∑ k : Fin d, ∑ i : Fin d, ∑ l : Fin d, ∑ j : Fin d, T.C i j k l * ε₁ k l * ε₂ i j :=
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k : Fin d, ∑ l : Fin d, ∑ i : Fin d, ∑ j : Fin d, T.C k l i j * ε₂ i j * ε₁ k l := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => ?_
          rw [T.major_symm i j k l]
          ring

/-- Infinitesimal strain tensor `ε(u)_{ij} = ½ (∂_j u_i + ∂_i u_j)`. -/
noncomputable def strain {d : ℕ} (u : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (i j : Fin d) : ℝ :=
  (fderiv ℝ u x (Pi.single j 1) i + fderiv ℝ u x (Pi.single i 1) j) / 2

lemma doubleDot_symm_strain {d : ℕ} (σ : Fin d → Fin d → ℝ)
    (hσ : ∀ i j, σ i j = σ j i)
    (u : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    doubleDot σ (strain u x) = ∑ i : Fin d, ∑ j : Fin d, σ i j * fderiv ℝ u x (Pi.single j 1) i := by
  simp only [doubleDot, strain]
  have h_split : ∀ i j : Fin d,
      σ i j * ((fderiv ℝ u x (Pi.single j 1) i + fderiv ℝ u x (Pi.single i 1) j) / 2) =
      (σ i j * fderiv ℝ u x (Pi.single j 1) i) / 2 +
        (σ j i * fderiv ℝ u x (Pi.single i 1) j) / 2 := by
    intro i j
    rw [hσ i j]
    ring
  simp_rw [h_split, Finset.sum_add_distrib, ← Finset.sum_div]
  have hswap : (∑ i : Fin d, ∑ j : Fin d, σ j i * fderiv ℝ u x (Pi.single i 1) j) =
      ∑ i : Fin d, ∑ j : Fin d, σ i j * fderiv ℝ u x (Pi.single j 1) i := by
    rw [Finset.sum_comm]
  rw [hswap]
  ring

/-! ### Part 3: Continuum Betti's Theorem on a Box `Ω = ∏ [a_k, b_k]` and General Domains -/

/-- **General continuum Betti's reciprocal theorem**:
For any domain `Ω` and two elastic equilibrium states `(u₁, ε₁, σ₁, W_ext₁₂)` and
`(u₂, ε₂, σ₂, W_ext₂₁)` satisfying virtual work `W_ext(1, 2) = ∫_Ω σ₁ : ε₂` and
`W_ext(2, 1) = ∫_Ω σ₂ : ε₁` with `σ₁ = C : ε₁`, `σ₂ = C : ε₂`, we have
`W_ext(1, 2) = W_ext(2, 1)`. -/
theorem betti_continuum {d : ℕ} (T : ElasticityTensor d) (Ω : Set (Fin d → ℝ))
    (ε₁ ε₂ : (Fin d → ℝ) → (Fin d → Fin d → ℝ))
    (W_ext₁₂ W_ext₂₁ : ℝ)
    (hVW₁₂ : W_ext₁₂ = ∫ x in Ω, doubleDot (stress T (ε₁ x)) (ε₂ x))
    (hVW₂₁ : W_ext₂₁ = ∫ x in Ω, doubleDot (stress T (ε₂ x)) (ε₁ x)) :
    W_ext₁₂ = W_ext₂₁ := by
  rw [hVW₁₂, hVW₂₁]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  exact doubleDot_stress_symm T (ε₁ x) (ε₂ x)

/-- Boundary traction virtual work `∫_{∂Ω} (σ · n) · u` on a box `Ω = ∏ [a_j, b_j]`. -/
noncomputable def boxBoundaryWork {m : ℕ}
    (σ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → Fin (m + 1) → ℝ))
    (u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (a b : Fin (m + 1) → ℝ) : ℝ :=
  ∑ j : Fin (m + 1),
    ∫ y in Set.pi Set.univ (fun k : Fin m => Set.Icc (a (j.succAbove k)) (b (j.succAbove k))),
      ∑ i : Fin (m + 1),
        (σ (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i j *
            u (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i -
          σ (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i j *
            u (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i)

/-- **Principle of virtual work on a box** `Ω = ∏ [a_j, b_j]`:
for a symmetric `C¹` stress field `σ` and `C¹` displacement `u` with equilibrium body force
`b_i = - ∑_j ∂_j σ_{ij}`,
`∫_Ω b · u + ∫_{∂Ω} (σ · n) · u = ∫_Ω σ : ε(u)`. -/
theorem virtual_work_box {m : ℕ}
    (σ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → Fin (m + 1) → ℝ))
    (hσ_symm : ∀ x i j, σ x i j = σ x j i)
    (hσ_diff : Differentiable ℝ σ)
    (hσ'_cont : ∀ i j, Continuous (fun x => fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)))
    (u : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hu_diff : Differentiable ℝ u)
    (hu'_cont : ∀ i j, Continuous (fun x => fderiv ℝ u x (Pi.single j 1) i))
    (a b : Fin (m + 1) → ℝ) (hab : ∀ j, a j ≤ b j) :
    (∫ x in Set.pi Set.univ (fun j => Set.Icc (a j) (b j)),
        ∑ i : Fin (m + 1),
          (-∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) +
      boxBoundaryWork σ u a b =
      ∫ x in Set.pi Set.univ (fun j => Set.Icc (a j) (b j)),
        doubleDot (σ x) (strain u x) := by
  let Ω : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun j => Set.Icc (a j) (b j))
  have hΩ_compact : IsCompact Ω := isCompact_univ_pi fun j => isCompact_Icc
  have hΩ_meas : MeasurableSet Ω := hΩ_compact.measurableSet
  have hσ_cont : ∀ i j, Continuous (fun x => σ x i j) := fun i j =>
    ((continuous_apply j).comp ((continuous_apply i).comp hσ_diff.continuous))
  have hu_cont : ∀ i, Continuous (fun x => u x i) := fun i =>
    (continuous_apply i).comp hu_diff.continuous
  have h_prod_int : ∀ i j : Fin (m + 1), IntegrableOn
      (fun x => fderiv ℝ (fun y => σ y i j) x (Pi.single j 1) * u x i +
        σ x i j * fderiv ℝ u x (Pi.single j 1) i) Ω volume := fun i j =>
    (((hσ'_cont i j).mul (hu_cont i)).add ((hσ_cont i j).mul (hu'_cont i j))).continuousOn.integrableOn_compact
      hΩ_compact
  have h_div_eq : ∀ j : Fin (m + 1),
      (∫ x in Ω, ∑ i : Fin (m + 1),
        (fderiv ℝ (fun y => σ y i j) x (Pi.single j 1) * u x i +
          σ x i j * fderiv ℝ u x (Pi.single j 1) i)) =
      ∫ y in Set.pi Set.univ (fun k : Fin m => Set.Icc (a (j.succAbove k)) (b (j.succAbove k))),
        ∑ i : Fin (m + 1),
          (σ (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i j *
              u (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i -
            σ (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i j *
              u (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i) := by
    intro j
    let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) j
    have he_mp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) j
    let Ω' : Set (Fin m → ℝ) :=
      Set.pi Set.univ (fun k : Fin m => Set.Icc (a (j.succAbove k)) (b (j.succAbove k)))
    have hΩ'_meas : MeasurableSet Ω' := (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
    let F : (Fin (m + 1) → ℝ) → ℝ := fun x =>
      ∑ i : Fin (m + 1),
        (fderiv ℝ (fun y => σ y i j) x (Pi.single j 1) * u x i +
          σ x i j * fderiv ℝ u x (Pi.single j 1) i)
    have hF_int : IntegrableOn F Ω volume :=
      integrableOn_sum Finset.univ fun i _ => h_prod_int i j
    have h_fub : (∫ x in Ω, F x) = ∫ y : Fin m → ℝ, ∫ t : ℝ, Ω.indicator F (e.symm (t, y)) := by
      rw [← MeasureTheory.integral_indicator hΩ_meas]
      have h1 : (∫ x : Fin (m + 1) → ℝ, Ω.indicator F x) =
          ∫ p : ℝ × (Fin m → ℝ), Ω.indicator F (e.symm p) :=
        (he_mp.symm.integral_comp' _).symm
      have h2 := integral_prod_symm (fun p : ℝ × (Fin m → ℝ) => Ω.indicator F (e.symm p))
        ((he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr
          ((integrable_indicator_iff hΩ_meas).mpr hF_int))
      exact h1.trans h2
    have h_inner : ∀ y : Fin m → ℝ, (∫ t : ℝ, Ω.indicator F (e.symm (t, y))) =
        Ω'.indicator (fun y => ∑ i : Fin (m + 1),
          (σ (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i j *
              u (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i -
            σ (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i j *
              u (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i)) y := by
      intro y
      by_cases hy : y ∈ Ω'
      · rw [Set.indicator_of_mem hy]
        have h_eq_ind : (fun t : ℝ => Ω.indicator F (e.symm (t, y))) =
            (Set.Icc (a j) (b j)).indicator (fun t => F (Fin.insertNth (α := fun _ => ℝ) j t y)) := by
          funext t
          have he_symm : e.symm (t, y) = Fin.insertNth (α := fun _ => ℝ) j t y := rfl
          rw [he_symm]
          by_cases ht : t ∈ Set.Icc (a j) (b j)
          · have hp : Fin.insertNth (α := fun _ => ℝ) j t y ∈ Ω := by
              intro k _
              by_cases hkj : k = j
              · subst hkj; simpa [Fin.insertNth_apply_same] using ht
              · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
                simpa [Fin.insertNth_apply_succAbove] using hy k' (Set.mem_univ k')
            simp [hp, ht]
          · have hp : Fin.insertNth (α := fun _ => ℝ) j t y ∉ Ω := by
              intro hp
              apply ht
              simpa [Fin.insertNth_apply_same] using hp j (Set.mem_univ j)
            simp [hp, ht]
        rw [h_eq_ind, MeasureTheory.integral_indicator measurableSet_Icc,
          integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab j)]
        have h_ftc : (∫ t in a j..b j, F (Fin.insertNth (α := fun _ => ℝ) j t y)) =
            (∑ i : Fin (m + 1),
              σ (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i j *
                u (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i) -
            (∑ i : Fin (m + 1),
              σ (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i j *
                u (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i) := by
          refine intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun t => ∑ i : Fin (m + 1),
              σ (Fin.insertNth (α := fun _ => ℝ) j t y) i j *
                u (Fin.insertNth (α := fun _ => ℝ) j t y) i) ?_ ?_
          · intro t _
            let γ : ℝ → Fin (m + 1) → ℝ := fun s => Fin.insertNth (α := fun _ => ℝ) j s y
            have hγ : HasDerivAt γ (Pi.single j 1) t := by
              have h_aff : γ = fun s : ℝ =>
                  Fin.insertNth (α := fun _ => ℝ) j 0 y + s • Pi.single j 1 := by
                funext s k
                by_cases hkj : k = j
                · subst hkj; simp [γ, Fin.insertNth_apply_same]
                · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
                  simp [γ, Fin.insertNth_apply_succAbove, Fin.succAbove_ne]
              rw [h_aff]
              simpa using ((hasDerivAt_id t).smul_const (Pi.single j (1 : ℝ))).const_add
                (Fin.insertNth (α := fun _ => ℝ) j 0 y)
            have h_sum_deriv : ∀ i ∈ (Finset.univ : Finset (Fin (m + 1))),
                HasDerivAt (fun s => σ (γ s) i j * u (γ s) i)
                  (fderiv ℝ (fun z => σ z i j) (γ t) (Pi.single j 1) * u (γ t) i +
                    σ (γ t) i j * fderiv ℝ u (γ t) (Pi.single j 1) i) t := by
              intro i _
              have hσ_fderiv : HasFDerivAt (fun z => σ z i j)
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).comp
                    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Fin (m + 1) → ℝ) i).comp
                      (fderiv ℝ σ (γ t)))) (γ t) := by
                have h1 : HasFDerivAt (fun z => σ z i)
                    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Fin (m + 1) → ℝ) i).comp
                      (fderiv ℝ σ (γ t))) (γ t) :=
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => Fin (m + 1) → ℝ) i).hasFDerivAt.comp
                    (γ t) (hσ_diff (γ t)).hasFDerivAt
                exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j).hasFDerivAt.comp
                  (γ t) h1
              have hσ_t : HasDerivAt (fun s => σ (γ s) i j)
                  (fderiv ℝ (fun z => σ z i j) (γ t) (Pi.single j 1)) t := by
                rw [hσ_fderiv.fderiv]
                exact hσ_fderiv.comp_hasDerivAt t hγ
              have hu_fderiv : HasFDerivAt (fun z => u z i)
                  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).comp
                    (fderiv ℝ u (γ t))) (γ t) :=
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i).hasFDerivAt.comp (γ t)
                  (hu_diff (γ t)).hasFDerivAt
              have hu_t : HasDerivAt (fun s => u (γ s) i)
                  (fderiv ℝ u (γ t) (Pi.single j 1) i) t :=
                hu_fderiv.comp_hasDerivAt t hγ
              exact hσ_t.mul hu_t
            convert HasDerivAt.sum h_sum_deriv using 1
            funext s
            simp [γ]
          · have hc : Continuous (fun t => F (Fin.insertNth (α := fun _ => ℝ) j t y)) := by
              refine continuous_sum Finset.univ fun i _ => ?_
              have hγc : Continuous (fun t : ℝ => Fin.insertNth (α := fun _ => ℝ) j t y) := by
                rw [continuous_pi_iff]
                intro k
                by_cases hkj : k = j
                · subst hkj; simp [Fin.insertNth_apply_same]; exact continuous_id
                · obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hkj
                  simpa [Fin.insertNth_apply_succAbove] using continuous_const
              exact (((hσ'_cont i j).comp hγc).mul ((hu_cont i).comp hγc)).add
                (((hσ_cont i j).comp hγc).mul ((hu'_cont i j).comp hγc))
            exact hc.intervalIntegrable (a j) (b j)
        rw [h_ftc, ← Finset.sum_sub_distrib]
      · rw [Set.indicator_of_notMem hy]
        have h0 : (fun t : ℝ => Ω.indicator F (e.symm (t, y))) = 0 := by
          funext t
          have hp : e.symm (t, y) ∉ Ω := by
            intro hp
            apply hy
            intro k' _
            have := hp (j.succAbove k') (Set.mem_univ _)
            simpa [e, Fin.insertNth_apply_succAbove] using this
          simp [hp]
        simp [h0]
    rw [h_fub]
    simp_rw [h_inner, MeasureTheory.integral_indicator hΩ'_meas]
    dsimp only [Ω']
  have h_sum_div : (∑ j : Fin (m + 1), ∫ x in Ω, ∑ i : Fin (m + 1),
      (fderiv ℝ (fun y => σ y i j) x (Pi.single j 1) * u x i +
        σ x i j * fderiv ℝ u x (Pi.single j 1) i)) =
      ∫ x in Ω, (∑ i : Fin (m + 1),
        (∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) +
        doubleDot (σ x) (strain u x) := by
    rw [setIntegral_sum (f := fun j x => ∑ i : Fin (m + 1),
      (fderiv ℝ (fun y => σ y i j) x (Pi.single j 1) * u x i +
        σ x i j * fderiv ℝ u x (Pi.single j 1) i)) Finset.univ
      (fun j _ => integrableOn_sum Finset.univ fun i _ => h_prod_int i j)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [doubleDot_symm_strain (σ x) (hσ_symm x) u x]
    simp only [Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    rw [Finset.sum_comm]
  have h_lhs_split :
      (∫ x in Ω, ∑ i : Fin (m + 1),
        (-∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) +
      (∫ x in Ω, (∑ i : Fin (m + 1),
        (∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) +
        doubleDot (σ x) (strain u x)) =
      ∫ x in Ω, doubleDot (σ x) (strain u x) := by
    have h_int1 : IntegrableOn (fun x => ∑ i : Fin (m + 1),
        (-∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) Ω volume :=
      integrableOn_sum Finset.univ fun i _ =>
        ((continuous_sum Finset.univ fun j _ => hσ'_cont i j).neg.mul
          (hu_cont i)).continuousOn.integrableOn_compact hΩ_compact
    have h_int2 : IntegrableOn (fun x => (∑ i : Fin (m + 1),
        (∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) +
        doubleDot (σ x) (strain u x)) Ω volume := by
      have h1 : IntegrableOn (fun x => ∑ i : Fin (m + 1),
          (∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) Ω volume :=
        integrableOn_sum Finset.univ fun i _ =>
          ((continuous_sum Finset.univ fun j _ => hσ'_cont i j).mul
            (hu_cont i)).continuousOn.integrableOn_compact hΩ_compact
      have h2 : IntegrableOn (fun x => doubleDot (σ x) (strain u x)) Ω volume := by
        have heq : (fun x => doubleDot (σ x) (strain u x)) =
            fun x => ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), σ x i j * fderiv ℝ u x (Pi.single j 1) i := by
          funext x; exact doubleDot_symm_strain (σ x) (hσ_symm x) u x
        rw [heq]
        exact integrableOn_sum Finset.univ fun i _ =>
          integrableOn_sum Finset.univ fun j _ =>
            ((hσ_cont i j).mul (hu'_cont i j)).continuousOn.integrableOn_compact hΩ_compact
      exact h1.add h2
    rw [← MeasureTheory.integral_add h_int1 h_int2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [neg_mul, Finset.sum_neg_distrib, neg_add_cancel_left]
  rw [boxBoundaryWork]
  have hbw : (∑ j : Fin (m + 1),
      ∫ y in Set.pi Set.univ (fun k : Fin m => Set.Icc (a (j.succAbove k)) (b (j.succAbove k))),
        ∑ i : Fin (m + 1),
          (σ (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i j *
              u (Fin.insertNth (α := fun _ => ℝ) j (b j) y) i -
            σ (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i j *
              u (Fin.insertNth (α := fun _ => ℝ) j (a j) y) i)) =
      ∫ x in Ω, (∑ i : Fin (m + 1),
        (∑ j : Fin (m + 1), fderiv ℝ (fun y => σ y i j) x (Pi.single j 1)) * u x i) +
        doubleDot (σ x) (strain u x) := by
    rw [← h_sum_div]
    refine Finset.sum_congr rfl fun j _ => (h_div_eq j).symm
  rw [hbw, h_lhs_split]

/-- **Betti's reciprocal theorem on a box** `Ω = ∏ [a_j, b_j]` (from PDE equilibrium):
for two `C¹` elastic states `(u₁, σ₁ = C : ε(u₁))` and `(u₂, σ₂ = C : ε(u₂))` with
equilibrium body forces `b₁ = -div σ₁` and `b₂ = -div σ₂`,
`∫_Ω b₁ · u₂ + ∫_{∂Ω} (σ₁ · n) · u₂ = ∫_Ω σ₁ : ε(u₂) = ∫_Ω σ₂ : ε(u₁) = ∫_Ω b₂ · u₁ + ∫_{∂Ω} (σ₂ · n) · u₁`. -/
theorem betti_continuum_box {m : ℕ} (T : ElasticityTensor (m + 1))
    (u₁ u₂ : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ))
    (hu₁_diff : Differentiable ℝ u₁) (hu₂_diff : Differentiable ℝ u₂)
    (hu₁'_cont : ∀ i j, Continuous (fun x => fderiv ℝ u₁ x (Pi.single j 1) i))
    (hu₂'_cont : ∀ i j, Continuous (fun x => fderiv ℝ u₂ x (Pi.single j 1) i))
    (hσ₁_diff : Differentiable ℝ (fun x => stress T (strain u₁ x)))
    (hσ₂_diff : Differentiable ℝ (fun x => stress T (strain u₂ x)))
    (hσ₁'_cont : ∀ i j, Continuous (fun x =>
      fderiv ℝ (fun y => stress T (strain u₁ y) i j) x (Pi.single j 1)))
    (hσ₂'_cont : ∀ i j, Continuous (fun x =>
      fderiv ℝ (fun y => stress T (strain u₂ y) i j) x (Pi.single j 1)))
    (a b : Fin (m + 1) → ℝ) (hab : ∀ j, a j ≤ b j) :
    (∫ x in Set.pi Set.univ (fun j => Set.Icc (a j) (b j)),
        ∑ i : Fin (m + 1),
          (-∑ j : Fin (m + 1),
            fderiv ℝ (fun y => stress T (strain u₁ y) i j) x (Pi.single j 1)) * u₂ x i) +
      boxBoundaryWork (fun x => stress T (strain u₁ x)) u₂ a b =
    (∫ x in Set.pi Set.univ (fun j => Set.Icc (a j) (b j)),
        ∑ i : Fin (m + 1),
          (-∑ j : Fin (m + 1),
            fderiv ℝ (fun y => stress T (strain u₂ y) i j) x (Pi.single j 1)) * u₁ x i) +
      boxBoundaryWork (fun x => stress T (strain u₂ x)) u₁ a b := by
  rw [virtual_work_box _ (fun x => stress_symm T (strain u₁ x)) hσ₁_diff hσ₁'_cont
      u₂ hu₂_diff hu₂'_cont a b hab,
    virtual_work_box _ (fun x => stress_symm T (strain u₂ x)) hσ₂_diff hσ₂'_cont
      u₁ hu₁_diff hu₁'_cont a b hab]
  exact betti_continuum T _ (fun x => strain u₁ x) (fun x => strain u₂ x) _ _ rfl rfl

end BettiReciprocal
