/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.InnerProductSpace.Abs
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Sz.-Nagy's Dilation Theorem

This file formalizes Sz.-Nagy's unitary dilation theorem for contractions on a complex
Hilbert space via Schäffer's explicit block-matrix dilation on `ℓ²(ℤ, H)`.

## Main definitions

* `SzNagyDilation.defect`: the defect operator `D_T = √(1 - T† ∘L T)` for a contraction `T`.
* `SzNagyDilation.schaefferDilation`: Schäffer's unitary dilation `U` on `lp (fun _ : ℤ => H) 2`.

## Main results

* `SzNagyDilation.oneSubAdjComp_isPositive`: for `‖T‖ ≤ 1`, `1 - T† ∘L T` is positive.
* `SzNagyDilation.comp_defect_eq_defect_adjoint_comp`: `T ∘L D_T = D_{T†} ∘L T`.
* `SzNagyDilation.schaefferDilation_unitary`: `U† ∘L U = 1` and `U ∘L U† = 1`.
* `SzNagyDilation.sz_nagy_dilation`: every contraction `T : H →L[ℂ] H` admits a unitary
  dilation `U` on `lp (fun _ : ℤ => H) 2` such that `P₀ U^n ι₀ = T^n` for all `n : ℕ`.
-/

@[expose] public section

namespace SzNagyDilation

open scoped InnerProductSpace InnerProduct NNReal ENNReal lp

noncomputable section

section DefectOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The defect operator `D_T = √(1 - T† ∘L T)` of a continuous linear operator `T`. -/
def defect (T : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt (1 - T† ∘L T)

/-- For a contraction `‖T‖ ≤ 1`, the operator `1 - T† ∘L T` is positive. -/
theorem oneSubAdjComp_isPositive {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    (1 - T† ∘L T).IsPositive := by
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · simp [inner_sub_left, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    simp [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K]
    norm_cast
    have hTx : ‖T x‖ ≤ ‖x‖ := (T.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg x) hT)
    exact sq_le_sq' (by linarith [norm_nonneg (T x), norm_nonneg x]) hTx

/-- For a contraction `‖T‖ ≤ 1`, `0 ≤ 1 - T† ∘L T` in the C*-algebra order. -/
theorem oneSubAdjComp_nonneg {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    (0 : H →L[ℂ] H) ≤ 1 - T† ∘L T :=
  ContinuousLinearMap.nonneg_iff_isPositive.mpr (oneSubAdjComp_isPositive hT)

/-- The defect operator `D_T` is self-adjoint. -/
theorem defect_isSelfAdjoint (T : H →L[ℂ] H) : IsSelfAdjoint (defect T) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint

/-- Adjoint of the defect operator is itself. -/
@[simp]
theorem defect_adjoint (T : H →L[ℂ] H) : (defect T)† = defect T :=
  defect_isSelfAdjoint T

/-- `D_T ∘L D_T = 1 - T† ∘L T` for a contraction `T`. -/
theorem defect_comp_defect {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defect T ∘L defect T = 1 - T† ∘L T := by
  change defect T * defect T = 1 - T† ∘L T
  exact CFC.sqrt_mul_sqrt_self (1 - T† ∘L T) (oneSubAdjComp_nonneg hT)

/-- `D_{T†} ∘L D_{T†} = 1 - T ∘L T†` for a contraction `T`. -/
theorem defect_adjoint_comp_defect_adjoint {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defect (T†) ∘L defect (T†) = 1 - T ∘L T† := by
  have hTadj : ‖T†‖ ≤ 1 := by
    simpa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T] using hT
  have h := defect_comp_defect hTadj
  simpa [ContinuousLinearMap.adjoint_adjoint] using h

private def diagOp (A B : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) where
  toFun p := WithLp.toLp 2 (A (WithLp.ofLp p).1, B (WithLp.ofLp p).2)
  map_add' p q := by apply WithLp.ofLp_injective; simp
  map_smul' c p := by apply WithLp.ofLp_injective; simp
  cont := by
    refine Continuous.comp (WithLp.prod_continuous_toLp 2 H H) ?_
    exact Continuous.prodMk (A.continuous.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H H)))
      (B.continuous.comp (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 H H)))

omit [CompleteSpace H] in
private theorem diagOp_comp (A B C D : H →L[ℂ] H) :
    diagOp A B ∘L diagOp C D = diagOp (A ∘L C) (B ∘L D) := by
  ext p
  apply WithLp.ofLp_injective
  simp [diagOp]

omit [CompleteSpace H] in
private theorem diagOp_isPositive {A B : H →L[ℂ] H} (hA : A.IsPositive) (hB : B.IsPositive) :
    (diagOp A B).IsPositive := by
  refine ⟨fun p q => ?_, fun p => ?_⟩
  · change ⟪(A : H →ₗ[ℂ] H) (WithLp.ofLp p).1, (WithLp.ofLp q).1⟫_ℂ +
        ⟪(B : H →ₗ[ℂ] H) (WithLp.ofLp p).2, (WithLp.ofLp q).2⟫_ℂ =
      ⟪(WithLp.ofLp p).1, (A : H →ₗ[ℂ] H) (WithLp.ofLp q).1⟫_ℂ +
        ⟪(WithLp.ofLp p).2, (B : H →ₗ[ℂ] H) (WithLp.ofLp q).2⟫_ℂ
    exact congrArg₂ (· + ·) (hA.isSymmetric _ _) (hB.isSymmetric _ _)
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, WithLp.prod_inner_apply, map_add]
    exact add_nonneg (hA.re_inner_nonneg_left _) (hB.re_inner_nonneg_left _)

private theorem diagOp_sqrt {A B : H →L[ℂ] H} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    CFC.sqrt (diagOp A B) = diagOp (CFC.sqrt A) (CFC.sqrt B) := by
  refine CFC.sqrt_unique (a := diagOp A B) (b := diagOp (CFC.sqrt A) (CFC.sqrt B)) ?_ ?_
  · change diagOp (CFC.sqrt A) (CFC.sqrt B) ∘L diagOp (CFC.sqrt A) (CFC.sqrt B) = diagOp A B
    rw [diagOp_comp]
    simp_rw [← ContinuousLinearMap.mul_def]
    rw [CFC.sqrt_mul_sqrt_self A hA, CFC.sqrt_mul_sqrt_self B hB]
  · exact ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (diagOp_isPositive (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg A))
        (ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg B)))

private def offDiagOp (T : H →L[ℂ] H) : WithLp 2 (H × H) →L[ℂ] WithLp 2 (H × H) where
  toFun p := WithLp.toLp 2 (0, T (WithLp.ofLp p).1)
  map_add' p q := by apply WithLp.ofLp_injective; simp
  map_smul' c p := by apply WithLp.ofLp_injective; simp
  cont := by
    refine Continuous.comp (WithLp.prod_continuous_toLp 2 H H) ?_
    exact Continuous.prodMk continuous_const
      (T.continuous.comp (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 H H)))

/-- Intertwining relation: `T ∘L D_T = D_{T†} ∘L T`. -/
theorem comp_defect_eq_defect_adjoint_comp {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    T ∘L defect T = defect (T†) ∘L T := by
  have hTadj : ‖T†‖ ≤ 1 := by
    simpa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T] using hT
  have hA : 0 ≤ 1 - T† ∘L T := oneSubAdjComp_nonneg hT
  have hB : 0 ≤ 1 - T ∘L T† := by
    have h := oneSubAdjComp_nonneg hTadj
    simpa [ContinuousLinearMap.adjoint_adjoint] using h
  let S := diagOp (1 - T† ∘L T) (1 - T ∘L T†)
  let J := offDiagOp T
  have hSJ : Commute S J := by
    rw [commute_iff_eq]
    ext p
    apply WithLp.ofLp_injective
    simp [S, J, diagOp, offDiagOp, ContinuousLinearMap.mul_def]
  have h_sqrt_comm : Commute (CFC.sqrt S) J := by
    rw [CFC.sqrt_eq_cfc]
    exact Commute.cfc_nnreal hSJ NNReal.sqrt
  have h_diag : CFC.sqrt S = diagOp (defect T) (defect (T†)) := by
    have h := diagOp_sqrt hA hB
    simpa [S, defect, ContinuousLinearMap.adjoint_adjoint] using h
  rw [h_diag, commute_iff_eq] at h_sqrt_comm
  ext x
  have h_pt := congrArg (fun p => (WithLp.ofLp p).2)
    (congrArg (fun L => L (WithLp.toLp 2 (x, 0))) h_sqrt_comm)
  simpa [J, diagOp, offDiagOp] using h_pt.symm

/-- Adjoint intertwining relation: `D_T ∘L T† = T† ∘L D_{T†}`. -/
theorem defect_comp_adjoint_eq_adjoint_comp_defect {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    defect T ∘L T† = T† ∘L defect (T†) := by
  have h := congrArg ContinuousLinearMap.adjoint (comp_defect_eq_defect_adjoint_comp hT)
  simpa [ContinuousLinearMap.adjoint_comp, defect_adjoint] using h

end DefectOperators

section SchaefferDilation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def schaefferFun (T : H →L[ℂ] H) (f : ℤ → H) (k : ℤ) : H :=
  if k = 0 then T (f 0) + defect (T†) (f (-1))
  else if k = 1 then defect T (f 0) - (T†) (f (-1))
  else f (k - 1)

def schaefferAdjFun (T : H →L[ℂ] H) (g : ℤ → H) (k : ℤ) : H :=
  if k = -1 then defect (T†) (g 0) - T (g 1)
  else if k = 0 then (T†) (g 0) + defect T (g 1)
  else g (k + 1)

lemma halmos_norm_sq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (x y : H) :
    ‖T x + defect (T†) y‖ ^ 2 + ‖defect T x - (T†) y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  have h_re : ∀ z : H, ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := fun z => by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h_re, h_re, h_re, h_re, ← Complex.add_re, ← Complex.add_re]
  congr 1
  have h1 : ⟪T x, T x⟫_ℂ + ⟪defect T x, defect T x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right T x (T x),
      ← ContinuousLinearMap.adjoint_inner_right (defect T) x (defect T x),
      defect_adjoint, ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      defect_comp_defect hT]
    simp [inner_sub_right]
  have h2 : ⟪defect (T†) y, defect (T†) y⟫_ℂ + ⟪(T†) y, (T†) y⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right (defect (T†)) y (defect (T†) y),
      defect_adjoint, ← ContinuousLinearMap.adjoint_inner_right (T†) y ((T†) y),
      ContinuousLinearMap.adjoint_adjoint, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.comp_apply, defect_adjoint_comp_defect_adjoint hT]
    simp [inner_sub_right]
  have h3 : ⟪T x, defect (T†) y⟫_ℂ = ⟪defect T x, (T†) y⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right T x (defect (T†) y)]
    rw [← ContinuousLinearMap.comp_apply, ← defect_comp_adjoint_eq_adjoint_comp_defect hT,
      ContinuousLinearMap.comp_apply]
    nth_rw 1 [← defect_adjoint T]
    exact ContinuousLinearMap.adjoint_inner_right (defect T) x ((T†) y)
  have h4 : ⟪defect (T†) y, T x⟫_ℂ = ⟪(T†) y, defect T x⟫_ℂ := by
    calc ⟪defect (T†) y, T x⟫_ℂ
        = starRingEnd ℂ ⟪T x, defect (T†) y⟫_ℂ := (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪defect T x, (T†) y⟫_ℂ := by rw [h3]
      _ = ⟪(T†) y, defect T x⟫_ℂ := inner_conj_symm _ _
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  rw [h3, h4, ← h1, ← h2]
  ring

lemma schaefferFun_memℓp (T : H →L[ℂ] H) (f : lp (fun _ : ℤ => H) 2) :
    Memℓp (schaefferFun T f) 2 := by
  refine Memℓp.of_summable (by norm_num) ?_
  have h_shift : Summable (fun k : ℤ => ‖f (k - 1)‖ ^ (2 : ℝ≥0∞).toReal) :=
    (Equiv.subRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp f).summable (by norm_num))
  rw [← Finset.summable_compl_iff ({0, 1} : Finset ℤ)]
  refine (h_shift.subtype _).congr fun k => ?_
  have hk0 : (k : ℤ) ≠ 0 := fun h => k.2 (by simp [h])
  have hk1 : (k : ℤ) ≠ 1 := fun h => k.2 (by simp [h])
  simp [schaefferFun, hk0, hk1]

lemma schaefferAdjFun_memℓp (T : H →L[ℂ] H) (g : lp (fun _ : ℤ => H) 2) :
    Memℓp (schaefferAdjFun T g) 2 := by
  refine Memℓp.of_summable (by norm_num) ?_
  have h_shift : Summable (fun k : ℤ => ‖g (k + 1)‖ ^ (2 : ℝ≥0∞).toReal) :=
    (Equiv.addRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp g).summable (by norm_num))
  rw [← Finset.summable_compl_iff ({-1, 0} : Finset ℤ)]
  refine (h_shift.subtype _).congr fun k => ?_
  have hkm1 : (k : ℤ) ≠ -1 := fun h => k.2 (by simp [h])
  have hk0 : (k : ℤ) ≠ 0 := fun h => k.2 (by simp [h])
  simp [schaefferAdjFun, hkm1, hk0]

def schaefferLM (T : H →L[ℂ] H) :
    lp (fun _ : ℤ => H) 2 →ₗ[ℂ] lp (fun _ : ℤ => H) 2 where
  toFun f := ⟨schaefferFun T f, schaefferFun_memℓp T f⟩
  map_add' f g := by
    ext k
    simp only [lp.coeFn_add, Pi.add_apply, schaefferFun]
    split_ifs <;> simp [map_add, add_add_add_comm, add_sub_add_comm]
  map_smul' c f := by
    ext k
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, schaefferFun]
    split_ifs <;> simp [map_smul, smul_add, smul_sub]

def schaefferAdjLM (T : H →L[ℂ] H) :
    lp (fun _ : ℤ => H) 2 →ₗ[ℂ] lp (fun _ : ℤ => H) 2 where
  toFun g := ⟨schaefferAdjFun T g, schaefferAdjFun_memℓp T g⟩
  map_add' f g := by
    ext k
    simp only [lp.coeFn_add, Pi.add_apply, schaefferAdjFun]
    split_ifs <;> simp [map_add, add_add_add_comm, add_sub_add_comm]
  map_smul' c g := by
    ext k
    simp only [lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply, schaefferAdjFun]
    split_ifs <;> simp [map_smul, smul_add, smul_sub]

lemma schaefferLM_isometry {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (f : lp (fun _ : ℤ => H) 2) : ‖schaefferLM T f‖ = ‖f‖ := by
  have h_sq_eq : ‖schaefferLM T f‖ ^ 2 = ‖f‖ ^ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_norm_sq : ∀ u : lp (fun _ : ℤ => H) 2, ‖u‖ ^ 2 = ∑' k : ℤ, ‖u k‖ ^ 2 := fun u => by
      have hu := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
      simpa [h2] using hu
    rw [h_norm_sq, h_norm_sq]
    have hA : Summable (fun k : ℤ => ‖(schaefferLM T f) k‖ ^ 2) := by
      have hs := (lp.memℓp (schaefferLM T f)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simpa [h2] using hs
    have hB : Summable (fun k : ℤ => ‖f (k - 1)‖ ^ 2) := by
      have hs := (Equiv.subRight (1 : ℤ)).summable_iff.mpr
        ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
      simpa [h2, Function.comp_def] using hs
    have h_diff : (∑' k : ℤ, (‖(schaefferLM T f) k‖ ^ 2 - ‖f (k - 1)‖ ^ 2)) = 0 := by
      rw [tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun k hk => ?_]
      · rw [Finset.sum_pair (by norm_num)]
        have h0 : (schaefferLM T f) 0 = T (f 0) + defect (T†) (f (-1)) := by
          simp [schaefferLM, schaefferFun]
        have h1 : (schaefferLM T f) 1 = defect T (f 0) - (T†) (f (-1)) := by
          simp [schaefferLM, schaefferFun]
        rw [h0, h1]
        have h_hal := halmos_norm_sq hT (f 0) (f (-1))
        simp only [zero_sub, sub_self]
        linarith
      · have hk0 : k ≠ 0 := fun h => hk (by simp [h])
        have hk1 : k ≠ 1 := fun h => hk (by simp [h])
        simp [schaefferLM, schaefferFun, hk0, hk1]
    have h_sub := hA.tsum_sub hB
    rw [h_diff] at h_sub
    have h_eq : ∑' k : ℤ, ‖(schaefferLM T f) k‖ ^ 2 = ∑' k : ℤ, ‖f (k - 1)‖ ^ 2 := by linarith
    rw [h_eq]
    exact (Equiv.subRight (1 : ℤ)).tsum_eq (fun k => ‖f k‖ ^ 2)
  nlinarith [norm_nonneg (schaefferLM T f), norm_nonneg f]

lemma schaefferAdjLM_isometry {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1)
    (g : lp (fun _ : ℤ => H) 2) : ‖schaefferAdjLM T g‖ = ‖g‖ := by
  have h_sq_eq : ‖schaefferAdjLM T g‖ ^ 2 = ‖g‖ ^ 2 := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    have h_norm_sq : ∀ u : lp (fun _ : ℤ => H) 2, ‖u‖ ^ 2 = ∑' k : ℤ, ‖u k‖ ^ 2 := fun u => by
      have hu := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) u
      simpa [h2] using hu
    rw [h_norm_sq, h_norm_sq]
    have hA : Summable (fun k : ℤ => ‖(schaefferAdjLM T g) k‖ ^ 2) := by
      have hs := (lp.memℓp (schaefferAdjLM T g)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      simpa [h2] using hs
    have hB : Summable (fun k : ℤ => ‖g (k + 1)‖ ^ 2) := by
      have hs := (Equiv.addRight (1 : ℤ)).summable_iff.mpr
        ((lp.memℓp g).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))
      simpa [h2, Function.comp_def] using hs
    have h_diff : (∑' k : ℤ, (‖(schaefferAdjLM T g) k‖ ^ 2 - ‖g (k + 1)‖ ^ 2)) = 0 := by
      rw [tsum_eq_sum (s := ({-1, 0} : Finset ℤ)) fun k hk => ?_]
      · rw [Finset.sum_pair (by norm_num)]
        have hm1 : (schaefferAdjLM T g) (-1) = defect (T†) (g 0) - T (g 1) := by
          simp [schaefferAdjLM, schaefferAdjFun]
        have h0 : (schaefferAdjLM T g) 0 = (T†) (g 0) + defect T (g 1) := by
          simp [schaefferAdjLM, schaefferAdjFun]
        rw [hm1, h0]
        have hTadj : ‖T†‖ ≤ 1 := by
          simpa [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint T] using hT
        have h_hal := halmos_norm_sq hTadj (g 0) (g 1)
        simp only [ContinuousLinearMap.adjoint_adjoint] at h_hal
        simp only [neg_add_cancel, zero_add]
        linarith
      · have hkm1 : k ≠ -1 := fun h => hk (by simp [h])
        have hk0 : k ≠ 0 := fun h => hk (by simp [h])
        simp [schaefferAdjLM, schaefferAdjFun, hkm1, hk0]
    have h_sub := hA.tsum_sub hB
    rw [h_diff] at h_sub
    have h_eq : ∑' k : ℤ, ‖(schaefferAdjLM T g) k‖ ^ 2 = ∑' k : ℤ, ‖g (k + 1)‖ ^ 2 := by linarith
    rw [h_eq]
    exact (Equiv.addRight (1 : ℤ)).tsum_eq (fun k => ‖g k‖ ^ 2)
  nlinarith [norm_nonneg (schaefferAdjLM T g), norm_nonneg g]

/-- Schäffer's unitary dilation operator `U` on `lp (fun _ : ℤ => H) 2` for a contraction `T`. -/
def schaefferDilation {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2 :=
  ({ toLinearMap := schaefferLM T
     norm_map' := schaefferLM_isometry hT } :
    lp (fun _ : ℤ => H) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ => H) 2).toContinuousLinearMap

private def schaefferDilationAdj {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2 :=
  ({ toLinearMap := schaefferAdjLM T
     norm_map' := schaefferAdjLM_isometry hT } :
    lp (fun _ : ℤ => H) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ => H) 2).toContinuousLinearMap

private lemma schaefferDilation_adjoint_eq {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    (schaefferDilation hT)† = schaefferDilationAdj hT := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro g f
  change ⟪schaefferAdjLM T g, f⟫_ℂ = ⟪g, schaefferLM T f⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let shiftL : lp (fun _ : ℤ => H) 2 :=
    ⟨fun k => g (k + 1), Memℓp.of_summable (by norm_num)
      ((Equiv.addRight (1 : ℤ)).summable_iff.mpr ((lp.memℓp g).summable (by norm_num)))⟩
  have hA1 : Summable (fun k : ℤ => ⟪(schaefferAdjLM T g) k, f k⟫_ℂ) :=
    lp.summable_inner (schaefferAdjLM T g) f
  have hB1 : Summable (fun k : ℤ => ⟪g (k + 1), f k⟫_ℂ) :=
    lp.summable_inner shiftL f
  have hA2 : Summable (fun k : ℤ => ⟪g k, (schaefferLM T f) k⟫_ℂ) :=
    lp.summable_inner g (schaefferLM T f)
  have hB2 : Summable (fun k : ℤ => ⟪g k, f (k - 1)⟫_ℂ) := by
    have hs := (Equiv.subRight (1 : ℤ)).summable_iff.mpr hB1
    refine hs.congr fun k => ?_
    simp
  have h_lhs : (∑' k : ℤ, ⟪(schaefferAdjLM T g) k, f k⟫_ℂ) -
      ∑' k : ℤ, ⟪g (k + 1), f k⟫_ℂ =
      (⟪defect (T†) (g 0) - T (g 1), f (-1)⟫_ℂ - ⟪g 0, f (-1)⟫_ℂ) +
      (⟪(T†) (g 0) + defect T (g 1), f 0⟫_ℂ - ⟪g 1, f 0⟫_ℂ) := by
    rw [← hA1.tsum_sub hB1, tsum_eq_sum (s := ({-1, 0} : Finset ℤ)) fun k hk => ?_]
    · rw [Finset.sum_pair (by norm_num)]
      have hm1 : (schaefferAdjLM T g) (-1) = defect (T†) (g 0) - T (g 1) := by
        simp [schaefferAdjLM, schaefferAdjFun]
      have h0 : (schaefferAdjLM T g) 0 = (T†) (g 0) + defect T (g 1) := by
        simp [schaefferAdjLM, schaefferAdjFun]
      rw [hm1, h0]
      simp
    · have hkm1 : k ≠ -1 := fun h => hk (by simp [h])
      have hk0 : k ≠ 0 := fun h => hk (by simp [h])
      simp [schaefferAdjLM, schaefferAdjFun, hkm1, hk0]
  have h_rhs : (∑' k : ℤ, ⟪g k, (schaefferLM T f) k⟫_ℂ) -
      ∑' k : ℤ, ⟪g k, f (k - 1)⟫_ℂ =
      (⟪g 0, T (f 0) + defect (T†) (f (-1))⟫_ℂ - ⟪g 0, f (-1)⟫_ℂ) +
      (⟪g 1, defect T (f 0) - (T†) (f (-1))⟫_ℂ - ⟪g 1, f 0⟫_ℂ) := by
    rw [← hA2.tsum_sub hB2, tsum_eq_sum (s := ({0, 1} : Finset ℤ)) fun k hk => ?_]
    · rw [Finset.sum_pair (by norm_num)]
      have h0 : (schaefferLM T f) 0 = T (f 0) + defect (T†) (f (-1)) := by
        simp [schaefferLM, schaefferFun]
      have h1 : (schaefferLM T f) 1 = defect T (f 0) - (T†) (f (-1)) := by
        simp [schaefferLM, schaefferFun]
      rw [h0, h1]
      simp
    · have hk0 : k ≠ 0 := fun h => hk (by simp [h])
      have hk1 : k ≠ 1 := fun h => hk (by simp [h])
      simp [schaefferLM, schaefferFun, hk0, hk1]
  have h_shift_eq : ∑' k : ℤ, ⟪g (k + 1), f k⟫_ℂ = ∑' k : ℤ, ⟪g k, f (k - 1)⟫_ℂ := by
    rw [← (Equiv.subRight (1 : ℤ)).tsum_eq (fun k => ⟪g (k + 1), f k⟫_ℂ)]
    congr 1
    ext k
    simp
  have h_fin :
      (⟪defect (T†) (g 0) - T (g 1), f (-1)⟫_ℂ - ⟪g 0, f (-1)⟫_ℂ) +
      (⟪(T†) (g 0) + defect T (g 1), f 0⟫_ℂ - ⟪g 1, f 0⟫_ℂ) =
      (⟪g 0, T (f 0) + defect (T†) (f (-1))⟫_ℂ - ⟪g 0, f (-1)⟫_ℂ) +
      (⟪g 1, defect T (f 0) - (T†) (f (-1))⟫_ℂ - ⟪g 1, f 0⟫_ℂ) := by
    simp only [inner_sub_left, inner_add_left, inner_add_right, inner_sub_right]
    nth_rw 1 [← defect_adjoint (T†)]
    rw [ContinuousLinearMap.adjoint_inner_left (defect (T†))]
    rw [← ContinuousLinearMap.adjoint_inner_right T]
    rw [ContinuousLinearMap.adjoint_inner_left T]
    nth_rw 1 [← defect_adjoint T]
    rw [ContinuousLinearMap.adjoint_inner_left (defect T)]
    ring
  linear_combination h_lhs - h_rhs + h_shift_eq + h_fin

/-- Schäffer's dilation `U` is unitary: `U† ∘L U = 1` and `U ∘L U† = 1`. -/
theorem schaefferDilation_unitary {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    (schaefferDilation hT)† ∘L schaefferDilation hT = 1 ∧
    schaefferDilation hT ∘L (schaefferDilation hT)† = 1 := by
  rw [schaefferDilation_adjoint_eq hT]
  constructor
  · ext f k
    change (schaefferAdjLM T (schaefferLM T f)) k = f k
    simp only [schaefferAdjLM, schaefferAdjFun, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2
    · subst h1
      have h0 : (schaefferLM T f) 0 = T (f 0) + defect (T†) (f (-1)) := by
        simp [schaefferLM, schaefferFun]
      have h1' : (schaefferLM T f) 1 = defect T (f 0) - (T†) (f (-1)) := by
        simp [schaefferLM, schaefferFun]
      rw [h0, h1', map_add, map_sub]
      have h_int : defect (T†) (T (f 0)) = T (defect T (f 0)) :=
        congrArg (fun L => L (f 0)) (comp_defect_eq_defect_adjoint_comp hT).symm
      have h_id : defect (T†) (defect (T†) (f (-1))) + T ((T†) (f (-1))) = f (-1) := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
          defect_adjoint_comp_defect_adjoint hT]
        simp
      rw [h_int]
      abel_nf
      exact h_id
    · subst h2
      have h0 : (schaefferLM T f) 0 = T (f 0) + defect (T†) (f (-1)) := by
        simp [schaefferLM, schaefferFun]
      have h1' : (schaefferLM T f) 1 = defect T (f 0) - (T†) (f (-1)) := by
        simp [schaefferLM, schaefferFun]
      rw [h0, h1', map_add, map_sub]
      have h_int : (T†) (defect (T†) (f (-1))) = defect T ((T†) (f (-1))) :=
        congrArg (fun L => L (f (-1))) (defect_comp_adjoint_eq_adjoint_comp_defect hT).symm
      have h_id : (T†) (T (f 0)) + defect T (defect T (f 0)) = f 0 := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
          defect_comp_defect hT]
        simp
      rw [h_int]
      abel_nf
      exact h_id
    · have hk0 : k + 1 ≠ 0 := fun h => h1 (by linarith)
      have hk1 : k + 1 ≠ 1 := fun h => h2 (by linarith)
      simp [schaefferLM, schaefferFun, hk0, hk1]
  · ext g k
    change (schaefferLM T (schaefferAdjLM T g)) k = g k
    simp only [schaefferLM, schaefferFun, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h1 h2
    · subst h1
      have h0 : (schaefferAdjLM T g) 0 = (T†) (g 0) + defect T (g 1) := by
        simp [schaefferAdjLM, schaefferAdjFun]
      have hm1 : (schaefferAdjLM T g) (-1) = defect (T†) (g 0) - T (g 1) := by
        simp [schaefferAdjLM, schaefferAdjFun]
      rw [h0, hm1, map_add, map_sub]
      have h_int : T (defect T (g 1)) = defect (T†) (T (g 1)) :=
        congrArg (fun L => L (g 1)) (comp_defect_eq_defect_adjoint_comp hT)
      have h_id : T ((T†) (g 0)) + defect (T†) (defect (T†) (g 0)) = g 0 := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
          defect_adjoint_comp_defect_adjoint hT]
        simp
      rw [h_int]
      abel_nf
      exact h_id
    · subst h2
      have h0 : (schaefferAdjLM T g) 0 = (T†) (g 0) + defect T (g 1) := by
        simp [schaefferAdjLM, schaefferAdjFun]
      have hm1 : (schaefferAdjLM T g) (-1) = defect (T†) (g 0) - T (g 1) := by
        simp [schaefferAdjLM, schaefferAdjFun]
      rw [h0, hm1, map_add, map_sub]
      have h_int : defect T ((T†) (g 0)) = (T†) (defect (T†) (g 0)) :=
        congrArg (fun L => L (g 0)) (defect_comp_adjoint_eq_adjoint_comp_defect hT)
      have h_id : defect T (defect T (g 1)) + (T†) (T (g 1)) = g 1 := by
        rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
          defect_comp_defect hT]
        simp
      rw [h_int]
      abel_nf
      exact h_id
    · have hkm1 : k - 1 ≠ -1 := fun h => h1 (by linarith)
      have hk0 : k - 1 ≠ 0 := fun h => h2 (by linarith)
      simp [schaefferAdjLM, schaefferAdjFun, hkm1, hk0]

private lemma schaefferDilation_pow_aux {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (n : ℕ) (x : H) :
    (∀ k : ℤ, k < 0 → ((schaefferDilation hT)^[n]
      (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 0 x)) k = 0) ∧
    ((schaefferDilation hT)^[n]
      (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 0 x)) 0 = T^[n] x := by
  induction n with
  | zero =>
    refine ⟨fun k hk => ?_, ?_⟩
    · simp [lp.singleContinuousLinearMap_apply, ne_of_lt hk]
    · simp [lp.singleContinuousLinearMap_apply]
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    let u := (schaefferDilation hT)^[n]
      (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 0 x)
    have h_apply : ∀ k : ℤ, (schaefferDilation hT u) k = schaefferFun T u k := fun _ => by
      simp [schaefferDilation, schaefferLM]
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [h_apply]
      have hk0 : k ≠ 0 := ne_of_lt hk
      have hk1 : k ≠ 1 := by linarith
      simp only [schaefferFun, hk0, ↓reduceIte, hk1]
      exact ih.1 (k - 1) (by linarith)
    · rw [h_apply]
      simp only [schaefferFun, ↓reduceIte]
      rw [ih.2, ih.1 (-1) (by norm_num), map_zero, add_zero]

/-- Power dilation property for Schäffer's unitary dilation:
`P₀ U^n ι₀ = T^n` for every `n : ℕ` and `x ∈ H`. -/
theorem schaefferDilation_pow_eval_zero {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) (n : ℕ) (x : H) :
    lp.evalCLM ℂ (fun _ : ℤ => H) 2 0 ((schaefferDilation hT)^[n]
      (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 0 x)) = T^[n] x :=
  (schaefferDilation_pow_aux hT n x).2

/-- **Sz.-Nagy's dilation theorem**: every contraction `T : H →L[ℂ] H` (`‖T‖ ≤ 1`) on a
complex Hilbert space `H` admits a unitary dilation `U` on `lp (fun _ : ℤ => H) 2`
such that `P₀ (U^[n] (ι₀ x)) = T^[n] x` for all `n : ℕ` and `x : H`. -/
theorem sz_nagy_dilation {T : H →L[ℂ] H} (hT : ‖T‖ ≤ 1) :
    ∃ U : lp (fun _ : ℤ => H) 2 →L[ℂ] lp (fun _ : ℤ => H) 2,
      (U† ∘L U = 1 ∧ U ∘L U† = 1) ∧
      ∀ (n : ℕ) (x : H),
        lp.evalCLM ℂ (fun _ : ℤ => H) 2 0
          (U^[n] (lp.singleContinuousLinearMap ℂ (fun _ : ℤ => H) 2 0 x)) = T^[n] x :=
  ⟨schaefferDilation hT, schaefferDilation_unitary hT, schaefferDilation_pow_eval_zero hT⟩

end SchaefferDilation

end

end SzNagyDilation
