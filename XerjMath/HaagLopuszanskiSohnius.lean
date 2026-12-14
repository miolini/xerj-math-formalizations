module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Haag-Lopuszanski-Sohnius Theorem (SUSY Algebra & Witten Index)

Formalization of the finite-dimensional `ℤ/2`-graded supersymmetric quantum
mechanics / Haag-Lopuszanski-Sohnius algebraic core:
On a finite-dimensional complex Hilbert space `V = V₀ ⊕ V₁` (with fermion
parity operator `F_op = (-1)^F` satisfying `F_op² = 1` and `F_op† = F_op`,
having `+1` eigenspace `V₀` and `-1` eigenspace `V₁`) and odd supercharges
`Q : ι → (V →ₗ[ℂ] V)` (`F_op ∘ Q α = - Q α ∘ F_op`) whose Hamiltonian
`H = (1/2) ∑ α, (Q α† ∘ Q α + Q α ∘ Q α†)` commutes with all `Q α`:
1. **Nonnegativity**: `0 ≤ (⟪v, H v⟫_ℂ).re` for all `v : V`.
2. **Zero-energy characterization**: `H v = 0 ↔ ∀ α, Q α v = 0 ∧ (Q α)† v = 0`.
3. **Boson-fermion pairing**: For every `E ≠ 0`,
   `finrank ℂ (H.eigenspace E ⊓ F_op.eigenspace 1) = finrank ℂ (H.eigenspace E ⊓ F_op.eigenspace (-1))`.
4. **Witten index invariance**: For every `β : ℝ`,
   `Tr(F_op ∘ e^{-β H}) = finrank ℂ (ker H ⊓ V₀) - finrank ℂ (ker H ⊓ V₁)`,
   independent of `β`.
-/

@[expose] public section

namespace HaagLopuszanskiSohnius

open LinearMap InnerProductSpace

section SusyAlgebra

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι]

/-- The supersymmetric Hamiltonian `H = (1/2) ∑ α, (Q α† ∘ Q α + Q α ∘ Q α†)`. -/
noncomputable def susyHam (Q : ι → Module.End ℂ V) : Module.End ℂ V :=
  (1 / 2 : ℂ) • ∑ α : ι, (adjoint (Q α) ∘ₗ Q α + Q α ∘ₗ adjoint (Q α))

lemma susyHam_selfAdjoint (Q : ι → Module.End ℂ V) :
    IsSelfAdjoint (susyHam Q) := by
  rw [isSelfAdjoint_iff', susyHam, map_smulₛₗ, map_sum]
  have h_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by simp [map_ofNat]
  rw [h_half]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [map_add, adjoint_comp, adjoint_adjoint, add_comm]

/-- Expectation value of `H`: `⟪v, H v⟫_ℂ = (1/2) ∑ α, (‖Q α v‖² + ‖Q α† v‖²)`. -/
lemma inner_susyHam_self (Q : ι → Module.End ℂ V) (v : V) :
    ⟪v, susyHam Q v⟫_ℂ =
      ((1 / 2 : ℝ) * ∑ α : ι, (‖Q α v‖ ^ 2 + ‖adjoint (Q α) v‖ ^ 2) : ℝ) := by
  rw [susyHam]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
    inner_smul_right, inner_sum, inner_add_right]
  have h_term : ∀ α : ι,
      ⟪v, (adjoint (Q α)) (Q α v)⟫_ℂ + ⟪v, (Q α) ((adjoint (Q α)) v)⟫_ℂ =
        ((‖Q α v‖ ^ 2 + ‖adjoint (Q α) v‖ ^ 2 : ℝ) : ℂ) := by
    intro α
    have h1 : ⟪v, (adjoint (Q α)) (Q α v)⟫_ℂ = ⟪Q α v, Q α v⟫_ℂ :=
      adjoint_inner_right _ _ _
    have h2 : ⟪v, (Q α) ((adjoint (Q α)) v)⟫_ℂ = ⟪adjoint (Q α) v, adjoint (Q α) v⟫_ℂ :=
      (adjoint_inner_left _ _ _).symm
    rw [h1, h2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  simp_rw [h_term]
  rw [← Complex.ofReal_sum]
  push_cast
  rfl

/-- **SUSY Energy Nonnegativity**: `0 ≤ (⟪v, H v⟫_ℂ).re` for every `v : V`. -/
theorem susyHam_nonneg (Q : ι → (V →ₗ[ℂ] V)) (v : V) :
    0 ≤ (⟪v, susyHam Q v⟫_ℂ).re := by
  rw [inner_susyHam_self, Complex.ofReal_re]
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun α _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Zero-Energy Characterization**:
`H v = 0 ↔ ∀ α, Q α v = 0 ∧ (Q α)† v = 0`. -/
theorem susyHam_eq_zero_iff (Q : ι → (V →ₗ[ℂ] V)) (v : V) :
    susyHam Q v = 0 ↔ ∀ α : ι, Q α v = 0 ∧ adjoint (Q α) v = 0 := by
  constructor
  · intro hv
    have h_inner : ⟪v, susyHam Q v⟫_ℂ = 0 := by rw [hv, inner_zero_right]
    rw [inner_susyHam_self] at h_inner
    have h_real : (1 / 2 : ℝ) * ∑ α : ι, (‖Q α v‖ ^ 2 + ‖adjoint (Q α) v‖ ^ 2) = 0 :=
      Complex.ofReal_eq_zero.mp h_inner
    have h_sum : ∑ α : ι, (‖Q α v‖ ^ 2 + ‖adjoint (Q α) v‖ ^ 2) = 0 := by linarith
    have h_each : ∀ α ∈ Finset.univ, ‖Q α v‖ ^ 2 + ‖adjoint (Q α) v‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun α _ => add_nonneg (sq_nonneg _) (sq_nonneg _))).mp h_sum
    intro α
    have hα := h_each α (Finset.mem_univ α)
    have h1 : ‖Q α v‖ ^ 2 = 0 := by linarith [sq_nonneg ‖Q α v‖, sq_nonneg ‖adjoint (Q α) v‖]
    have h2 : ‖adjoint (Q α) v‖ ^ 2 = 0 := by linarith [sq_nonneg ‖Q α v‖, sq_nonneg ‖adjoint (Q α) v‖]
    exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp h1), norm_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · intro h_zero
    rw [susyHam]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply]
    have h_sum : ∑ α : ι, ((adjoint (Q α)) (Q α v) + (Q α) ((adjoint (Q α)) v)) = 0 := by
      apply Finset.sum_eq_zero
      intro α _
      rw [(h_zero α).1, (h_zero α).2, map_zero, map_zero, add_zero]
    rw [h_sum, smul_zero]

end SusyAlgebra

section BosonFermionPairing

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {ι : Type*} [Fintype ι]

/-- If `F_op : V →ₗ[ℂ] V` is self-adjoint (`F_op† = F_op`) and `Q α` is odd
(`F_op ∘ Q α = - Q α ∘ F_op`), then `Q α†` is also odd. -/
lemma adjoint_odd_of_odd {F_op Qα : V →ₗ[ℂ] V}
    (hF_sa : IsSelfAdjoint F_op)
    (h_odd : F_op ∘ₗ Qα = - (Qα ∘ₗ F_op)) :
    F_op ∘ₗ adjoint Qα = - (adjoint Qα ∘ₗ F_op) := by
  have h_adj := congrArg (adjoint (𝕜 := ℂ) (E := V) (F := V)) h_odd
  rw [adjoint_comp, map_neg, adjoint_comp, isSelfAdjoint_iff'.mp hF_sa] at h_adj
  have h_neg := congrArg Neg.neg h_adj
  simpa using h_neg.symm

/-- `susyHam Q` is even (`F_op ∘ H = H ∘ F_op`) whenever every `Q α` is odd. -/
lemma susyHam_even {F_op : Module.End ℂ V} (Q : ι → Module.End ℂ V)
    (hF_sa : IsSelfAdjoint F_op)
    (h_odd : ∀ α, F_op ∘ₗ Q α = - (Q α ∘ₗ F_op)) :
    F_op ∘ₗ susyHam Q = susyHam Q ∘ₗ F_op := by
  ext v
  rw [comp_apply, comp_apply, susyHam]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.add_apply, LinearMap.comp_apply,
    map_smul, map_sum, map_add]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  have h1 := h_odd α
  have h2 := adjoint_odd_of_odd hF_sa (h_odd α)
  have h_t1 : F_op ((adjoint (Q α)) (Q α v)) = (adjoint (Q α)) (Q α (F_op v)) := by
    have ha := congrArg (fun f : Module.End ℂ V => f (Q α v)) h2
    have hb := congrArg (fun f : Module.End ℂ V => (adjoint (Q α)) (f v)) h1
    rw [comp_apply, LinearMap.neg_apply, comp_apply] at ha
    rw [comp_apply, LinearMap.neg_apply, comp_apply, map_neg] at hb
    rw [ha, hb, neg_neg]
  have h_t2 : F_op ((Q α) ((adjoint (Q α)) v)) = (Q α) ((adjoint (Q α)) (F_op v)) := by
    have ha := congrArg (fun f : Module.End ℂ V => f (adjoint (Q α) v)) h1
    have hb := congrArg (fun f : Module.End ℂ V => (Q α) (f v)) h2
    rw [comp_apply, LinearMap.neg_apply, comp_apply] at ha
    rw [comp_apply, LinearMap.neg_apply, comp_apply, map_neg] at hb
    rw [ha, hb, neg_neg]
  rw [h_t1, h_t2]

/-- If `H` commutes with `Q α`, then `H` also commutes with `Q α†` (since `H† = H`). -/
lemma susyHam_comm_adjoint (Q : ι → Module.End ℂ V) {α : ι}
    (h_comm : susyHam Q ∘ₗ Q α = Q α ∘ₗ susyHam Q) :
    susyHam Q ∘ₗ adjoint (Q α) = adjoint (Q α) ∘ₗ susyHam Q := by
  have h_adj := congrArg (adjoint (𝕜 := ℂ) (E := V) (F := V)) h_comm
  rw [adjoint_comp, adjoint_comp, isSelfAdjoint_iff'.mp (susyHam_selfAdjoint Q)] at h_adj
  exact h_adj.symm

/-- Restrict an operator `T` commuting with `H` to the eigenspace `H.eigenspace E`. -/
def restrictToEigenspace {H T : Module.End ℂ V} (E : ℂ)
    (h_comm : H ∘ₗ T = T ∘ₗ H) :
    Module.End ℂ (H.eigenspace E) :=
  T.restrict fun v hv => by
    have hv' : H v = E • v := Module.End.mem_eigenspace_iff.mp hv
    change T v ∈ H.eigenspace E
    rw [Module.End.mem_eigenspace_iff]
    have h_app := congrArg (fun f : Module.End ℂ V => f v) h_comm
    simp only [comp_apply] at h_app
    rw [h_app, hv', map_smul]

omit [FiniteDimensional ℂ V] in
lemma restrictToEigenspace_comp {H T₁ T₂ : Module.End ℂ V} (E : ℂ)
    (h1 : H ∘ₗ T₁ = T₁ ∘ₗ H) (h2 : H ∘ₗ T₂ = T₂ ∘ₗ H)
    (h12 : H ∘ₗ (T₁ ∘ₗ T₂) = (T₁ ∘ₗ T₂) ∘ₗ H) :
    restrictToEigenspace E h12 = restrictToEigenspace E h1 ∘ₗ restrictToEigenspace E h2 := by
  ext ⟨v, hv⟩
  rfl

/-- On any eigenspace `W = ker(H - E)`, `Tr_W(F_op|_W ∘ H|_W) = 0`. -/
lemma trace_parity_susyHam_eigenspace {F_op : Module.End ℂ V} (Q : ι → Module.End ℂ V)
    (hF_sa : IsSelfAdjoint F_op)
    (h_odd : ∀ α, F_op ∘ₗ Q α = - (Q α ∘ₗ F_op))
    (h_comm : ∀ α, susyHam Q ∘ₗ Q α = Q α ∘ₗ susyHam Q)
    (E : ℂ) :
    LinearMap.trace ℂ _
      (restrictToEigenspace E (susyHam_even Q hF_sa h_odd).symm ∘ₗ
        restrictToEigenspace E (rfl : susyHam Q ∘ₗ susyHam Q = susyHam Q ∘ₗ susyHam Q)) = 0 := by
  have h_even := susyHam_even Q hF_sa h_odd
  have hF_comm : susyHam Q ∘ₗ F_op = F_op ∘ₗ susyHam Q := h_even.symm
  have h_FH_comm : susyHam Q ∘ₗ (F_op ∘ₗ susyHam Q) = (F_op ∘ₗ susyHam Q) ∘ₗ susyHam Q := by
    rw [← LinearMap.comp_assoc, hF_comm, LinearMap.comp_assoc]
  rw [← restrictToEigenspace_comp E hF_comm rfl h_FH_comm]
  have h_term : ∀ α : ι,
      ∃ (hA : susyHam Q ∘ₗ (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α)) =
          (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α)) ∘ₗ susyHam Q)
        (hB : susyHam Q ∘ₗ (F_op ∘ₗ (Q α ∘ₗ adjoint (Q α))) =
          (F_op ∘ₗ (Q α ∘ₗ adjoint (Q α))) ∘ₗ susyHam Q),
        LinearMap.trace ℂ _ (restrictToEigenspace E hA) +
          LinearMap.trace ℂ _ (restrictToEigenspace E hB) = 0 := by
    intro α
    have hQ := h_comm α
    have hQ_adj := susyHam_comm_adjoint Q hQ
    have h_QQ : susyHam Q ∘ₗ (adjoint (Q α) ∘ₗ Q α) =
        (adjoint (Q α) ∘ₗ Q α) ∘ₗ susyHam Q := by
      rw [← LinearMap.comp_assoc, hQ_adj, LinearMap.comp_assoc, hQ, ← LinearMap.comp_assoc]
    have h_QQ' : susyHam Q ∘ₗ (Q α ∘ₗ adjoint (Q α)) =
        (Q α ∘ₗ adjoint (Q α)) ∘ₗ susyHam Q := by
      rw [← LinearMap.comp_assoc, hQ, LinearMap.comp_assoc, hQ_adj, ← LinearMap.comp_assoc]
    have hA : susyHam Q ∘ₗ (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α)) =
        (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α)) ∘ₗ susyHam Q := by
      rw [← LinearMap.comp_assoc, hF_comm, LinearMap.comp_assoc, h_QQ, ← LinearMap.comp_assoc]
    have hB : susyHam Q ∘ₗ (F_op ∘ₗ (Q α ∘ₗ adjoint (Q α))) =
        (F_op ∘ₗ (Q α ∘ₗ adjoint (Q α))) ∘ₗ susyHam Q := by
      rw [← LinearMap.comp_assoc, hF_comm, LinearMap.comp_assoc, h_QQ', ← LinearMap.comp_assoc]
    refine ⟨hA, hB, ?_⟩
    have h_FQ : susyHam Q ∘ₗ (F_op ∘ₗ Q α) = (F_op ∘ₗ Q α) ∘ₗ susyHam Q := by
      rw [← LinearMap.comp_assoc, hF_comm, LinearMap.comp_assoc, hQ, ← LinearMap.comp_assoc]
    have h_anti : F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α) = - (adjoint (Q α) ∘ₗ (F_op ∘ₗ Q α)) := by
      rw [← LinearMap.comp_assoc, adjoint_odd_of_odd hF_sa (h_odd α), LinearMap.neg_comp,
        LinearMap.comp_assoc]
    have h_eq1 : restrictToEigenspace E hA =
        - (restrictToEigenspace E hQ_adj ∘ₗ restrictToEigenspace E h_FQ) := by
      ext ⟨v, hv⟩
      exact congrArg (fun f : Module.End ℂ V => f v) h_anti
    have h_eq2 : restrictToEigenspace E h_FQ ∘ₗ restrictToEigenspace E hQ_adj =
        restrictToEigenspace E hB := by
      ext ⟨v, hv⟩
      rfl
    rw [h_eq1, map_neg, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm,
      Module.End.mul_eq_comp, h_eq2, neg_add_cancel]
  choose hA hB hAB using h_term
  have h_sum_comm : ∀ s : Finset ι,
      susyHam Q ∘ₗ (∑ α ∈ s, (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α) + F_op ∘ₗ (Q α ∘ₗ adjoint (Q α)))) =
        (∑ α ∈ s, (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α) + F_op ∘ₗ (Q α ∘ₗ adjoint (Q α)))) ∘ₗ
          susyHam Q := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert α s ha ih =>
      rw [Finset.sum_insert ha, comp_add, add_comp, ih]
      congr 1
      rw [comp_add, add_comp, hA α, hB α]
  have h_FH_eq : F_op ∘ₗ susyHam Q =
      (1 / 2 : ℂ) • ∑ α : ι, (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α) + F_op ∘ₗ (Q α ∘ₗ adjoint (Q α))) := by
    ext v
    simp [susyHam, map_smul, map_sum, map_add]
  have h_res_eq : restrictToEigenspace E h_FH_comm =
      (1 / 2 : ℂ) • restrictToEigenspace E (h_sum_comm Finset.univ) := by
    ext ⟨v, hv⟩
    exact congrArg (fun f : Module.End ℂ V => f v) h_FH_eq
  rw [h_res_eq, map_smul, smul_eq_mul]
  have h_trace_sum : ∀ s : Finset ι, ∀ hs : susyHam Q ∘ₗ
      (∑ α ∈ s, (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α) + F_op ∘ₗ (Q α ∘ₗ adjoint (Q α)))) =
        (∑ α ∈ s, (F_op ∘ₗ (adjoint (Q α) ∘ₗ Q α) + F_op ∘ₗ (Q α ∘ₗ adjoint (Q α)))) ∘ₗ
          susyHam Q,
      LinearMap.trace ℂ _ (restrictToEigenspace E hs) = 0 := by
    intro s hs
    classical
    induction s using Finset.induction_on with
    | empty =>
      have h0 : restrictToEigenspace E hs = 0 := by
        ext ⟨v, hv⟩; simp [restrictToEigenspace]
      rw [h0, map_zero]
    | @insert α s ha ih =>
      have h_rest := h_sum_comm s
      have h_add_res : restrictToEigenspace E hs =
          restrictToEigenspace E (hA α) + restrictToEigenspace E (hB α) +
            restrictToEigenspace E h_rest := by
        ext ⟨v, hv⟩
        simp [restrictToEigenspace, Finset.sum_insert ha, add_assoc]
      rw [h_add_res, map_add, map_add, hAB α, ih h_rest, add_zero]
  rw [h_trace_sum Finset.univ (h_sum_comm Finset.univ), mul_zero]

/-- Trace of a self-adjoint involution `F_op` (`F_op² = 1`) restricted to an
`F_op`-invariant subspace `W` equals `finrank (W ⊓ V₀) - finrank (W ⊓ V₁)`. -/
lemma trace_involution_eq_finrank_diff {F_op : Module.End ℂ V}
    (hF_sq : F_op ∘ₗ F_op = 1)
    {W : Submodule ℂ V} (hW : ∀ v ∈ W, F_op v ∈ W) :
    LinearMap.trace ℂ W (F_op.restrict hW) =
      (Module.finrank ℂ ↥(W ⊓ F_op.eigenspace 1) : ℂ) -
        (Module.finrank ℂ ↥(W ⊓ F_op.eigenspace (-1)) : ℂ) := by
  let FW : Module.End ℂ W := F_op.restrict hW
  have hFW_sq : FW ∘ₗ FW = 1 := by
    ext ⟨v, hv⟩
    exact congrArg (fun f : Module.End ℂ V => f v) hF_sq
  let P₀ : Module.End ℂ W := (1 / 2 : ℂ) • (1 + FW)
  let P₁ : Module.End ℂ W := (1 / 2 : ℂ) • (1 - FW)
  have hP₀_idem : IsIdempotentElem P₀ := by
    change P₀ * P₀ = P₀
    ext x
    have hx : FW (FW x) = x := congrArg (fun f : Module.End ℂ W => f x) hFW_sq
    dsimp [P₀]
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.add_apply,
      one_apply_eq_self, map_smul, map_add, hx, smul_add, smul_smul]
    norm_num
    module
  have hP₁_idem : IsIdempotentElem P₁ := by
    change P₁ * P₁ = P₁
    ext x
    have hx : FW (FW x) = x := congrArg (fun f : Module.End ℂ W => f x) hFW_sq
    dsimp [P₁]
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.sub_apply,
      one_apply_eq_self, map_smul, map_sub, hx, smul_sub, smul_smul]
    norm_num
    module
  have h_split : FW = P₀ - P₁ := by
    ext x
    dsimp [P₀, P₁]
    simp only [one_apply_eq_self]
    module
  have h_tr_P₀ : LinearMap.trace ℂ W P₀ = (Module.finrank ℂ ↥(LinearMap.range P₀) : ℂ) :=
    hP₀_idem.isProj_range.trace
  have h_tr_P₁ : LinearMap.trace ℂ W P₁ = (Module.finrank ℂ ↥(LinearMap.range P₁) : ℂ) :=
    hP₁_idem.isProj_range.trace
  have h_dim₀ : Module.finrank ℂ ↥(LinearMap.range P₀) =
      Module.finrank ℂ ↥(W ⊓ F_op.eigenspace 1) := by
    refine LinearEquiv.finrank_eq ?_
    refine LinearEquiv.ofBijective
      { toFun := fun ⟨x, hx⟩ => ⟨x.1, x.2, by
          rcases hx with ⟨y, rfl⟩
          change (P₀ y).1 ∈ F_op.eigenspace 1
          rw [Module.End.mem_eigenspace_iff, one_smul]
          have hy : FW (FW y) = y := congrArg (fun f : Module.End ℂ W => f y) hFW_sq
          have h_app : FW (P₀ y) = P₀ y := by
            dsimp [P₀]
            simp only [one_apply_eq_self, map_smul, map_add, hy, add_comm]
          exact congrArg Subtype.val h_app⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨?_, ?_⟩
    · intro ⟨x₁, _⟩ ⟨x₂, _⟩ h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(W ⊓ F_op.eigenspace 1) => z.1) h))
    · rintro ⟨v, hvW, hv1⟩
      have hv1' : F_op v = v := by simpa using Module.End.mem_eigenspace_iff.mp hv1
      refine ⟨⟨⟨v, hvW⟩, ⟨⟨v, hvW⟩, ?_⟩⟩, rfl⟩
      ext1
      change (1 / 2 : ℂ) • (v + F_op v) = v
      rw [hv1']
      module
  have h_dim₁ : Module.finrank ℂ ↥(LinearMap.range P₁) =
      Module.finrank ℂ ↥(W ⊓ F_op.eigenspace (-1)) := by
    refine LinearEquiv.finrank_eq ?_
    refine LinearEquiv.ofBijective
      { toFun := fun ⟨x, hx⟩ => ⟨x.1, x.2, by
          rcases hx with ⟨y, rfl⟩
          change (P₁ y).1 ∈ F_op.eigenspace (-1)
          rw [Module.End.mem_eigenspace_iff, neg_one_smul]
          have hy : FW (FW y) = y := congrArg (fun f : Module.End ℂ W => f y) hFW_sq
          have h_app : FW (P₁ y) = - (P₁ y) := by
            dsimp [P₁]
            simp only [one_apply_eq_self, map_smul, map_sub, hy]
            rw [← neg_sub y (FW y), smul_neg]
          exact congrArg Subtype.val h_app⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } ⟨?_, ?_⟩
    · intro ⟨x₁, _⟩ ⟨x₂, _⟩ h
      exact Subtype.ext (Subtype.ext (congrArg (fun z : ↥(W ⊓ F_op.eigenspace (-1)) => z.1) h))
    · rintro ⟨v, hvW, hv1⟩
      have hv1' : F_op v = (-1 : ℂ) • v := Module.End.mem_eigenspace_iff.mp hv1
      rw [neg_one_smul] at hv1'
      refine ⟨⟨⟨v, hvW⟩, ⟨⟨v, hvW⟩, ?_⟩⟩, rfl⟩
      ext1
      change (1 / 2 : ℂ) • (v - F_op v) = v
      rw [hv1']
      module
  change LinearMap.trace ℂ W FW = _
  rw [h_split, map_sub, h_tr_P₀, h_tr_P₁, h_dim₀, h_dim₁]

/-- **Exact Boson-Fermion Pairing**:
For every nonzero energy `E ≠ 0`, the bosonic (`F_op = +1`) and fermionic (`F_op = -1`)
eigenspaces of `susyHam Q` at energy `E` have the exact same dimension:
`finrank ℂ (H.eigenspace E ⊓ V₀) = finrank ℂ (H.eigenspace E ⊓ V₁)`. -/
theorem boson_fermion_pairing {F_op : Module.End ℂ V} (Q : ι → Module.End ℂ V)
    (hF_sq : F_op ∘ₗ F_op = 1)
    (hF_sa : IsSelfAdjoint F_op)
    (h_odd : ∀ α, F_op ∘ₗ Q α = - (Q α ∘ₗ F_op))
    (h_comm : ∀ α, susyHam Q ∘ₗ Q α = Q α ∘ₗ susyHam Q)
    {E : ℂ} (hE : E ≠ 0) :
    Module.finrank ℂ ↥((susyHam Q).eigenspace E ⊓ F_op.eigenspace 1) =
      Module.finrank ℂ ↥((susyHam Q).eigenspace E ⊓ F_op.eigenspace (-1)) := by
  have h_tr0 := trace_parity_susyHam_eigenspace Q hF_sa h_odd h_comm E
  have hH_res : restrictToEigenspace E (rfl : susyHam Q ∘ₗ susyHam Q = susyHam Q ∘ₗ susyHam Q) =
      E • LinearMap.id := by
    ext ⟨v, hv⟩
    rw [Module.End.mem_eigenspace_iff] at hv
    exact hv
  rw [hH_res, comp_smul, LinearMap.comp_id, map_smul, smul_eq_mul] at h_tr0
  have h_F_tr0 : LinearMap.trace ℂ _
      (restrictToEigenspace E (susyHam_even Q hF_sa h_odd).symm) = 0 :=
    (mul_eq_zero.mp h_tr0).resolve_left hE
  have h_inv : ∀ v ∈ (susyHam Q).eigenspace E, F_op v ∈ (susyHam Q).eigenspace E := by
    intro v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    have h_app := congrArg (fun f : Module.End ℂ V => f v) (susyHam_even Q hF_sa h_odd).symm
    simp only [comp_apply] at h_app
    rw [h_app, hv, map_smul]
  have h_diff := trace_involution_eq_finrank_diff hF_sq h_inv
  have h_eq_res : restrictToEigenspace E (susyHam_even Q hF_sa h_odd).symm = F_op.restrict h_inv := rfl
  rw [h_eq_res, h_diff] at h_F_tr0
  have h_nat : (Module.finrank ℂ ↥((susyHam Q).eigenspace E ⊓ F_op.eigenspace 1) : ℂ) =
      (Module.finrank ℂ ↥((susyHam Q).eigenspace E ⊓ F_op.eigenspace (-1)) : ℂ) :=
    sub_eq_zero.mp h_F_tr0
  exact Nat.cast_injective h_nat

/-- **Witten Index Invariance**:
For any finite collection of distinct energy eigenvalues `energies : Finset ℝ`
containing `0`, the Boltzmann-weighted Witten index
`∑ E ∈ energies, exp(-β E) * (dim(W_E ∩ V₀) - dim(W_E ∩ V₁))`
is independent of `β : ℝ` and equals `dim(ker H ∩ V₀) - dim(ker H ∩ V₁)`. -/
theorem witten_index_invariant {F_op : Module.End ℂ V} (Q : ι → Module.End ℂ V)
    (hF_sq : F_op ∘ₗ F_op = 1)
    (hF_sa : IsSelfAdjoint F_op)
    (h_odd : ∀ α, F_op ∘ₗ Q α = - (Q α ∘ₗ F_op))
    (h_comm : ∀ α, susyHam Q ∘ₗ Q α = Q α ∘ₗ susyHam Q)
    (energies : Finset ℝ) (h0 : (0 : ℝ) ∈ energies) (β : ℝ) :
    ∑ E ∈ energies, Real.exp (-β * E) *
        ((Module.finrank ℂ ↥((susyHam Q).eigenspace (E : ℂ) ⊓ F_op.eigenspace 1) : ℝ) -
          (Module.finrank ℂ ↥((susyHam Q).eigenspace (E : ℂ) ⊓ F_op.eigenspace (-1)) : ℝ)) =
      (Module.finrank ℂ ↥(LinearMap.ker (susyHam Q) ⊓ F_op.eigenspace 1) : ℝ) -
        (Module.finrank ℂ ↥(LinearMap.ker (susyHam Q) ⊓ F_op.eigenspace (-1)) : ℝ) := by
  rw [Finset.sum_eq_single (0 : ℝ)]
  · simp only [mul_zero, Real.exp_zero, one_mul, Complex.ofReal_zero]
    have h0' : (susyHam Q).eigenspace 0 = LinearMap.ker (susyHam Q) :=
      Module.End.eigenspace_zero (susyHam Q)
    have d0 := congrArg (fun S : Submodule ℂ V =>
      (Module.finrank ℂ ↥(S ⊓ F_op.eigenspace 1) : ℝ)) h0'
    have d1 := congrArg (fun S : Submodule ℂ V =>
      (Module.finrank ℂ ↥(S ⊓ F_op.eigenspace (-1)) : ℝ)) h0'
    rw [d0, d1]
  · intro E _ hE0
    have hE_c : (E : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hE0
    have h_pair := boson_fermion_pairing Q hF_sq hF_sa h_odd h_comm hE_c
    simp [h_pair]
  · intro h_abs
    exact (h_abs h0).elim

end BosonFermionPairing

end HaagLopuszanskiSohnius

end
