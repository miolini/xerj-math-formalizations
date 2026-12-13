module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.RCLike.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Wold's Decomposition Theorem

This file formalizes **Wold's decomposition theorem** (`Q2588432`) for an isometry
`V : H →ₗᵢ[𝕜] H` on a Hilbert space `H` over `𝕜` (`[RCLike 𝕜]`, covering both `ℝ` and `ℂ`).

## Main Definitions and Results

* `WoldDecomposition.Vpow V n`: the `n`-th iterate `V^n : H →ₗᵢ[𝕜] H`.
* `WoldDecomposition.wandering V`: the wandering subspace `W = (range V)ᗮ`.
* `WoldDecomposition.shiftedWandering V n`: the `n`-th shifted wandering subspace `V^n(W)`.
* `WoldDecomposition.deterministic V`: the deterministic/unitary subspace
  `H_∞ = ⨅ n, range (V^n)`.
* `WoldDecomposition.innovation V`: the unilateral-shift/innovation subspace
  `H_s = closure (⨆ n, V^n(W))`.
* `WoldDecomposition.shiftedWandering_orthogonal`: `V^m(W) ⟂ V^n(W)` for `m ≠ n`.
* `WoldDecomposition.deterministic_orthogonal_innovation`: `H_∞ ⟂ H_s`.
* `WoldDecomposition.deterministic_sup_innovation_eq_top`: `H_∞ ⊔ H_s = ⊤`.
* `WoldDecomposition.deterministicUnitary`: `V` restricts to a unitary operator
  `H_∞ ≃ₗᵢ[𝕜] H_∞`.
* `WoldDecomposition.wold_decomposition`: every `x : H` decomposes uniquely as
  `x = x_det + x_shift` with `x_det ∈ H_∞` and `x_shift ∈ H_s`.
* `WoldDecomposition.innovation_hasSum`: every `y ∈ H_s` is the unconditional orthogonal
  sum `∑' n, V^n (w n)` for a unique sequence `w : ℕ → W`.
-/

public section

namespace WoldDecomposition

open scoped InnerProductSpace

section

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The `n`-th iterate `V^n` of a linear isometry `V : H →ₗᵢ[𝕜] H`. -/
def Vpow (V : H →ₗᵢ[𝕜] H) : ℕ → (H →ₗᵢ[𝕜] H)
  | 0 => LinearIsometry.id
  | n + 1 => V.comp (Vpow V n)

@[simp]
lemma Vpow_zero (V : H →ₗᵢ[𝕜] H) (x : H) : Vpow V 0 x = x := by
  simp [Vpow]

@[simp]
lemma Vpow_succ (V : H →ₗᵢ[𝕜] H) (n : ℕ) (x : H) : Vpow V (n + 1) x = V (Vpow V n x) := by
  simp [Vpow]

lemma Vpow_add (V : H →ₗᵢ[𝕜] H) (m n : ℕ) (x : H) :
    Vpow V (m + n) x = Vpow V m (Vpow V n x) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_add, ih]

/-- The wandering subspace `W = (range V)ᗮ`. -/
def wandering (V : H →ₗᵢ[𝕜] H) : Submodule 𝕜 H :=
  V.toLinearMap.rangeᗮ

lemma isClosed_wandering (V : H →ₗᵢ[𝕜] H) : IsClosed (wandering V : Set H) :=
  Submodule.isClosed_orthogonal _

/-- The `n`-th shifted wandering subspace `V^n(W)`. -/
def shiftedWandering (V : H →ₗᵢ[𝕜] H) (n : ℕ) : Submodule 𝕜 H :=
  (wandering V).map (Vpow V n).toLinearMap

/-- **Pairwise orthogonality of wandering subspaces**: `V^m(W) ⟂ V^n(W)` for `m ≠ n`. -/
theorem shiftedWandering_orthogonal (V : H →ₗᵢ[𝕜] H) {m n : ℕ} (hmn : m ≠ n) :
    shiftedWandering V m ⟂ shiftedWandering V n := by
  have hlt : ∀ {a b : ℕ}, a < b → shiftedWandering V a ⟂ shiftedWandering V b := by
    intro a b hab
    rw [Submodule.isOrtho_iff_le]
    rintro x hx
    rw [Submodule.mem_orthogonal]
    intro y hy
    simp only [shiftedWandering, Submodule.mem_map] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, _, rfl⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hab
    rw [LinearIsometry.coe_toLinearMap, LinearIsometry.coe_toLinearMap,
      show a + k + 1 = a + (k + 1) by omega, Vpow_add, Vpow_succ, (Vpow V a).inner_map_map]
    rw [wandering, Submodule.mem_orthogonal] at hu
    exact hu (V (Vpow V k v)) ⟨Vpow V k v, rfl⟩
  rcases lt_trichotomy m n with h | rfl | h
  · exact hlt h
  · exact False.elim (hmn rfl)
  · exact (hlt h).symm

/-- The deterministic (unitary) subspace `H_∞ = ⨅ n, range (V^n)`. -/
def deterministic (V : H →ₗᵢ[𝕜] H) : Submodule 𝕜 H :=
  ⨅ n : ℕ, (Vpow V n).toLinearMap.range

/-- The unilateral-shift (innovation) subspace `H_s = closure (⨆ n, V^n(W))`. -/
def innovation (V : H →ₗᵢ[𝕜] H) : Submodule 𝕜 H :=
  (⨆ n : ℕ, shiftedWandering V n).topologicalClosure

lemma isClosed_innovation (V : H →ₗᵢ[𝕜] H) : IsClosed (innovation V : Set H) :=
  Submodule.isClosed_topologicalClosure _

lemma deterministic_orthogonal_shiftedWandering (V : H →ₗᵢ[𝕜] H) (n : ℕ) :
    deterministic V ⟂ shiftedWandering V n := by
  rw [Submodule.isOrtho_iff_le]
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  unfold deterministic at hx
  rw [Submodule.mem_iInf] at hx
  rcases hx (n + 1) with ⟨z, rfl⟩
  simp only [shiftedWandering, Submodule.mem_map] at hy
  rcases hy with ⟨w, hw, rfl⟩
  have h1 : (Vpow V (n + 1)).toLinearMap z = Vpow V n (V z) := by
    rw [LinearIsometry.coe_toLinearMap]
    simpa [Nat.add_comm] using (Vpow_add V n 1 z)
  rw [h1, LinearIsometry.coe_toLinearMap, (Vpow V n).inner_map_map]
  rw [wandering, Submodule.mem_orthogonal] at hw
  exact inner_eq_zero_symm.mp (hw (V z) ⟨z, rfl⟩)

/-- **Orthogonality of Wold subspaces**: `H_∞ ⟂ H_s`. -/
theorem deterministic_orthogonal_innovation (V : H →ₗᵢ[𝕜] H) :
    deterministic V ⟂ innovation V := by
  have hsup : ⨆ n : ℕ, shiftedWandering V n ≤ (deterministic V)ᗮ :=
    iSup_le fun n => (deterministic_orthogonal_shiftedWandering V n).symm
  have hcl : innovation V ≤ (deterministic V)ᗮ := by
    unfold innovation
    exact (Submodule.isClosed_orthogonal (deterministic V)).closure_subset_iff.mpr hsup
  exact (Submodule.isOrtho_iff_le.mpr hcl).symm

lemma deterministic_map_mem (V : H →ₗᵢ[𝕜] H) {x : H} (hx : x ∈ deterministic V) :
    V x ∈ deterministic V := by
  unfold deterministic at hx ⊢
  rw [Submodule.mem_iInf] at hx ⊢
  intro n
  rcases hx n with ⟨y, hy⟩
  refine ⟨V y, ?_⟩
  rw [LinearIsometry.coe_toLinearMap] at hy ⊢
  rw [← hy]
  simpa [Nat.add_comm] using (Vpow_add V n 1 y).symm

lemma deterministic_surj (V : H →ₗᵢ[𝕜] H) {y : H} (hy : y ∈ deterministic V) :
    ∃ x ∈ deterministic V, V x = y := by
  rw [deterministic, Submodule.mem_iInf] at hy
  rcases hy 1 with ⟨x, hx⟩
  simp only [Vpow_succ, Vpow_zero, LinearIsometry.coe_toLinearMap] at hx
  refine ⟨x, ?_, hx⟩
  rw [deterministic, Submodule.mem_iInf]
  intro n
  rcases hy (n + 1) with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  apply V.injective
  rw [LinearIsometry.coe_toLinearMap] at hz ⊢
  rw [hx, ← hz, Vpow_succ]

/-- The restriction of `V` to `H_∞` is a **unitary operator** (`deterministic V ≃ₗᵢ[𝕜] deterministic V`). -/
noncomputable def deterministicUnitary (V : H →ₗᵢ[𝕜] H) :
    deterministic V ≃ₗᵢ[𝕜] deterministic V :=
  LinearIsometryEquiv.ofSurjective
    { toFun := fun x => ⟨V x.1, deterministic_map_mem V x.2⟩
      map_add' := fun x y => Subtype.ext (V.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (V.map_smul c x.1)
      norm_map' := fun x => V.norm_map x.1 }
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := deterministic_surj V y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

end

section Complete

variable {𝕜 : Type*} {H : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

lemma isClosed_range_Vpow (V : H →ₗᵢ[𝕜] H) (n : ℕ) :
    IsClosed ((Vpow V n).toLinearMap.range : Set H) :=
  (Vpow V n).isometry.antilipschitzWith.isClosed_range (Vpow V n).isometry.uniformContinuous

lemma isClosed_shiftedWandering (V : H →ₗᵢ[𝕜] H) (n : ℕ) :
    IsClosed (shiftedWandering V n : Set H) := by
  have hisom : Isometry (fun x : wandering V => (Vpow V n x.1 : H)) := by
    intro x y
    exact (Vpow V n).isometry.edist_eq x.1 y.1
  have : CompleteSpace (wandering V) := (isClosed_wandering V).completeSpace_coe
  have hclosed := hisom.antilipschitzWith.isClosed_range hisom.uniformContinuous
  have hrange : Set.range (fun x : wandering V => (Vpow V n x.1 : H)) =
      (shiftedWandering V n : Set H) := by
    ext z
    simp [shiftedWandering]
  rwa [hrange] at hclosed

lemma completeSpace_shiftedWandering (V : H →ₗᵢ[𝕜] H) (n : ℕ) :
    CompleteSpace (shiftedWandering V n) :=
  (isClosed_shiftedWandering V n).completeSpace_coe

lemma isClosed_deterministic (V : H →ₗᵢ[𝕜] H) : IsClosed (deterministic V : Set H) := by
  have hset : (deterministic V : Set H) = ⋂ n : ℕ, ((Vpow V n).toLinearMap.range : Set H) := by
    ext x
    simp [deterministic]
  rw [hset]
  exact isClosed_iInter fun n => isClosed_range_Vpow V n

lemma completeSpace_deterministic (V : H →ₗᵢ[𝕜] H) : CompleteSpace (deterministic V) :=
  (isClosed_deterministic V).completeSpace_coe

lemma completeSpace_innovation (V : H →ₗᵢ[𝕜] H) : CompleteSpace (innovation V) :=
  (isClosed_innovation V).completeSpace_coe

/-- Any vector orthogonal to `H_s` lies in `H_∞`. -/
lemma mem_deterministic_of_orthogonal_innovation (V : H →ₗᵢ[𝕜] H) {x : H}
    (hx : x ∈ (innovation V)ᗮ) : x ∈ deterministic V := by
  simp only [deterministic, Submodule.mem_iInf]
  intro n
  induction n with
  | zero =>
    exact ⟨x, Vpow_zero V x⟩
  | succ n ih =>
    rcases ih with ⟨y, hy⟩
    have hVclosed : IsClosed (V.toLinearMap.range : Set H) :=
      V.isometry.antilipschitzWith.isClosed_range V.isometry.uniformContinuous
    have : CompleteSpace V.toLinearMap.range := hVclosed.completeSpace_coe
    let y₁ := V.toLinearMap.range.starProjection y
    have hy₁_mem : y₁ ∈ V.toLinearMap.range := V.toLinearMap.range.starProjection_apply_mem y
    have hy₂ : y - y₁ ∈ wandering V := by
      rw [wandering, Submodule.mem_orthogonal]
      intro w hw
      exact inner_eq_zero_symm.mp (V.toLinearMap.range.starProjection_inner_eq_zero y w hw)
    have hy_split : y = y₁ + (y - y₁) := by abel
    have hx_split : x = Vpow V n y₁ + Vpow V n (y - y₁) := by
      rw [← hy, LinearIsometry.coe_toLinearMap]
      conv_lhs => rw [hy_split]
      exact (Vpow V n).map_add _ _
    have hmem_sw : Vpow V n (y - y₁) ∈ shiftedWandering V n :=
      ⟨y - y₁, hy₂, rfl⟩
    have hmem_in : Vpow V n (y - y₁) ∈ innovation V :=
      Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem n hmem_sw)
    have hinner_x : ⟪x, Vpow V n (y - y₁)⟫_𝕜 = 0 :=
      inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hx _ hmem_in)
    have hinner_y₁ : ⟪y₁, y - y₁⟫_𝕜 = 0 :=
      (Submodule.mem_orthogonal _ _).mp hy₂ y₁ hy₁_mem
    have hnorm : ⟪Vpow V n (y - y₁), Vpow V n (y - y₁)⟫_𝕜 = 0 := by
      have hcalc : ⟪x, Vpow V n (y - y₁)⟫_𝕜 =
          ⟪Vpow V n y₁, Vpow V n (y - y₁)⟫_𝕜 +
            ⟪Vpow V n (y - y₁), Vpow V n (y - y₁)⟫_𝕜 := by
        conv_lhs => rw [hx_split]
        exact inner_add_left _ _ _
      rw [hinner_x, (Vpow V n).inner_map_map, hinner_y₁, zero_add] at hcalc
      exact hcalc.symm
    have hw_zero : Vpow V n (y - y₁) = 0 := inner_self_eq_zero.mp hnorm
    rcases hy₁_mem with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    rw [hx_split, hw_zero, add_zero, LinearIsometry.coe_toLinearMap, ← hz,
      LinearIsometry.coe_toLinearMap]
    simpa [Nat.add_comm] using (Vpow_add V n 1 z)

private lemma wold_proj_add (V : H →ₗᵢ[𝕜] H) (x : H) :
    letI := completeSpace_deterministic V
    letI := completeSpace_innovation V
    x = (deterministic V).starProjection x + (innovation V).starProjection x := by
  have : CompleteSpace (deterministic V) := completeSpace_deterministic V
  have : CompleteSpace (innovation V) := completeSpace_innovation V
  let x_det : H := (deterministic V).starProjection x
  let x_s : H := (innovation V).starProjection x
  let r : H := x - x_det - x_s
  have hr_det : r ∈ (deterministic V)ᗮ := by
    have h1 : x - x_det ∈ (deterministic V)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      exact inner_eq_zero_symm.mp ((deterministic V).starProjection_inner_eq_zero x w hw)
    have h2 : x_s ∈ (deterministic V)ᗮ :=
      (deterministic_orthogonal_innovation V).symm ((innovation V).starProjection_apply_mem x)
    simpa [r] using (deterministic V)ᗮ.sub_mem h1 h2
  have hr_s : r ∈ (innovation V)ᗮ := by
    have h1 : x - x_s ∈ (innovation V)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      exact inner_eq_zero_symm.mp ((innovation V).starProjection_inner_eq_zero x w hw)
    have h2 : x_det ∈ (innovation V)ᗮ :=
      (deterministic_orthogonal_innovation V) ((deterministic V).starProjection_apply_mem x)
    have hreq : r = (x - x_s) - x_det := sub_right_comm x x_det x_s
    rw [hreq]
    exact (innovation V)ᗮ.sub_mem h1 h2
  have hr_mem : r ∈ deterministic V := mem_deterministic_of_orthogonal_innovation V hr_s
  have hr_zero : r = 0 := inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hr_det r hr_mem)
  have hsub : x - x_det - x_s = 0 := hr_zero
  rw [sub_eq_zero, sub_eq_iff_eq_add] at hsub
  exact hsub.trans (add_comm _ _)

/-- **Orthogonal Completeness**: `H_∞ ⊔ H_s = ⊤`. -/
theorem deterministic_sup_innovation_eq_top (V : H →ₗᵢ[𝕜] H) :
    deterministic V ⊔ innovation V = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have : CompleteSpace (deterministic V) := completeSpace_deterministic V
  have : CompleteSpace (innovation V) := completeSpace_innovation V
  rw [wold_proj_add V x]
  exact Submodule.add_mem_sup
    ((deterministic V).starProjection_apply_mem x)
    ((innovation V).starProjection_apply_mem x)



/-- **Wold's Decomposition Theorem (Orthogonal Splitting)**:
Every `x : H` decomposes uniquely as `x = x_det + x_shift` with `x_det ∈ deterministic V` and
`x_shift ∈ innovation V`. -/
theorem wold_decomposition (V : H →ₗᵢ[𝕜] H) (x : H) :
    ∃! p : deterministic V × innovation V, x = (p.1 : H) + (p.2 : H) := by
  have : CompleteSpace (deterministic V) := completeSpace_deterministic V
  have : CompleteSpace (innovation V) := completeSpace_innovation V
  let x_det : deterministic V := ⟨(deterministic V).starProjection x,
    (deterministic V).starProjection_apply_mem x⟩
  let x_s : innovation V := ⟨(innovation V).starProjection x,
    (innovation V).starProjection_apply_mem x⟩
  refine ⟨(x_det, x_s), wold_proj_add V x, ?_⟩
  rintro ⟨a, b⟩ hab
  have h1 : x = (x_det : H) + (x_s : H) := wold_proj_add V x
  have hdiff : ((a : H) - (x_det : H)) + ((b : H) - (x_s : H)) = 0 := by
    rw [hab] at h1
    calc
      ((a : H) - (x_det : H)) + ((b : H) - (x_s : H))
          = ((a : H) + (b : H)) - ((x_det : H) + (x_s : H)) := by abel
      _ = 0 := sub_eq_zero.mpr h1
  have horth : ⟪(a : H) - (x_det : H), (b : H) - (x_s : H)⟫_𝕜 = 0 :=
    inner_eq_zero_symm.mp
      ((Submodule.mem_orthogonal _ _).mp
        ((deterministic_orthogonal_innovation V) ((deterministic V).sub_mem a.2 x_det.2))
        _ ((innovation V).sub_mem b.2 x_s.2))
  have hnorm : ‖(a : H) - (x_det : H)‖ ^ 2 + ‖(b : H) - (x_s : H)‖ ^ 2 = 0 := by
    have hsq : ‖((a : H) - (x_det : H)) + ((b : H) - (x_s : H))‖ ^ 2 =
        ‖(a : H) - (x_det : H)‖ ^ 2 + ‖(b : H) - (x_s : H)‖ ^ 2 := by
      simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hdiff, norm_zero, sq, mul_zero] at hsq
    exact hsq.symm
  have ha : (a : H) - (x_det : H) = 0 := by
    have : ‖(a : H) - (x_det : H)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(a : H) - (x_det : H)‖, sq_nonneg ‖(b : H) - (x_s : H)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hb : (b : H) - (x_s : H) = 0 := by
    have : ‖(b : H) - (x_s : H)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖(a : H) - (x_det : H)‖, sq_nonneg ‖(b : H) - (x_s : H)‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  ext <;> [exact sub_eq_zero.mp ha; exact sub_eq_zero.mp hb]

/-- **Wold's Innovation Series Expansion**:
Every `y ∈ innovation V` is the unconditional orthogonal sum `∑' n, V^n (w n)` for a
unique sequence `w : ℕ → wandering V`. -/
theorem innovation_hasSum (V : H →ₗᵢ[𝕜] H) (y : innovation V) :
    ∃! w : ℕ → wandering V, HasSum (fun n => Vpow V n (w n).1) (y : H) := by
  have : ∀ n : ℕ, CompleteSpace (shiftedWandering V n) :=
    fun n => completeSpace_shiftedWandering V n
  let p : ℕ → H := fun n => (shiftedWandering V n).starProjection (y : H)
  have hp_mem : ∀ n, p n ∈ shiftedWandering V n := fun n =>
    (shiftedWandering V n).starProjection_apply_mem (y : H)
  have hp_proj : ∀ (s : Finset ℕ) {m : ℕ} (hm : m ∈ s) {z : H}
      (hz : z ∈ shiftedWandering V m), ⟪(y : H) - ∑ n ∈ s, p n, z⟫_𝕜 = 0 := by
    intro s m hm z hz
    have hsum : ∑ n ∈ s, p n = p m + ∑ n ∈ s.erase m, p n :=
      (Finset.add_sum_erase s p hm).symm
    have h1 : ⟪(y : H) - p m, z⟫_𝕜 = 0 :=
      (shiftedWandering V m).starProjection_inner_eq_zero (y : H) z hz
    have h2 : ⟪∑ n ∈ s.erase m, p n, z⟫_𝕜 = 0 := by
      rw [sum_inner]
      refine Finset.sum_eq_zero fun n hn => ?_
      have hne : n ≠ m := (Finset.mem_erase.mp hn).1
      exact (Submodule.mem_orthogonal _ _).mp
        ((shiftedWandering_orthogonal V hne).symm hz) _ (hp_mem n)
    calc
      ⟪(y : H) - ∑ n ∈ s, p n, z⟫_𝕜
          = ⟪((y : H) - p m) - ∑ n ∈ s.erase m, p n, z⟫_𝕜 := by rw [hsum]; abel_nf
      _ = ⟪(y : H) - p m, z⟫_𝕜 - ⟪∑ n ∈ s.erase m, p n, z⟫_𝕜 := inner_sub_left _ _ _
      _ = 0 := by rw [h1, h2, sub_zero]
  have hw_ex : ∀ n, ∃ w : wandering V, Vpow V n w.1 = p n := by
    intro n
    rcases hp_mem n with ⟨w, hw, hwp⟩
    exact ⟨⟨w, hw⟩, hwp⟩
  choose w hw using hw_ex
  have hhasSum : HasSum (fun n => Vpow V n (w n).1) (y : H) := by
    simp_rw [hw]
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
    intro ε hε
    have hy_cl : (y : H) ∈ (⨆ n : ℕ, shiftedWandering V n : Submodule 𝕜 H).topologicalClosure :=
      y.2
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy_cl
    obtain ⟨z, hz_mem, hz_dist⟩ := hy_cl ε hε
    have hz_fin : ∃ s₀ : Finset ℕ, z ∈ ⨆ n ∈ s₀, shiftedWandering V n := by
      rw [SetLike.mem_coe, Submodule.mem_iSup_iff_exists_finset] at hz_mem
      exact hz_mem
    obtain ⟨s₀, hz_s₀⟩ := hz_fin
    refine ⟨s₀, fun s hs => ?_⟩
    have hz_s : z ∈ ⨆ n ∈ s, shiftedWandering V n :=
      (iSup_le fun n => iSup_le fun hn =>
        le_iSup₂ (f := fun n _ => shiftedWandering V n) n (hs hn)) hz_s₀
    have hsum_s : ∑ n ∈ s, p n ∈ ⨆ n ∈ s, shiftedWandering V n :=
      Submodule.sum_mem _ fun n hn =>
        Submodule.mem_iSup_of_mem n (Submodule.mem_iSup_of_mem hn (hp_mem n))
    have horth_sub : ∀ u ∈ ⨆ n ∈ s, shiftedWandering V n,
        ⟪(y : H) - ∑ n ∈ s, p n, u⟫_𝕜 = 0 := by
      intro u hu
      have hle : (⨆ n ∈ s, shiftedWandering V n) ≤
          (Submodule.span 𝕜 {(y : H) - ∑ n ∈ s, p n})ᗮ := by
        refine iSup₂_le fun m hm a ha => ?_
        rw [Submodule.mem_orthogonal]
        intro b hb
        rw [Submodule.mem_span_singleton] at hb
        rcases hb with ⟨c, rfl⟩
        rw [inner_smul_left, hp_proj s hm ha, mul_zero]
      have hu' := hle hu
      have hmem1 : (y : H) - ∑ n ∈ s, p n ∈ Submodule.span 𝕜 {(y : H) - ∑ n ∈ s, p n} :=
        Submodule.subset_span (Set.mem_singleton _)
      exact (Submodule.mem_orthogonal _ _).mp hu' _ hmem1
    have horth_diff : ⟪(y : H) - ∑ n ∈ s, p n, ∑ n ∈ s, p n - z⟫_𝕜 = 0 :=
      horth_sub _ (Submodule.sub_mem _ hsum_s hz_s)
    have hpyth : ‖(y : H) - ∑ n ∈ s, p n‖ ^ 2 + ‖∑ n ∈ s, p n - z‖ ^ 2 = ‖(y : H) - z‖ ^ 2 := by
      have heq : ((y : H) - ∑ n ∈ s, p n) + (∑ n ∈ s, p n - z) = (y : H) - z := by abel
      rw [← heq]
      simpa only [sq] using
        (norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_diff).symm
    have hle_norm : ‖(y : H) - ∑ n ∈ s, p n‖ ≤ ‖(y : H) - z‖ := by
      have hsq : ‖(y : H) - ∑ n ∈ s, p n‖ ^ 2 ≤ ‖(y : H) - z‖ ^ 2 := by
        nlinarith [sq_nonneg ‖∑ n ∈ s, p n - z‖]
      nlinarith [norm_nonneg ((y : H) - ∑ n ∈ s, p n), norm_nonneg ((y : H) - z)]
    rw [dist_eq_norm, norm_sub_rev]
    rw [dist_eq_norm] at hz_dist
    exact lt_of_le_of_lt hle_norm hz_dist
  refine ⟨w, hhasSum, ?_⟩
  intro w' hw'
  ext m
  have hinner_eq : ∀ u : wandering V,
      ⟪Vpow V m (w' m).1, Vpow V m u.1⟫_𝕜 = ⟪p m, Vpow V m u.1⟫_𝕜 := by
    intro u
    have hu_sw : Vpow V m u.1 ∈ shiftedWandering V m := ⟨u.1, u.2, rfl⟩
    have htend : Filter.Tendsto
        (fun s : Finset ℕ => ⟪∑ n ∈ s, Vpow V n (w' n).1, Vpow V m u.1⟫_𝕜)
        Filter.atTop (nhds ⟪(y : H), Vpow V m u.1⟫_𝕜) :=
      (Continuous.inner continuous_id continuous_const).continuousAt.tendsto.comp hw'
    have hevent : ∀ᶠ s : Finset ℕ in Filter.atTop,
        ⟪∑ n ∈ s, Vpow V n (w' n).1, Vpow V m u.1⟫_𝕜 =
          ⟪Vpow V m (w' m).1, Vpow V m u.1⟫_𝕜 := by
      refine Filter.eventually_atTop.mpr ⟨{m}, fun s hs => ?_⟩
      have hm : m ∈ s := hs (Finset.mem_singleton_self m)
      rw [sum_inner, Finset.sum_eq_single m]
      · intro n _ hnm
        exact (Submodule.mem_orthogonal _ _).mp
          ((shiftedWandering_orthogonal V hnm).symm hu_sw) _ ⟨(w' n).1, (w' n).2, rfl⟩
      · intro hnot
        exact False.elim (hnot hm)
    have hlim1 : ⟪(y : H), Vpow V m u.1⟫_𝕜 = ⟪Vpow V m (w' m).1, Vpow V m u.1⟫_𝕜 :=
      tendsto_nhds_unique htend
        (Filter.Tendsto.congr' (Filter.EventuallyEq.symm hevent) tendsto_const_nhds)
    have hlim2 : ⟪(y : H) - p m, Vpow V m u.1⟫_𝕜 = 0 :=
      (shiftedWandering V m).starProjection_inner_eq_zero (y : H) _ hu_sw
    rw [inner_sub_left, sub_eq_zero] at hlim2
    rw [← hlim1, hlim2]
  have hdiff_zero : ⟪Vpow V m ((w' m).1 - (w m).1), Vpow V m ((w' m).1 - (w m).1)⟫_𝕜 = 0 := by
    let u : wandering V := w' m - w m
    have h1 := hinner_eq u
    rw [← hw m] at h1
    have h2 := sub_eq_zero.mpr h1
    rw [← inner_sub_left, ← (Vpow V m).map_sub] at h2
    exact h2
  have hv_zero : Vpow V m ((w' m).1 - (w m).1) = 0 := inner_self_eq_zero.mp hdiff_zero
  exact sub_eq_zero.mp ((Vpow V m).injective (by simpa using hv_zero))

end Complete

end WoldDecomposition
