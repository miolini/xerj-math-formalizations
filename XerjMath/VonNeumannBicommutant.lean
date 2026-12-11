module

public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Von Neumann bicommutant theorem

This file proves von Neumann's bicommutant theorem (`Q528987` in the Xerj Math observatory /
Mathlib 1000+ list) for any unital `*-subalgebra` `𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)` on a complex
Hilbert space `H`:

* `VonNeumannBicommutant.commutant` & `VonNeumannBicommutant.bicommutant`: the commutant `S'` and
  bicommutant `S''`.
* `VonNeumannBicommutant.sotClosure` & `VonNeumannBicommutant.wotClosure`: the strong operator
  topology (SOT) and weak operator topology (WOT) closures.
* `VonNeumannBicommutant.exists_mem_norm_sub_lt`: every `T ∈ bicommutant 𝒜` can be approximated in
  the strong operator topology by elements of `𝒜` on any finite tuple `x : Fin n → H`.
* `VonNeumannBicommutant.bicommutant_eq_sotClosure`: `bicommutant (𝒜 : Set _) = sotClosure 𝒜`.
* `VonNeumannBicommutant.bicommutant_eq_wotClosure`: `bicommutant (𝒜 : Set _) = wotClosure 𝒜`.
-/

open scoped InnerProductSpace

public section

namespace VonNeumannBicommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The commutant `S'` of a set `S` of bounded operators on `H`. -/
def commutant (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∀ A ∈ S, T * A = A * T}

/-- The bicommutant `S''` of a set `S` of bounded operators on `H`. -/
def bicommutant (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  commutant (commutant S)

/-- The strong operator topology (SOT) closure of a set `S` of bounded operators on `H`. -/
def sotClosure (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∀ (n : ℕ) (x : Fin n → H) (ε : ℝ), 0 < ε →
    ∃ A ∈ S, ∀ i : Fin n, ‖T (x i) - A (x i)‖ < ε}

/-- The weak operator topology (WOT) closure of a set `S` of bounded operators on `H`. -/
def wotClosure (S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H) :=
  {T | ∀ (n : ℕ) (x y : Fin n → H) (ε : ℝ), 0 < ε →
    ∃ A ∈ S, ∀ i : Fin n, ‖inner ℂ (T (x i) - A (x i)) (y i)‖ < ε}

end VonNeumannBicommutant

end

namespace VonNeumannBicommutant

private lemma star_starProjection {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K : Submodule ℂ H) [K.HasOrthogonalProjection] :
    star K.starProjection = K.starProjection := by
  refine ContinuousLinearMap.ext fun x => ?_
  refine ext_inner_right ℂ fun y => ?_
  change inner ℂ (ContinuousLinearMap.adjoint K.starProjection x) y =
    inner ℂ (K.starProjection x) y
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : inner ℂ (x - K.starProjection x) (K.starProjection y) = 0 :=
    K.starProjection_inner_eq_zero x (K.starProjection y) (K.starProjection_apply_mem y)
  have h2 : inner ℂ (K.starProjection x) (y - K.starProjection y) = 0 := by
    rw [← inner_conj_symm]
    have := K.starProjection_inner_eq_zero y (K.starProjection x) (K.starProjection_apply_mem x)
    rw [this, map_zero]
  rw [inner_sub_left, sub_eq_zero] at h1
  rw [inner_sub_right, sub_eq_zero] at h2
  exact h1.trans h2.symm

/-- The `n = 1` cyclic-subspace step: if `T ∈ bicommutant 𝒜`, then `T v ∈ closure {A v | A ∈ 𝒜}`. -/
private lemma mem_closure_orbit_of_mem_bicommutant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ bicommutant (𝒜 : Set (H →L[ℂ] H))) (v : H) :
    T v ∈ closure {y : H | ∃ A ∈ 𝒜, A v = y} := by
  let K₀ : Submodule ℂ H :=
    { carrier := {y : H | ∃ A ∈ 𝒜, A v = y}
      add_mem' := by
        rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
        exact ⟨A + B, add_mem hA hB, rfl⟩
      zero_mem' := ⟨0, zero_mem 𝒜, rfl⟩
      smul_mem' := by
        rintro c _ ⟨A, hA, rfl⟩
        exact ⟨c • A, 𝒜.smul_mem hA c, rfl⟩ }
  let K : Submodule ℂ H := K₀.topologicalClosure
  have hK_closed : IsClosed (K : Set H) := Submodule.isClosed_topologicalClosure K₀
  have : CompleteSpace K := hK_closed.completeSpace_coe
  let P : H →L[ℂ] H := K.starProjection
  have hK_inv : ∀ A ∈ 𝒜, ∀ y ∈ K, A y ∈ K := by
    intro A hA y hy
    have hmaps : Set.MapsTo A (K₀ : Set H) (K : Set H) := by
      rintro _ ⟨B, hB, rfl⟩
      exact Submodule.le_topologicalClosure K₀ ⟨A * B, mul_mem hA hB, rfl⟩
    have hcl : A '' closure (K₀ : Set H) ⊆ closure (A '' (K₀ : Set H)) :=
      image_closure_subset_closure_image A.continuous
    have hsub : closure (A '' (K₀ : Set H)) ⊆ (K : Set H) :=
      closure_minimal (hmaps.image_subset) hK_closed
    exact hsub (hcl ⟨y, hy, rfl⟩)
  have hP_comm : P ∈ commutant (𝒜 : Set (H →L[ℂ] H)) := by
    intro A hA
    have hPAP_eq : ∀ B ∈ 𝒜, P * B * P = B * P := by
      intro B hB
      ext x
      change P (B (P x)) = B (P x)
      exact K.starProjection_eq_self_iff.mpr (hK_inv B hB (P x) (K.starProjection_apply_mem x))
    have h1 : P * A * P = A * P := hPAP_eq A hA
    have h2 : P * star A * P = star A * P := hPAP_eq (star A) (star_mem hA)
    have hstarP : star P = P := star_starProjection K
    have h3 : P * A * P = P * A := by
      have h := congrArg star h2
      simp only [star_mul, star_star, hstarP, mul_assoc] at h
      simpa [mul_assoc] using h
    exact h3.symm.trans h1
  have hTP : T * P = P * T := hT P hP_comm
  have hv_mem : v ∈ K := Submodule.le_topologicalClosure K₀ ⟨1, one_mem 𝒜, rfl⟩
  have hPv : P v = v := K.starProjection_eq_self_iff.mpr hv_mem
  have hTv_mem : T v ∈ K := by
    have h1 : T v = P (T v) := by
      calc
        T v = T (P v) := by rw [hPv]
        _ = (T * P) v := rfl
        _ = (P * T) v := by rw [hTP]
        _ = P (T v) := rfl
    rw [h1]
    exact K.starProjection_apply_mem (T v)
  exact hTv_mem

/-- The diagonal amplification `diagOp n : (H →L[ℂ] H) →⋆ₐ[ℂ] (Hₙ →L[ℂ] Hₙ)` acting on
`Hₙ = PiLp 2 (fun _ : Fin n => H)`. -/
private noncomputable def diagOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) :=
  let Hn := PiLp 2 (fun _ : Fin n => H)
  let mkOp : (H →L[ℂ] H) → (Hn →L[ℂ] Hn) := fun T =>
    LinearMap.mkContinuous
      { toFun := fun v => WithLp.toLp 2 (fun i => T (v i))
        map_add' := fun u v => by ext i; change T (u i + v i) = T (u i) + T (v i); exact map_add T _ _
        map_smul' := fun c v => by ext i; change T (c • v i) = c • T (v i); exact map_smul T c _ }
      ‖T‖
      (fun v => by
        change ‖WithLp.toLp 2 (fun i => T (v i))‖ ≤ ‖T‖ * ‖v‖
        have hsq : ‖WithLp.toLp 2 (fun i => T (v i))‖ ^ 2 ≤ (‖T‖ * ‖v‖) ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm (v i)) 2
        nlinarith [norm_nonneg (WithLp.toLp 2 (fun i => T (v i))),
          mul_nonneg (norm_nonneg T) (norm_nonneg v)])
  { toFun := mkOp
    map_one' := by ext v i; rfl
    map_mul' := fun A B => by ext v i; rfl
    map_zero' := by ext v i; rfl
    map_add' := fun A B => by ext v i; rfl
    commutes' := fun c => by
      ext v i
      change c • v i = c • v i
      rfl
    map_star' := fun A => by
      refine ContinuousLinearMap.ext fun u => ?_
      refine ext_inner_right ℂ fun v => ?_
      change inner ℂ (mkOp (star A) u) v = inner ℂ (ContinuousLinearMap.adjoint (mkOp A) u) v
      rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact ContinuousLinearMap.adjoint_inner_left A (v i) (u i) }

private lemma diagOp_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) (T : H →L[ℂ] H) (v : PiLp 2 (fun _ : Fin n => H)) (i : Fin n) :
    (diagOp (H := H) n T v) i = T (v i) := rfl

private lemma diagOp_mem_bicommutant {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (n : ℕ) (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ bicommutant (𝒜 : Set (H →L[ℂ] H))) :
    diagOp (H := H) n T ∈ bicommutant ((𝒜.map (diagOp (H := H) n) : StarSubalgebra ℂ _) : Set _) := by
  let Hn := PiLp 2 (fun _ : Fin n => H)
  let proj : Fin n → (Hn →L[ℂ] H) := fun i => PiLp.proj 2 (fun _ : Fin n => H) i
  let inj : Fin n → (H →L[ℂ] Hn) := fun j =>
    LinearMap.mkContinuous
      { toFun := fun x => WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => H) j x)
        map_add' := fun x y => by
          ext i
          change Pi.single (M := fun _ : Fin n => H) j (x + y) i =
            Pi.single (M := fun _ : Fin n => H) j x i + Pi.single (M := fun _ : Fin n => H) j y i
          simp [Pi.single_add]
        map_smul' := fun c x => by
          ext i
          change Pi.single (M := fun _ : Fin n => H) j (c • x) i =
            c • Pi.single (M := fun _ : Fin n => H) j x i
          simp [Pi.single_smul] }
      1
      (fun x => by
        change ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => H) j x)‖ ≤ 1 * ‖x‖
        rw [one_mul]
        have hsq : ‖WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => H) j x)‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2]
          rw [Finset.sum_eq_single j]
          · simp
          · intro i _ hij; simp [Pi.single_eq_of_ne hij]
          · intro h; exact (h (Finset.mem_univ j)).elim
        nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (M := fun _ : Fin n => H) j x)),
          norm_nonneg x])
  have hinj_apply : ∀ j x i, (inj j x) i = Pi.single (M := fun _ : Fin n => H) j x i :=
    fun _ _ _ => rfl
  have hdecomp : ∀ v : Hn, v = ∑ j : Fin n, inj j (v j) := fun v => by
    ext i
    have hsum : (∑ j : Fin n, inj j (v j)) i = ∑ j : Fin n, (inj j (v j)) i :=
      map_sum (proj i) (fun j => inj j (v j)) Finset.univ
    rw [hsum, Finset.sum_eq_single i]
    · simp [hinj_apply]
    · intro j _ hji; simp [hinj_apply, Pi.single_eq_of_ne (Ne.symm hji)]
    · intro h; exact (h (Finset.mem_univ i)).elim
  intro S hS
  have hSij_comm : ∀ i j : Fin n, (proj i).comp (S.comp (inj j)) ∈ commutant (𝒜 : Set _) := by
    intro i j A hA
    have hSA : S * diagOp (H := H) n A = diagOp (H := H) n A * S :=
      hS (diagOp (H := H) n A) ⟨A, hA, rfl⟩
    ext x
    have h1 : diagOp (H := H) n A (inj j x) = inj j (A x) := by
      ext k
      rw [diagOp_apply, hinj_apply, hinj_apply]
      by_cases hk : k = j
      · subst hk; simp
      · simp [Pi.single_eq_of_ne hk]
    have h2 : (S * diagOp (H := H) n A) (inj j x) = (diagOp (H := H) n A * S) (inj j x) :=
      congrFun (congrArg DFunLike.coe hSA) (inj j x)
    have h3 : (S (inj j (A x))) i = A ((S (inj j x)) i) := by
      have := congrArg (proj i) h2
      change (S (diagOp (H := H) n A (inj j x))) i = (diagOp (H := H) n A (S (inj j x))) i at this
      rwa [h1, diagOp_apply] at this
    exact h3
  ext v i
  have hSv : S v = ∑ j : Fin n, S (inj j (v j)) := by
    conv_lhs => rw [hdecomp v]
    rw [map_sum]
  have hTv : diagOp (H := H) n T v = ∑ j : Fin n, inj j (T (v j)) := by
    ext k
    have hsum : (∑ j : Fin n, inj j (T (v j))) k = ∑ j : Fin n, (inj j (T (v j))) k :=
      map_sum (proj k) (fun j => inj j (T (v j))) Finset.univ
    rw [diagOp_apply, hsum, Finset.sum_eq_single k]
    · simp [hinj_apply]
    · intro j _ hjk; simp [hinj_apply, Pi.single_eq_of_ne (Ne.symm hjk)]
    · intro h; exact (h (Finset.mem_univ k)).elim
  have hSTv : S (diagOp (H := H) n T v) = ∑ j : Fin n, S (inj j (T (v j))) := by
    rw [hTv, map_sum]
  change T ((S v) i) = (S (diagOp (H := H) n T v)) i
  have hsum1 : (∑ j : Fin n, S (inj j (v j))) i = ∑ j : Fin n, (S (inj j (v j))) i :=
    map_sum (proj i) (fun j => S (inj j (v j))) Finset.univ
  have hsum2 : (∑ j : Fin n, S (inj j (T (v j)))) i = ∑ j : Fin n, (S (inj j (T (v j)))) i :=
    map_sum (proj i) (fun j => S (inj j (T (v j)))) Finset.univ
  rw [hSv, hSTv, hsum1, hsum2, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hT_Sij := hT _ (hSij_comm i j)
  exact congrFun (congrArg DFunLike.coe hT_Sij) (v j)

end VonNeumannBicommutant

public section

namespace VonNeumannBicommutant

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Von Neumann bicommutant theorem (SOT approximation)**: for a unital `*-subalgebra`
`𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)` and any `T ∈ bicommutant 𝒜`, `T` can be approximated in the
strong operator topology on any finite tuple `x : Fin n → H` by elements of `𝒜`. -/
theorem exists_mem_norm_sub_lt (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) {T : H →L[ℂ] H}
    (hT : T ∈ bicommutant (𝒜 : Set (H →L[ℂ] H)))
    (n : ℕ) (x : Fin n → H) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ 𝒜, ∀ i : Fin n, ‖T (x i) - A (x i)‖ < ε := by
  let v : PiLp 2 (fun _ : Fin n => H) := WithLp.toLp 2 x
  have hmem := mem_closure_orbit_of_mem_bicommutant (𝒜.map (diagOp (H := H) n))
    (diagOp_mem_bicommutant n 𝒜 hT) v
  rw [Metric.mem_closure_iff] at hmem
  obtain ⟨_, ⟨_, ⟨A, hA, rfl⟩, rfl⟩, hdist⟩ := hmem ε hε
  refine ⟨A, hA, fun i => ?_⟩
  have hle : ‖T (x i) - A (x i)‖ ≤ ‖diagOp (H := H) n T v - diagOp (H := H) n A v‖ :=
    PiLp.norm_apply_le (diagOp (H := H) n T v - diagOp (H := H) n A v) i
  rw [dist_eq_norm] at hdist
  exact lt_of_le_of_lt hle hdist

/-- **Von Neumann bicommutant theorem (SOT closure)**: for any unital `*-subalgebra`
`𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)`, its bicommutant equals its strong operator topology closure. -/
theorem bicommutant_eq_sotClosure (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) :
    bicommutant (𝒜 : Set (H →L[ℂ] H)) = sotClosure (𝒜 : Set (H →L[ℂ] H)) := by
  ext T
  constructor
  · intro hT n x ε hε
    exact exists_mem_norm_sub_lt 𝒜 hT n x hε
  · intro hT S hS
    ext x
    refine eq_of_forall_dist_le fun ε hε => ?_
    let δ : ℝ := ε / (2 * (‖S‖ + 1))
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    let pts : Fin 2 → H := ![x, S x]
    obtain ⟨A, hA, happrox⟩ := hT 2 pts δ hδ_pos
    have h0 : ‖T x - A x‖ < δ := happrox 0
    have h1 : ‖T (S x) - A (S x)‖ < δ := happrox 1
    have hSA : S * A = A * S := hS A hA
    have hSAx : S (A x) = A (S x) := congrFun (congrArg DFunLike.coe hSA) x
    have hsplit : T (S x) - S (T x) = (T (S x) - A (S x)) - S (T x - A x) := by
      rw [map_sub, hSAx]; abel
    rw [dist_eq_norm]
    change ‖T (S x) - S (T x)‖ ≤ ε
    rw [hsplit]
    have htri : ‖(T (S x) - A (S x)) - S (T x - A x)‖ ≤
        ‖T (S x) - A (S x)‖ + ‖S (T x - A x)‖ := norm_sub_le _ _
    have hS_bound : ‖S (T x - A x)‖ ≤ ‖S‖ * δ :=
      le_trans (S.le_opNorm _) (mul_le_mul_of_nonneg_left (le_of_lt h0) (norm_nonneg S))
    have hsum_le : δ + ‖S‖ * δ ≤ ε := by
      dsimp only [δ]
      have hne : ‖S‖ + 1 ≠ 0 := by positivity
      have heq : ε / (2 * (‖S‖ + 1)) + ‖S‖ * (ε / (2 * (‖S‖ + 1))) = ε / 2 := by
        field_simp
        ring
      linarith
    linarith

/-- **Von Neumann bicommutant theorem (WOT closure)**: for any unital `*-subalgebra`
`𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)`, its bicommutant equals its weak operator topology closure. -/
theorem bicommutant_eq_wotClosure (𝒜 : StarSubalgebra ℂ (H →L[ℂ] H)) :
    bicommutant (𝒜 : Set (H →L[ℂ] H)) = wotClosure (𝒜 : Set (H →L[ℂ] H)) := by
  ext T
  constructor
  · intro hT n x y ε hε
    let M : ℝ := (∑ i : Fin n, ‖y i‖) + 1
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ i : Fin n, ‖y i‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
    obtain ⟨A, hA, happrox⟩ := exists_mem_norm_sub_lt 𝒜 hT n x (div_pos hε hM_pos)
    refine ⟨A, hA, fun i => ?_⟩
    have hyi : ‖y i‖ ≤ M := by
      have hle : ‖y i‖ ≤ ∑ j : Fin n, ‖y j‖ :=
        Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
      linarith
    calc
      ‖inner ℂ (T (x i) - A (x i)) (y i)‖
        ≤ ‖T (x i) - A (x i)‖ * ‖y i‖ := norm_inner_le_norm _ _
      _ ≤ ‖T (x i) - A (x i)‖ * M := mul_le_mul_of_nonneg_left hyi (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right (happrox i) hM_pos
      _ = ε := div_mul_cancel₀ ε (ne_of_gt hM_pos)
  · intro hT S hS
    ext x
    refine ext_inner_right ℂ fun y => ?_
    refine eq_of_forall_dist_le fun ε hε => ?_
    let xs : Fin 2 → H := ![S x, x]
    let ys : Fin 2 → H := ![y, (star S) y]
    obtain ⟨A, hA, happrox⟩ := hT 2 xs ys (ε / 2) (half_pos hε)
    have h0 : ‖inner ℂ (T (S x) - A (S x)) y‖ < ε / 2 := happrox 0
    have h1 : ‖inner ℂ (T x - A x) ((star S) y)‖ < ε / 2 := happrox 1
    have hSAx : S (A x) = A (S x) := congrFun (congrArg DFunLike.coe (hS A hA)) x
    have hinner : inner ℂ (T (S x)) y - inner ℂ (S (T x)) y =
        inner ℂ (T (S x) - A (S x)) y - inner ℂ (T x - A x) ((star S) y) := by
      have hadj : inner ℂ (S (T x - A x)) y = inner ℂ (T x - A x) ((star S) y) :=
        (ContinuousLinearMap.adjoint_inner_right S (T x - A x) y).symm
      rw [← hadj, map_sub, hSAx, inner_sub_left, inner_sub_left]
      ring
    rw [dist_eq_norm]
    change ‖inner ℂ (T (S x)) y - inner ℂ (S (T x)) y‖ ≤ ε
    rw [hinner]
    exact le_of_lt (lt_of_le_of_lt (norm_sub_le _ _) (by linarith))

end VonNeumannBicommutant

end
