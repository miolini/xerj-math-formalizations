module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Courant–Fischer–Weyl Min-Max Theorem

This file formalizes the **Courant–Fischer–Weyl min-max theorem** for Hermitian matrices
`A : Matrix (Fin n) (Fin n) 𝕜` over `𝕜 = ℝ` or `ℂ` (`[RCLike 𝕜]`):

* `MinMaxTheorem.sortedEigenvalues`: the real eigenvalues of `A` sorted in nondecreasing order
  `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}`.
* `MinMaxTheorem.rayleigh`: the Rayleigh quotient numerator `RCLike.re (inner 𝕜 x (A.toEuclideanLin x))`
  (equal to `⟪x, A x⟫` for unit vectors `‖x‖ = 1`).
* `MinMaxTheorem.courant_fischer_min_max`:
  `λ_k = sInf {sSup {rayleigh A x | x ∈ V ∧ ‖x‖ = 1} | dim V = k + 1}`.
* `MinMaxTheorem.courant_fischer_max_min`:
  `λ_k = sSup {sInf {rayleigh A x | x ∈ W ∧ ‖x‖ = 1} | dim W = n - k}`.
* `MinMaxTheorem.weyl_monotonicity`: if `A, B` are Hermitian with `∀ x, rayleigh A x ≤ rayleigh B x`,
  then `sortedEigenvalues hA k ≤ sortedEigenvalues hB k` for every `k : Fin n`.
-/

namespace MinMaxTheorem

public section

/-- The eigenvalues of a Hermitian matrix `A : Matrix (Fin n) (Fin n) 𝕜` sorted in nondecreasing
order `λ₀ ≤ λ₁ ≤ ⋯ ≤ λ_{n-1}`. -/
noncomputable def sortedEigenvalues {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) : Fin n → ℝ :=
  hA.eigenvalues ∘ Tuple.sort hA.eigenvalues

/-- The sorted eigenvalues are nondecreasing. -/
theorem sortedEigenvalues_monotone {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    Monotone (sortedEigenvalues hA) :=
  Tuple.monotone_sort hA.eigenvalues

/-- The real part of the quadratic form `⟪x, A x⟫` (for unit vectors `‖x‖ = 1`, this is the
Rayleigh quotient of `A` at `x`). -/
noncomputable def rayleigh {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (A : Matrix (Fin n) (Fin n) 𝕜) (x : EuclideanSpace 𝕜 (Fin n)) : ℝ :=
  RCLike.re (inner 𝕜 x (Matrix.toEuclideanLin A x))

end

private noncomputable def sortedBasis {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) :
    OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
  hA.eigenvectorBasis.reindex (Tuple.sort hA.eigenvalues).symm

private lemma sortedBasis_apply {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    sortedBasis hA i = hA.eigenvectorBasis (Tuple.sort hA.eigenvalues i) := by
  simp [sortedBasis]

private lemma toEuclideanLin_sortedBasis {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (i : Fin n) :
    Matrix.toEuclideanLin A (sortedBasis hA i) =
      (sortedEigenvalues hA i : 𝕜) • sortedBasis hA i := by
  rw [sortedBasis_apply]
  ext j
  have h := congrFun (hA.mulVec_eigenvectorBasis (Tuple.sort hA.eigenvalues i)) j
  simpa [Matrix.toEuclideanLin, sortedEigenvalues] using h

private lemma rayleigh_eq_sum {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 (Fin n)) :
    rayleigh A x = ∑ i : Fin n, sortedEigenvalues hA i * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 := by
  set b := sortedBasis hA
  have hx : x = ∑ i : Fin n, inner 𝕜 (b i) x • b i := (b.sum_repr' x).symm
  have hAx : Matrix.toEuclideanLin A x =
      ∑ i : Fin n, ((sortedEigenvalues hA i : 𝕜) * inner 𝕜 (b i) x) • b i := by
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, toEuclideanLin_sortedBasis hA i, smul_smul, mul_comm]
  have hinner : inner 𝕜 x (Matrix.toEuclideanLin A x) =
      ∑ i : Fin n, (sortedEigenvalues hA i : 𝕜) * ((‖inner 𝕜 (b i) x‖ ^ 2 : ℝ) : 𝕜) := by
    rw [hAx, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, ← inner_conj_symm x (b i)]
    have hmul : inner 𝕜 (b i) x * (starRingEnd 𝕜) (inner 𝕜 (b i) x) =
        ((‖inner 𝕜 (b i) x‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.mul_conj]
      push_cast
      rfl
    calc
      (sortedEigenvalues hA i : 𝕜) * inner 𝕜 (b i) x * (starRingEnd 𝕜) (inner 𝕜 (b i) x)
        = (sortedEigenvalues hA i : 𝕜) *
            (inner 𝕜 (b i) x * (starRingEnd 𝕜) (inner 𝕜 (b i) x)) := by ring
      _ = (sortedEigenvalues hA i : 𝕜) * ((‖inner 𝕜 (b i) x‖ ^ 2 : ℝ) : 𝕜) := by rw [hmul]
  unfold rayleigh
  rw [hinner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RCLike.ofReal_mul, RCLike.ofReal_re]

private lemma sum_sq_norm_inner_sortedBasis {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (x : EuclideanSpace 𝕜 (Fin n)) :
    ∑ i : Fin n, ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 = ‖x‖ ^ 2 :=
  (sortedBasis hA).sum_sq_norm_inner_right x

private lemma inner_eq_zero_of_mem_span_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {k i : Fin n}
    {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | j ≤ k}))
    (hi : k < i) :
    inner 𝕜 (sortedBasis hA i) x = 0 := by
  refine Submodule.span_induction (p := fun y _ => inner 𝕜 (sortedBasis hA i) y = 0)
    ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hx
  rintro _ ⟨j, hj, rfl⟩
  have hne : i ≠ j := ne_of_gt (lt_of_le_of_lt hj hi)
  exact (sortedBasis hA).orthonormal.2 hne

private lemma inner_eq_zero_of_mem_span_ge {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) {k i : Fin n}
    {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | k ≤ j}))
    (hi : i < k) :
    inner 𝕜 (sortedBasis hA i) x = 0 := by
  refine Submodule.span_induction (p := fun y _ => inner 𝕜 (sortedBasis hA i) y = 0)
    ?_ (by simp) (fun _ _ _ _ h1 h2 => by rw [inner_add_right, h1, h2, add_zero])
    (fun c _ _ h1 => by rw [inner_smul_right, h1, mul_zero]) hx
  rintro _ ⟨j, hj, rfl⟩
  have hne : i ≠ j := ne_of_lt (lt_of_lt_of_le hi hj)
  exact (sortedBasis hA).orthonormal.2 hne

private lemma finrank_span_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | j ≤ k})) = k.1 + 1 := by
  have hli : LinearIndependent 𝕜 (fun j : {j : Fin n | j ≤ k} => sortedBasis hA j.1) :=
    (sortedBasis hA).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun j : {j : Fin n | j ≤ k} => sortedBasis hA j.1) =
      (sortedBasis hA) '' {j : Fin n | j ≤ k} := by
    ext x; simp
  rw [← hrange, finrank_span_eq_card hli]
  have hcard : Fintype.card {j : Fin n | j ≤ k} = (Finset.Iic k).card := by
    rw [Fintype.card_subtype]
    congr 1; ext j; simp
  rw [hcard, Fin.card_Iic]

private lemma finrank_span_ge {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n) :
    Module.finrank 𝕜 (Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | k ≤ j})) = n - k.1 := by
  have hli : LinearIndependent 𝕜 (fun j : {j : Fin n | k ≤ j} => sortedBasis hA j.1) :=
    (sortedBasis hA).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range (fun j : {j : Fin n | k ≤ j} => sortedBasis hA j.1) =
      (sortedBasis hA) '' {j : Fin n | k ≤ j} := by
    ext x; simp
  rw [← hrange, finrank_span_eq_card hli]
  have hcard : Fintype.card {j : Fin n | k ≤ j} = (Finset.Ici k).card := by
    rw [Fintype.card_subtype]
    congr 1; ext j; simp
  rw [hcard, Fin.card_Ici]

private lemma exists_unit_mem_inf {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {U V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))}
    (hdim : n < Module.finrank 𝕜 U + Module.finrank 𝕜 V) :
    ∃ x : EuclideanSpace 𝕜 (Fin n), x ∈ U ∧ x ∈ V ∧ ‖x‖ = 1 := by
  have htot : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = n := by simp
  have hsup : Module.finrank 𝕜 (U ⊔ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) ≤ n :=
    (Submodule.finrank_le _).trans htot.le
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq U V
  have hinf : 0 < Module.finrank 𝕜 (U ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) := by omega
  have hne : (U ⊓ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) ≠ ⊥ := by
    intro h0; rw [h0, finrank_bot] at hinf; omega
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  refine ⟨((‖y‖⁻¹ : ℝ) : 𝕜) • y, (U ⊓ V).smul_mem _ hy |>.1, (U ⊓ V).smul_mem _ hy |>.2, ?_⟩
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hyn), inv_mul_cancel₀ hyn.ne']

private lemma rayleigh_le_of_mem_span_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n)
    {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | j ≤ k})) (hnorm : ‖x‖ = 1) :
    rayleigh A x ≤ sortedEigenvalues hA k := by
  rw [rayleigh_eq_sum hA x]
  calc
    ∑ i : Fin n, sortedEigenvalues hA i * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2
      ≤ ∑ i : Fin n, sortedEigenvalues hA k * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hik : i ≤ k
          · exact mul_le_mul_of_nonneg_right (sortedEigenvalues_monotone hA hik) (sq_nonneg _)
          · have h0 : inner 𝕜 (sortedBasis hA i) x = 0 :=
              inner_eq_zero_of_mem_span_le hA hx (lt_of_not_ge hik)
            simp [h0]
    _ = sortedEigenvalues hA k * ∑ i : Fin n, ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
    _ = sortedEigenvalues hA k := by
          rw [sum_sq_norm_inner_sortedBasis hA x, hnorm, one_pow, mul_one]

private lemma ge_rayleigh_of_mem_span_ge {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n)
    {x : EuclideanSpace 𝕜 (Fin n)}
    (hx : x ∈ Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | k ≤ j})) (hnorm : ‖x‖ = 1) :
    sortedEigenvalues hA k ≤ rayleigh A x := by
  rw [rayleigh_eq_sum hA x]
  calc
    sortedEigenvalues hA k
      = sortedEigenvalues hA k * ∑ i : Fin n, ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 := by
          rw [sum_sq_norm_inner_sortedBasis hA x, hnorm, one_pow, mul_one]
    _ = ∑ i : Fin n, sortedEigenvalues hA k * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 :=
          Finset.mul_sum _ _ _
    _ ≤ ∑ i : Fin n, sortedEigenvalues hA i * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases hki : k ≤ i
          · exact mul_le_mul_of_nonneg_right (sortedEigenvalues_monotone hA hki) (sq_nonneg _)
          · have h0 : inner 𝕜 (sortedBasis hA i) x = 0 :=
              inner_eq_zero_of_mem_span_ge hA hx (lt_of_not_ge hki)
            simp [h0]

private lemma rayleigh_bddAbove {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    BddAbove {r : ℝ | ∃ x ∈ V, ‖x‖ = 1 ∧ rayleigh A x = r} := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    rintro r ⟨x, _, hnorm, _⟩
    have : x = 0 := Subsingleton.elim x 0
    simp [this] at hnorm
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    set kmax : Fin n := ⟨n - 1, by omega⟩
    refine ⟨sortedEigenvalues hA kmax, ?_⟩
    rintro _ ⟨x, _, hnorm, rfl⟩
    rw [rayleigh_eq_sum hA x]
    calc
      ∑ i : Fin n, sortedEigenvalues hA i * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2
        ≤ ∑ i : Fin n, sortedEigenvalues hA kmax * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (sortedEigenvalues_monotone hA (Fin.le_iff_val_le_val.mpr (by dsimp [kmax]; omega))) (sq_nonneg _)
      _ = sortedEigenvalues hA kmax * ∑ i : Fin n, ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 :=
            (Finset.mul_sum _ _ _).symm
      _ = sortedEigenvalues hA kmax := by
            rw [sum_sq_norm_inner_sortedBasis hA x, hnorm, one_pow, mul_one]

private lemma rayleigh_bddBelow {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))) :
    BddBelow {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ rayleigh A x = r} := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨0, ?_⟩
    rintro r ⟨x, _, hnorm, _⟩
    have : x = 0 := Subsingleton.elim x 0
    simp [this] at hnorm
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    set kmin : Fin n := ⟨0, hpos⟩
    refine ⟨sortedEigenvalues hA kmin, ?_⟩
    rintro _ ⟨x, _, hnorm, rfl⟩
    rw [rayleigh_eq_sum hA x]
    calc
      sortedEigenvalues hA kmin
        = sortedEigenvalues hA kmin * ∑ i : Fin n, ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 := by
            rw [sum_sq_norm_inner_sortedBasis hA x, hnorm, one_pow, mul_one]
      _ = ∑ i : Fin n, sortedEigenvalues hA kmin * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, sortedEigenvalues hA i * ‖inner 𝕜 (sortedBasis hA i) x‖ ^ 2 :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_right
                (sortedEigenvalues_monotone hA (Fin.le_iff_val_le_val.mpr (Nat.zero_le i.1))) (sq_nonneg _)

public section

/-- **Courant–Fischer lower bound**: for any subspace `V` of dimension `≥ k + 1`, there exists a
unit vector `x ∈ V` with `sortedEigenvalues hA k ≤ rayleigh A x`. -/
theorem courant_fischer_exists_ge {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n)
    {V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hV : k.1 + 1 ≤ Module.finrank 𝕜 V) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ sortedEigenvalues hA k ≤ rayleigh A x := by
  set Wk := Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | k ≤ j})
  have hdim : n < Module.finrank 𝕜 V + Module.finrank 𝕜 Wk := by
    rw [finrank_span_ge hA k]; omega
  obtain ⟨x, hxV, hxW, hnorm⟩ := exists_unit_mem_inf hdim
  exact ⟨x, hxV, hnorm, ge_rayleigh_of_mem_span_ge hA k hxW hnorm⟩

/-- **Courant–Fischer upper bound**: for any subspace `W` of dimension `≥ n - k`, there exists a
unit vector `x ∈ W` with `rayleigh A x ≤ sortedEigenvalues hA k`. -/
theorem courant_fischer_exists_le {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n)
    {W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n))} (hW : n - k.1 ≤ Module.finrank 𝕜 W) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ rayleigh A x ≤ sortedEigenvalues hA k := by
  set Uk := Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | j ≤ k})
  have hdim : n < Module.finrank 𝕜 W + Module.finrank 𝕜 Uk := by
    rw [finrank_span_le hA k]; omega
  obtain ⟨x, hxW, hxU, hnorm⟩ := exists_unit_mem_inf hdim
  exact ⟨x, hxW, hnorm, rayleigh_le_of_mem_span_le hA k hxU hnorm⟩

/-- **Courant–Fischer–Weyl min-max theorem**:
For any Hermitian matrix `A : Matrix (Fin n) (Fin n) 𝕜` (`𝕜 = ℝ` or `ℂ`), the `k`-th smallest
eigenvalue equals
`min_{dim V = k + 1} max_{x ∈ V, ‖x‖ = 1} ⟪x, A x⟫`. -/
theorem courant_fischer_min_max {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n) :
    sortedEigenvalues hA k =
      sInf {m : ℝ | ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Module.finrank 𝕜 V = k.1 + 1 ∧
        m = sSup {r : ℝ | ∃ x ∈ V, ‖x‖ = 1 ∧ rayleigh A x = r}} := by
  set Uk := Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | j ≤ k})
  have hUk_dim : Module.finrank 𝕜 Uk = k.1 + 1 := finrank_span_le hA k
  have hUk_sup : sSup {r : ℝ | ∃ x ∈ Uk, ‖x‖ = 1 ∧ rayleigh A x = r} = sortedEigenvalues hA k := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ?_ ?_
      · refine ⟨sortedEigenvalues hA k, sortedBasis hA k,
          Submodule.subset_span ⟨k, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩,
          (sortedBasis hA).orthonormal.1 k, ?_⟩
        rw [rayleigh_eq_sum hA]
        rw [Finset.sum_eq_single k]
        · simp [(sortedBasis hA).orthonormal.1 k]
        · intro i _ hik
          simp [(sortedBasis hA).orthonormal.2 hik]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · rintro _ ⟨x, hx, hnorm, rfl⟩
        exact rayleigh_le_of_mem_span_le hA k hx hnorm
    · refine le_csSup (rayleigh_bddAbove hA Uk) ?_
      refine ⟨sortedBasis hA k, Submodule.subset_span ⟨k, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩,
        (sortedBasis hA).orthonormal.1 k, ?_⟩
      rw [rayleigh_eq_sum hA, Finset.sum_eq_single k]
      · simp [(sortedBasis hA).orthonormal.1 k]
      · intro i _ hik
        simp [(sortedBasis hA).orthonormal.2 hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
  have hmem : sortedEigenvalues hA k ∈
      {m : ℝ | ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Module.finrank 𝕜 V = k.1 + 1 ∧
        m = sSup {r : ℝ | ∃ x ∈ V, ‖x‖ = 1 ∧ rayleigh A x = r}} :=
    ⟨Uk, hUk_dim, hUk_sup.symm⟩
  have hlb : ∀ m ∈ {m : ℝ | ∃ V : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Module.finrank 𝕜 V = k.1 + 1 ∧
        m = sSup {r : ℝ | ∃ x ∈ V, ‖x‖ = 1 ∧ rayleigh A x = r}},
      sortedEigenvalues hA k ≤ m := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨x, hxV, hnorm, hle⟩ := courant_fischer_exists_ge hA k hV.ge
    exact hle.trans (le_csSup (rayleigh_bddAbove hA V) ⟨x, hxV, hnorm, rfl⟩)
  exact le_antisymm (le_csInf ⟨_, hmem⟩ hlb) (csInf_le ⟨_, hlb⟩ hmem)

/-- **Courant–Fischer–Weyl max-min theorem**:
For any Hermitian matrix `A : Matrix (Fin n) (Fin n) 𝕜` (`𝕜 = ℝ` or `ℂ`), the `k`-th smallest
eigenvalue equals
`max_{dim W = n - k} min_{x ∈ W, ‖x‖ = 1} ⟪x, A x⟫`. -/
theorem courant_fischer_max_min {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (k : Fin n) :
    sortedEigenvalues hA k =
      sSup {m : ℝ | ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Module.finrank 𝕜 W = n - k.1 ∧
        m = sInf {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ rayleigh A x = r}} := by
  set Wk := Submodule.span 𝕜 ((sortedBasis hA) '' {j : Fin n | k ≤ j})
  have hWk_dim : Module.finrank 𝕜 Wk = n - k.1 := finrank_span_ge hA k
  have hWk_inf : sInf {r : ℝ | ∃ x ∈ Wk, ‖x‖ = 1 ∧ rayleigh A x = r} = sortedEigenvalues hA k := by
    refine le_antisymm ?_ ?_
    · refine csInf_le (rayleigh_bddBelow hA Wk) ?_
      refine ⟨sortedBasis hA k, Submodule.subset_span ⟨k, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩,
        (sortedBasis hA).orthonormal.1 k, ?_⟩
      rw [rayleigh_eq_sum hA, Finset.sum_eq_single k]
      · simp [(sortedBasis hA).orthonormal.1 k]
      · intro i _ hik
        simp [(sortedBasis hA).orthonormal.2 hik]
      · intro hk; exact (hk (Finset.mem_univ k)).elim
    · refine le_csInf ?_ ?_
      · refine ⟨sortedEigenvalues hA k, sortedBasis hA k,
          Submodule.subset_span ⟨k, Set.mem_ofPred_eq.mpr le_rfl, rfl⟩,
          (sortedBasis hA).orthonormal.1 k, ?_⟩
        rw [rayleigh_eq_sum hA, Finset.sum_eq_single k]
        · simp [(sortedBasis hA).orthonormal.1 k]
        · intro i _ hik
          simp [(sortedBasis hA).orthonormal.2 hik]
        · intro hk; exact (hk (Finset.mem_univ k)).elim
      · rintro _ ⟨x, hx, hnorm, rfl⟩
        exact ge_rayleigh_of_mem_span_ge hA k hx hnorm
  have hmem : sortedEigenvalues hA k ∈
      {m : ℝ | ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Module.finrank 𝕜 W = n - k.1 ∧
        m = sInf {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ rayleigh A x = r}} :=
    ⟨Wk, hWk_dim, hWk_inf.symm⟩
  have hub : ∀ m ∈ {m : ℝ | ∃ W : Submodule 𝕜 (EuclideanSpace 𝕜 (Fin n)),
        Module.finrank 𝕜 W = n - k.1 ∧
        m = sInf {r : ℝ | ∃ x ∈ W, ‖x‖ = 1 ∧ rayleigh A x = r}},
      m ≤ sortedEigenvalues hA k := by
    rintro _ ⟨W, hW, rfl⟩
    obtain ⟨x, hxW, hnorm, hle⟩ := courant_fischer_exists_le hA k hW.ge
    exact (csInf_le (rayleigh_bddBelow hA W) ⟨x, hxW, hnorm, rfl⟩).trans hle
  exact le_antisymm (le_csSup ⟨_, hub⟩ hmem) (csSup_le ⟨_, hmem⟩ hub)

/-- **Weyl's eigenvalue monotonicity theorem** (corollary of Courant–Fischer):
If `A, B` are Hermitian matrices with `rayleigh A x ≤ rayleigh B x` for all `x`, then
`sortedEigenvalues hA k ≤ sortedEigenvalues hB k` for every `k : Fin n`. -/
theorem weyl_monotonicity {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {A B : Matrix (Fin n) (Fin n) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hAB : ∀ x : EuclideanSpace 𝕜 (Fin n), rayleigh A x ≤ rayleigh B x) (k : Fin n) :
    sortedEigenvalues hA k ≤ sortedEigenvalues hB k := by
  set Uk := Submodule.span 𝕜 ((sortedBasis hB) '' {j : Fin n | j ≤ k})
  have hUk_dim : Module.finrank 𝕜 Uk = k.1 + 1 := finrank_span_le hB k
  obtain ⟨x, hxU, hnorm, hge⟩ := courant_fischer_exists_ge hA k hUk_dim.ge
  exact hge.trans ((hAB x).trans (rayleigh_le_of_mem_span_le hB k hxU hnorm))

end

end MinMaxTheorem
