module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fin.Rev

/-!
# Crooks Fluctuation Theorem (Xerj Math Q5187911)

This file formalizes Crooks's (1999) fluctuation theorem in discrete-time finite-state
nonequilibrium statistical mechanics, together with the Jarzynski equality and the
second law of thermodynamics:

1. **Path-level Crooks identity (`crooks_path_mul`, `crooks_path_div`)**:
   `pathProbF γ = Real.exp (β * (workF γ - freeEnergyDiff)) * pathProbR (revPath γ)`
   and `pathProbF γ / pathProbR (revPath γ) = Real.exp (β * (workF γ - freeEnergyDiff))`.
2. **Work-distribution Crooks fluctuation theorem (`crooks_work_mul`, `crooks_work_div`)**:
   `workProbF w = Real.exp (β * (w - freeEnergyDiff)) * workProbR (-w)`
   and `workProbF w / workProbR (-w) = Real.exp (β * (w - freeEnergyDiff))`.
3. **Jarzynski equality (`jarzynski_equality`)**:
   `∑ γ, pathProbF γ * Real.exp (-β * workF γ) = Real.exp (-β * freeEnergyDiff)`.
4. **Second law of thermodynamics (`second_law_inequality`)**:
   `freeEnergyDiff ≤ ∑ γ, pathProbF γ * workF γ`.
-/

open Finset

public section

namespace CrooksFluctuation

variable {S : Type*} [Fintype S]

/-- Partition function `Z(H) = ∑ x : S, exp (-β * H x)`. -/
noncomputable def partitionFn (β : ℝ) (H : S → ℝ) : ℝ :=
  ∑ x : S, Real.exp (-β * H x)

lemma partitionFn_pos [Nonempty S] (β : ℝ) (H : S → ℝ) : 0 < partitionFn β H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Equilibrium Boltzmann distribution `π(x) = exp (-β * H x) / Z(H)`. -/
noncomputable def boltzmann (β : ℝ) (H : S → ℝ) (x : S) : ℝ :=
  Real.exp (-β * H x) / partitionFn β H

lemma boltzmann_nonneg [Nonempty S] (β : ℝ) (H : S → ℝ) (x : S) :
    0 ≤ boltzmann β H x :=
  div_nonneg (Real.exp_pos _).le (partitionFn_pos β H).le

lemma sum_boltzmann [Nonempty S] (β : ℝ) (H : S → ℝ) :
    ∑ x : S, boltzmann β H x = 1 := by
  unfold boltzmann
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul]
  exact mul_inv_cancel₀ (partitionFn_pos β H).ne'

/-- Helmholtz free energy difference `ΔF = -β⁻¹ * log (Z_N / Z_0)`. -/
noncomputable def freeEnergyDiff {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ) : ℝ :=
  -β⁻¹ * Real.log (partitionFn β (H (Fin.last N)) / partitionFn β (H 0))

lemma exp_neg_beta_freeEnergyDiff [Nonempty S] {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    (H : Fin (N + 1) → S → ℝ) :
    Real.exp (-β * freeEnergyDiff β H) =
      partitionFn β (H (Fin.last N)) / partitionFn β (H 0) := by
  unfold freeEnergyDiff
  have harg : -β * (-β⁻¹ * Real.log (partitionFn β (H (Fin.last N)) / partitionFn β (H 0))) =
      Real.log (partitionFn β (H (Fin.last N)) / partitionFn β (H 0)) := by
    field_simp [hβ]
  rw [harg]
  exact Real.exp_log (div_pos (partitionFn_pos β _) (partitionFn_pos β _))

/-- Microscopic reversibility (detailed balance) of transition kernel `P` with respect to `H`:
`exp (-β * H x) * P x y = exp (-β * H y) * P y x`. -/
def DetailedBalance (β : ℝ) (H : S → ℝ) (P : S → S → ℝ) : Prop :=
  ∀ x y : S, Real.exp (-β * H x) * P x y = Real.exp (-β * H y) * P y x

/-- Row-stochasticity of a transition kernel `P`. -/
def IsStochastic (P : S → S → ℝ) : Prop :=
  (∀ x y : S, 0 ≤ P x y) ∧ (∀ x : S, ∑ y : S, P x y = 1)

/-- Time reversal of a discrete trajectory `γ : Fin (N + 1) → S`. -/
def revPath {N : ℕ} (γ : Fin (N + 1) → S) : Fin (N + 1) → S :=
  fun k => γ k.rev

omit [Fintype S] in
lemma revPath_involutive {N : ℕ} : Function.Involutive (@revPath S N) := by
  intro γ
  ext k
  simp [revPath]

/-- Time-reversal equivalence on trajectories `Fin (N + 1) → S`. -/
def revPathEquiv (S : Type*) (N : ℕ) : (Fin (N + 1) → S) ≃ (Fin (N + 1) → S) where
  toFun := revPath
  invFun := revPath
  left_inv := fun γ => by ext k; simp [revPath]
  right_inv := fun γ => by ext k; simp [revPath]

/-- Forward path probability:
`P_F(γ) = π_0(γ 0) * ∏_{t : Fin N} P t (γ t.castSucc) (γ t.succ)`. -/
noncomputable def pathProbF {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    (P : Fin N → S → S → ℝ) (γ : Fin (N + 1) → S) : ℝ :=
  boltzmann β (H 0) (γ 0) * ∏ t : Fin N, P t (γ t.castSucc) (γ t.succ)

/-- Reverse path probability for a reverse trajectory `γ'`:
starts in equilibrium `π_N(γ' 0)` and steps with kernels `P (N - 1 - s)` from `γ' s` to `γ' (s+1)`. -/
noncomputable def pathProbR {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    (P : Fin N → S → S → ℝ) (γ' : Fin (N + 1) → S) : ℝ :=
  boltzmann β (H (Fin.last N)) (γ' 0) * ∏ s : Fin N, P s.rev (γ' s.castSucc) (γ' s.succ)

/-- Work performed along a forward trajectory `γ`:
`W_F(γ) = ∑_{t : Fin N} (H (t+1) (γ t) - H t (γ t))`. -/
def workF {N : ℕ} (H : Fin (N + 1) → S → ℝ) (γ : Fin (N + 1) → S) : ℝ :=
  ∑ t : Fin N, (H t.succ (γ t.castSucc) - H t.castSucc (γ t.castSucc))

/-- Work performed along a reverse trajectory `γ'`:
`W_R(γ') = ∑_{s : Fin N} (H s.rev.castSucc (γ' s.succ) - H s.rev.succ (γ' s.succ))`. -/
def workR {N : ℕ} (H : Fin (N + 1) → S → ℝ) (γ' : Fin (N + 1) → S) : ℝ :=
  ∑ s : Fin N, (H s.rev.castSucc (γ' s.succ) - H s.rev.succ (γ' s.succ))

private lemma rev_castSucc_eq_succ_rev {N : ℕ} (s : Fin N) :
    (s.castSucc : Fin (N + 1)).rev = s.rev.succ := by
  ext; simp [Fin.rev]; omega

private lemma rev_succ_eq_castSucc_rev {N : ℕ} (s : Fin N) :
    (s.succ : Fin (N + 1)).rev = s.rev.castSucc := by
  ext; simp [Fin.rev]

omit [Fintype S] in
lemma workR_revPath {N : ℕ} (H : Fin (N + 1) → S → ℝ) (γ : Fin (N + 1) → S) :
    workR H (revPath γ) = -workF H γ := by
  unfold workR workF revPath
  rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [Fin.revPerm_apply, rev_succ_eq_castSucc_rev, Fin.rev_rev]
  ring

lemma pathProbR_revPath {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    (P : Fin N → S → S → ℝ) (γ : Fin (N + 1) → S) :
    pathProbR β H P (revPath γ) =
      boltzmann β (H (Fin.last N)) (γ (Fin.last N)) *
        ∏ t : Fin N, P t (γ t.succ) (γ t.castSucc) := by
  unfold pathProbR revPath
  rw [Fin.rev_zero]
  congr 1
  rw [← Equiv.prod_comp Fin.revPerm]
  refine Finset.prod_congr rfl fun s _ => ?_
  simp only [Fin.revPerm_apply, rev_castSucc_eq_succ_rev, rev_succ_eq_castSucc_rev, Fin.rev_rev]

omit [Fintype S] in
/-- Telescoping energy identity:
`H 0 (γ 0) + ∑ t, (H (t+1) (γ (t+1)) - H (t+1) (γ t)) = H N (γ N) - workF H γ`. -/
private lemma telescoping_energy {N : ℕ} (H : Fin (N + 1) → S → ℝ) (γ : Fin (N + 1) → S) :
    H 0 (γ 0) + ∑ t : Fin N, (H t.succ (γ t.succ) - H t.succ (γ t.castSucc)) =
      H (Fin.last N) (γ (Fin.last N)) - workF H γ := by
  unfold workF
  have hsum :
      (∑ t : Fin N, (H t.succ (γ t.succ) - H t.succ (γ t.castSucc))) +
      (∑ t : Fin N, (H t.succ (γ t.castSucc) - H t.castSucc (γ t.castSucc))) =
      ∑ t : Fin N, (H t.succ (γ t.succ) - H t.castSucc (γ t.castSucc)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => by ring
  have htele :
      ∑ t : Fin N, (H t.succ (γ t.succ) - H t.castSucc (γ t.castSucc)) =
      H (Fin.last N) (γ (Fin.last N)) - H 0 (γ 0) := by
    clear hsum
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Fin.sum_univ_castSucc]
      have hM := ih (fun k => H k.castSucc) (fun k => γ k.castSucc)
      have hcast : ∀ t : Fin M,
          H t.castSucc.succ (γ t.castSucc.succ) - H t.castSucc.castSucc (γ t.castSucc.castSucc) =
          H t.succ.castSucc (γ t.succ.castSucc) - H t.castSucc.castSucc (γ t.castSucc.castSucc) :=
        fun _ => rfl
      simp_rw [hcast]
      rw [hM]
      simp only [Fin.castSucc_zero, Fin.succ_last]
      ring
  linarith

/-! ### 1. Path-level Crooks fluctuation theorem -/

/-- **Path-level Crooks identity (multiplicative form)**:
`P_F(γ) = exp (β * (W_F(γ) - ΔF)) * P_R(γ̃)`. -/
theorem crooks_path_mul [Nonempty S] {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : Fin (N + 1) → S → ℝ} {P : Fin N → S → S → ℝ}
    (hdb : ∀ t : Fin N, DetailedBalance β (H t.succ) (P t))
    (γ : Fin (N + 1) → S) :
    pathProbF β H P γ =
      Real.exp (β * (workF H γ - freeEnergyDiff β H)) * pathProbR β H P (revPath γ) := by
  have hstep : ∀ t : Fin N,
      P t (γ t.castSucc) (γ t.succ) =
        Real.exp (-β * (H t.succ (γ t.succ) - H t.succ (γ t.castSucc))) *
          P t (γ t.succ) (γ t.castSucc) := by
    intro t
    have h1 := hdb t (γ t.castSucc) (γ t.succ)
    have hpos : Real.exp (-β * H t.succ (γ t.castSucc)) ≠ 0 := (Real.exp_pos _).ne'
    apply mul_left_cancel₀ hpos
    rw [h1, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [pathProbR_revPath]
  unfold pathProbF boltzmann
  simp_rw [hstep]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  have htele := telescoping_energy H γ
  have hZ0 : partitionFn β (H 0) ≠ 0 := (partitionFn_pos β _).ne'
  have hZN : partitionFn β (H (Fin.last N)) ≠ 0 := (partitionFn_pos β _).ne'
  have hexp_dF := exp_neg_beta_freeEnergyDiff hβ H
  have hexp_split :
      Real.exp (β * (workF H γ - freeEnergyDiff β H)) =
        Real.exp (β * workF H γ) * (partitionFn β (H (Fin.last N)) / partitionFn β (H 0)) := by
    rw [← hexp_dF, ← Real.exp_add]
    congr 1; ring
  rw [hexp_split]
  have hexp_comb :
      Real.exp (-β * H 0 (γ 0)) *
        Real.exp (∑ t : Fin N, -β * (H t.succ (γ t.succ) - H t.succ (γ t.castSucc))) =
      Real.exp (β * workF H γ) * Real.exp (-β * H (Fin.last N) (γ (Fin.last N))) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Finset.mul_sum]
    congr 1
    have hmul := congr_arg (fun u => -β * u) htele
    linarith
  calc (Real.exp (-β * H 0 (γ 0)) / partitionFn β (H 0)) *
        (Real.exp (∑ t : Fin N, -β * (H t.succ (γ t.succ) - H t.succ (γ t.castSucc))) *
          ∏ t : Fin N, P t (γ t.succ) (γ t.castSucc))
      = (Real.exp (-β * H 0 (γ 0)) *
          Real.exp (∑ t : Fin N, -β * (H t.succ (γ t.succ) - H t.succ (γ t.castSucc)))) /
          partitionFn β (H 0) * ∏ t : Fin N, P t (γ t.succ) (γ t.castSucc) := by ring
    _ = (Real.exp (β * workF H γ) * Real.exp (-β * H (Fin.last N) (γ (Fin.last N)))) /
          partitionFn β (H 0) * ∏ t : Fin N, P t (γ t.succ) (γ t.castSucc) := by rw [hexp_comb]
    _ = Real.exp (β * workF H γ) * (partitionFn β (H (Fin.last N)) / partitionFn β (H 0)) *
        (Real.exp (-β * H (Fin.last N) (γ (Fin.last N))) / partitionFn β (H (Fin.last N)) *
          ∏ t : Fin N, P t (γ t.succ) (γ t.castSucc)) := by
        field_simp [hZ0, hZN]

/-- **Path-level Crooks identity (ratio form)**:
`P_F(γ) / P_R(γ̃) = exp (β * (W_F(γ) - ΔF))` whenever `P_R(γ̃) ≠ 0`. -/
theorem crooks_path_div [Nonempty S] {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : Fin (N + 1) → S → ℝ} {P : Fin N → S → S → ℝ}
    (hdb : ∀ t : Fin N, DetailedBalance β (H t.succ) (P t))
    {γ : Fin (N + 1) → S} (hR : pathProbR β H P (revPath γ) ≠ 0) :
    pathProbF β H P γ / pathProbR β H P (revPath γ) =
      Real.exp (β * (workF H γ - freeEnergyDiff β H)) := by
  rw [crooks_path_mul hβ hdb γ, mul_div_cancel_right₀ _ hR]

/-! ### 2. Work-distribution Crooks fluctuation theorem -/

/-- Forward work probability `P_F(W = w)`. -/
noncomputable def workProbF {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    (P : Fin N → S → S → ℝ) (w : ℝ) : ℝ :=
  ∑ γ : Fin (N + 1) → S, if workF H γ = w then pathProbF β H P γ else 0

/-- Reverse work probability `P_R(W = w)`. -/
noncomputable def workProbR {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    (P : Fin N → S → S → ℝ) (w : ℝ) : ℝ :=
  ∑ γ' : Fin (N + 1) → S, if workR H γ' = w then pathProbR β H P γ' else 0

/-- **Crooks fluctuation theorem (work distribution, multiplicative form)**:
`P_F(W = w) = exp (β * (w - ΔF)) * P_R(W = -w)`. -/
theorem crooks_work_mul [Nonempty S] {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : Fin (N + 1) → S → ℝ} {P : Fin N → S → S → ℝ}
    (hdb : ∀ t : Fin N, DetailedBalance β (H t.succ) (P t))
    (w : ℝ) :
    workProbF β H P w =
      Real.exp (β * (w - freeEnergyDiff β H)) * workProbR β H P (-w) := by
  unfold workProbF workProbR
  rw [Finset.mul_sum]
  symm
  rw [← Equiv.sum_comp (revPathEquiv S N)]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [revPathEquiv, Equiv.coe_fn_mk, workR_revPath, neg_inj]
  by_cases hw : workF H γ = w
  · simp only [hw, ite_true]
    rw [crooks_path_mul hβ hdb γ, hw]
  · simp [hw]

/-- **Crooks fluctuation theorem (work distribution, ratio form)**:
`P_F(W = w) / P_R(W = -w) = exp (β * (w - ΔF))` whenever `P_R(W = -w) ≠ 0`. -/
theorem crooks_work_div [Nonempty S] {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : Fin (N + 1) → S → ℝ} {P : Fin N → S → S → ℝ}
    (hdb : ∀ t : Fin N, DetailedBalance β (H t.succ) (P t))
    {w : ℝ} (hR : workProbR β H P (-w) ≠ 0) :
    workProbF β H P w / workProbR β H P (-w) =
      Real.exp (β * (w - freeEnergyDiff β H)) := by
  rw [crooks_work_mul hβ hdb w, mul_div_cancel_right₀ _ hR]

/-! ### 3. Normalization, Jarzynski equality, and Second Law of Thermodynamics -/

/-- Normalization of a general Markov chain path distribution on `Fin (N + 1) → S`. -/
private lemma sum_markov_path {N : ℕ} (μ : S → ℝ) (hμ : ∑ x : S, μ x = 1)
    (Q : Fin N → S → S → ℝ) (hQ : ∀ t : Fin N, ∀ x : S, ∑ y : S, Q t x y = 1) :
    ∑ γ : Fin (N + 1) → S, (μ (γ 0) * ∏ t : Fin N, Q t (γ t.castSucc) (γ t.succ)) = 1 := by
  induction N with
  | zero =>
    have heq : (∑ γ : Fin 1 → S, μ (γ 0) * ∏ t : Fin 0, Q t (γ t.castSucc) (γ t.succ)) =
        ∑ x : S, μ x := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
      exact Equiv.sum_comp (Equiv.funUnique (Fin 1) S) μ
    rw [heq, hμ]
  | succ M ih =>
    -- Split `γ : Fin (M + 2) → S` into `(γ_init : Fin (M + 1) → S, y : S)` via `Fin.snoc`
    let e : ((Fin (M + 1) → S) × S) ≃ (Fin (M + 2) → S) :=
      { toFun := fun p => Fin.snoc (α := fun _ => S) p.1 p.2
        invFun := fun γ => (Fin.init γ, γ (Fin.last (M + 1)))
        left_inv := fun ⟨g, y⟩ => by
          ext k
          · simp [Fin.init, Fin.snoc_castSucc]
          · simp
        right_inv := fun γ => Fin.snoc_init_self γ }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hterm : ∀ (g : Fin (M + 1) → S) (y : S),
        μ (e (g, y) 0) * ∏ t : Fin (M + 1), Q t (e (g, y) t.castSucc) (e (g, y) t.succ) =
        (μ (g 0) * ∏ t : Fin M, Q t.castSucc (g t.castSucc) (g t.succ)) *
          Q (Fin.last M) (g (Fin.last M)) y := by
      intro g y
      rw [Fin.prod_univ_castSucc]
      have h0 : e (g, y) 0 = g 0 := by
        show Fin.snoc (α := fun _ => S) g y (0 : Fin (M + 2)) = g 0
        rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      have hlast1 : e (g, y) (Fin.last M).castSucc = g (Fin.last M) :=
        Fin.snoc_castSucc (α := fun _ => S) y g (Fin.last M)
      have hlast2 : e (g, y) (Fin.last M).succ = y := by
        show Fin.snoc (α := fun _ => S) g y (Fin.last (M + 1)) = y
        exact Fin.snoc_last (α := fun _ => S) y g
      have hprod : ∏ t : Fin M, Q t.castSucc (e (g, y) t.castSucc.castSucc) (e (g, y) t.castSucc.succ) =
          ∏ t : Fin M, Q t.castSucc (g t.castSucc) (g t.succ) := by
        refine Finset.prod_congr rfl fun t _ => ?_
        have h1 : e (g, y) t.castSucc.castSucc = g t.castSucc :=
          Fin.snoc_castSucc (α := fun _ => S) y g t.castSucc
        have h2 : e (g, y) t.castSucc.succ = g t.succ := by
          have : (t.castSucc.succ : Fin (M + 2)) = t.succ.castSucc := rfl
          rw [this]
          exact Fin.snoc_castSucc (α := fun _ => S) y g t.succ
        rw [h1, h2]
      rw [h0, hlast1, hlast2, hprod]
      ring
    simp_rw [hterm, ← Finset.mul_sum, hQ (Fin.last M), mul_one]
    exact ih (fun t => Q t.castSucc) (fun t => hQ t.castSucc)

lemma sum_pathProbF [Nonempty S] {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    {P : Fin N → S → S → ℝ} (hst : ∀ t : Fin N, IsStochastic (P t)) :
    ∑ γ : Fin (N + 1) → S, pathProbF β H P γ = 1 :=
  sum_markov_path (boltzmann β (H 0)) (sum_boltzmann β (H 0)) P (fun t => (hst t).2)

lemma sum_pathProbR [Nonempty S] {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    {P : Fin N → S → S → ℝ} (hst : ∀ t : Fin N, IsStochastic (P t)) :
    ∑ γ' : Fin (N + 1) → S, pathProbR β H P γ' = 1 :=
  sum_markov_path (boltzmann β (H (Fin.last N))) (sum_boltzmann β (H (Fin.last N)))
    (fun s => P s.rev) (fun s => (hst s.rev).2)

lemma pathProbF_nonneg [Nonempty S] {N : ℕ} (β : ℝ) (H : Fin (N + 1) → S → ℝ)
    {P : Fin N → S → S → ℝ} (hst : ∀ t : Fin N, IsStochastic (P t))
    (γ : Fin (N + 1) → S) :
    0 ≤ pathProbF β H P γ :=
  mul_nonneg (boltzmann_nonneg β _ _) (Finset.prod_nonneg fun t _ => (hst t).1 _ _)

/-- **Jarzynski equality (1997)** (corollary of Crooks fluctuation theorem):
`E_F[exp (-β * W)] = exp (-β * ΔF)`. -/
theorem jarzynski_equality [Nonempty S] {N : ℕ} {β : ℝ} (hβ : β ≠ 0)
    {H : Fin (N + 1) → S → ℝ} {P : Fin N → S → S → ℝ}
    (hdb : ∀ t : Fin N, DetailedBalance β (H t.succ) (P t))
    (hst : ∀ t : Fin N, IsStochastic (P t)) :
    ∑ γ : Fin (N + 1) → S, pathProbF β H P γ * Real.exp (-β * workF H γ) =
      Real.exp (-β * freeEnergyDiff β H) := by
  have hterm : ∀ γ : Fin (N + 1) → S,
      pathProbF β H P γ * Real.exp (-β * workF H γ) =
        Real.exp (-β * freeEnergyDiff β H) * pathProbR β H P (revPath γ) := by
    intro γ
    rw [crooks_path_mul hβ hdb γ]
    have hexp : Real.exp (β * (workF H γ - freeEnergyDiff β H)) * Real.exp (-β * workF H γ) =
        Real.exp (-β * freeEnergyDiff β H) := by
      rw [← Real.exp_add]
      congr 1; ring
    calc Real.exp (β * (workF H γ - freeEnergyDiff β H)) * pathProbR β H P (revPath γ) *
            Real.exp (-β * workF H γ)
        = (Real.exp (β * (workF H γ - freeEnergyDiff β H)) * Real.exp (-β * workF H γ)) *
            pathProbR β H P (revPath γ) := by ring
      _ = Real.exp (-β * freeEnergyDiff β H) * pathProbR β H P (revPath γ) := by rw [hexp]
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum : ∑ γ : Fin (N + 1) → S, pathProbR β H P (revPath γ) = 1 := by
    rw [show (∑ γ : Fin (N + 1) → S, pathProbR β H P (revPath γ)) =
        ∑ γ' : Fin (N + 1) → S, pathProbR β H P γ' from
      Equiv.sum_comp (revPathEquiv S N) (pathProbR β H P)]
    exact sum_pathProbR β H hst
  rw [hsum, mul_one]

/-- **Second law of thermodynamics** (corollary of Jarzynski equality via `1 + u ≤ exp u`):
the expected forward work is at least the free energy difference, `ΔF ≤ E_F[W]`. -/
theorem second_law_inequality [Nonempty S] {N : ℕ} {β : ℝ} (hβ : 0 < β)
    {H : Fin (N + 1) → S → ℝ} {P : Fin N → S → S → ℝ}
    (hdb : ∀ t : Fin N, DetailedBalance β (H t.succ) (P t))
    (hst : ∀ t : Fin N, IsStochastic (P t)) :
    freeEnergyDiff β H ≤ ∑ γ : Fin (N + 1) → S, pathProbF β H P γ * workF H γ := by
  have hineq : ∀ γ : Fin (N + 1) → S,
      pathProbF β H P γ * (1 - β * (workF H γ - freeEnergyDiff β H)) ≤
        pathProbF β H P γ * Real.exp (-β * (workF H γ - freeEnergyDiff β H)) := by
    intro γ
    refine mul_le_mul_of_nonneg_left ?_ (pathProbF_nonneg β H hst γ)
    have h := Real.add_one_le_exp (-β * (workF H γ - freeEnergyDiff β H))
    linarith
  have hsum_le := Finset.sum_le_sum fun γ (_ : γ ∈ Finset.univ) => hineq γ
  have hF1 := sum_pathProbF β H hst
  have hJ := jarzynski_equality hβ.ne' hdb hst
  have hlhs :
      ∑ γ : Fin (N + 1) → S, pathProbF β H P γ * (1 - β * (workF H γ - freeEnergyDiff β H)) =
        1 - β * ((∑ γ : Fin (N + 1) → S, pathProbF β H P γ * workF H γ) - freeEnergyDiff β H) := by
    have h1 : ∀ γ : Fin (N + 1) → S,
        pathProbF β H P γ * (1 - β * (workF H γ - freeEnergyDiff β H)) =
          pathProbF β H P γ - β * (pathProbF β H P γ * workF H γ) +
            (β * freeEnergyDiff β H) * pathProbF β H P γ := fun _ => by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hF1]
    ring
  have hrhs :
      ∑ γ : Fin (N + 1) → S, pathProbF β H P γ * Real.exp (-β * (workF H γ - freeEnergyDiff β H)) =
        1 := by
    have h1 : ∀ γ : Fin (N + 1) → S,
        pathProbF β H P γ * Real.exp (-β * (workF H γ - freeEnergyDiff β H)) =
          Real.exp (β * freeEnergyDiff β H) * (pathProbF β H P γ * Real.exp (-β * workF H γ)) := by
      intro γ
      have hexp : Real.exp (-β * (workF H γ - freeEnergyDiff β H)) =
          Real.exp (β * freeEnergyDiff β H) * Real.exp (-β * workF H γ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    simp_rw [h1, ← Finset.mul_sum, hJ, ← Real.exp_add]
    simp
  rw [hlhs, hrhs] at hsum_le
  nlinarith

end CrooksFluctuation

end
