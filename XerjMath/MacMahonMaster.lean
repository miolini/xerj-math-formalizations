/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# MacMahon Master Theorem

This file formalizes MacMahon's Master Theorem for an `n × n` matrix `A` over a
commutative ring `R`.

## Main Definitions

* `MacMahonMaster.coeffG`: `G(A, k)` is the coefficient of `∏ i, X_i^{k_i}` in
  `∏ i, (∑ j, A i j * X_j)^{k_i}`.
* `MacMahonMaster.masterSeries`: the multivariate formal power series `∑ k, G(A, k) X^k`.
* `MacMahonMaster.detFactor`: `det (1 - diagonal X * A)`.

## Main Results

* `MacMahonMaster.detFactor_mul_masterSeries`: `detFactor A * masterSeries A = 1`.
* `MacMahonMaster.macmahon_master`: `MvPowerSeries.coeff e (detFactor A)⁻¹ = coeffG A e`.
-/

@[expose] public section

namespace MacMahonMaster

open MvPowerSeries

section Defs

variable {n : ℕ} {R : Type*} [CommRing R]

/-- `coeffG A k` is the coefficient of `∏ i, X_i^{k_i}` in `∏ i, (∑ j, A i j * X_j)^{k_i}`. -/
noncomputable def coeffG (A : Matrix (Fin n) (Fin n) R) (k : Fin n → ℕ) : R :=
  MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
    (∏ i : Fin n, (∑ j : Fin n, MvPowerSeries.C (A i j) * MvPowerSeries.X j) ^ k i)

/-- The generating series `∑ k, coeffG A k • X^k` in `MvPowerSeries (Fin n) R`. -/
noncomputable def masterSeries (A : Matrix (Fin n) (Fin n) R) : MvPowerSeries (Fin n) R :=
  fun e => coeffG A (fun i => e i)

@[simp]
lemma coeff_masterSeries (A : Matrix (Fin n) (Fin n) R) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (masterSeries A) = coeffG A (fun i => e i) :=
  rfl

/-- The determinant factor `det (1 - diagonal X * A)` in `MvPowerSeries (Fin n) R`. -/
noncomputable def detFactor (A : Matrix (Fin n) (Fin n) R) : MvPowerSeries (Fin n) R :=
  Matrix.det (1 - Matrix.diagonal MvPowerSeries.X * A.map MvPowerSeries.C)

end Defs

section Proofs

variable {n : ℕ} {R : Type*} [CommRing R]

private lemma prod_add_eq_sum_powerset {α : Type*} [CommRing α] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → α) :
    ∏ i ∈ s, (f i + g i) =
      ∑ t ∈ s.powerset, (∏ i ∈ t, f i) * (∏ i ∈ s \ t, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.powerset_insert]
    rw [Finset.sum_union]
    · rw [Finset.sum_image (fun x hx y hy h => by
        have hx' : a ∉ x := fun hmem => has (Finset.mem_powerset.mp hx hmem)
        have hy' : a ∉ y := fun hmem => has (Finset.mem_powerset.mp hy hmem)
        ext z
        by_cases hz : z = a
        · subst hz; simp [hx', hy']
        · have hmem := Finset.ext_iff.mp h z
          simpa [Finset.mem_insert, hz] using hmem)]
      rw [add_mul, Finset.mul_sum, Finset.mul_sum, add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun hmem => has (Finset.mem_powerset.mp ht hmem)
        have hdiff : insert a s \ t = insert a (s \ t) := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl fun h => Or.inr ⟨h, h2⟩,
            fun h => h.elim (fun h => ⟨Or.inl h, h ▸ hat⟩) fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
        rw [hdiff, Finset.prod_insert (fun h => has (Finset.mem_sdiff.mp h).1)]
        ring
      · refine Finset.sum_congr rfl fun t ht => ?_
        have hat : a ∉ t := fun hmem => has (Finset.mem_powerset.mp ht hmem)
        have hdiff2 : insert a s \ insert a t = s \ t := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun h => False.elim (h2 (Or.inl h))) id,
              fun h => h2 (Or.inr h)⟩,
            fun ⟨h1, h2⟩ => ⟨Or.inr h1, fun h => h.elim (fun h => has (h ▸ h1)) h2⟩⟩
        rw [Finset.prod_insert hat, hdiff2]
        ring
    · rw [Finset.disjoint_left]
      intro t ht hmem
      rw [Finset.mem_image] at hmem
      rcases hmem with ⟨u, _, rfl⟩
      exact has (Finset.mem_powerset.mp ht (Finset.mem_insert_self a u))

private lemma det_diag_sub_diag_mul {α : Type*} [CommRing α] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d x : ι → α) (A : Matrix ι ι α) :
    Matrix.det (Matrix.diagonal d - Matrix.diagonal x * A) =
      ∑ S : Finset ι, (-1 : α) ^ S.card *
        Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1)) *
        (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i) := by
  rw [Matrix.det_apply']
  -- Expand each σ via its fixed/moved set? Better: expand product of (if i = σ i then d i else 0) + (- x i * A i (σ i))
  have hterm : ∀ σ : Equiv.Perm ι,
      ∏ i : ι, (Matrix.diagonal d - Matrix.diagonal x * A) (σ i) i =
        ∑ S ∈ Finset.univ.powerset,
          (∏ i ∈ S, (-x (σ i) * A (σ i) i)) *
            (∏ i ∈ Finset.univ \ S, if σ i = i then d i else 0) := by
    intro σ
    have h_eq : ∀ i : ι, (Matrix.diagonal d - Matrix.diagonal x * A) (σ i) i =
        (-x (σ i) * A (σ i) i) + (if σ i = i then d i else 0) := by
      intro i
      simp only [Matrix.sub_apply, Matrix.diagonal_apply, Matrix.diagonal_mul]
      split_ifs with h
      · rw [h]; ring
      · ring
    simp_rw [h_eq]
    exact prod_add_eq_sum_powerset Finset.univ (fun i => -x (σ i) * A (σ i) i)
      (fun i => if σ i = i then d i else 0)
  have h1 : ∀ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : α) *
          ∏ i : ι, (Matrix.diagonal d - Matrix.diagonal x * A) (σ i) i =
        ∑ S ∈ Finset.univ.powerset, ((Equiv.Perm.sign σ : ℤ) : α) *
          ((∏ i ∈ S, (-x (σ i) * A (σ i) i)) *
            (∏ i ∈ Finset.univ \ S, if σ i = i then d i else 0)) := fun σ => by
    rw [hterm σ, Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  -- Only σ fixing all i ∉ S contribute
  have h_fix : ∀ σ : Equiv.Perm ι,
      ((Equiv.Perm.sign σ : ℤ) : α) *
        ((∏ i ∈ S, (-x (σ i) * A (σ i) i)) *
          (∏ i ∈ Finset.univ \ S, if σ i = i then d i else 0)) =
      if (∀ i ∉ S, σ i = i) then
        (-1 : α) ^ S.card * ((Equiv.Perm.sign σ : ℤ) : α) *
          (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i)
      else 0 := by
    intro σ
    by_cases hfix : ∀ i ∉ S, σ i = i
    · have h1_ite : (if ∀ i ∉ S, σ i = i then
          (-1 : α) ^ S.card * ((Equiv.Perm.sign σ : ℤ) : α) *
            (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i)
          else 0) =
          (-1 : α) ^ S.card * ((Equiv.Perm.sign σ : ℤ) : α) *
            (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i) := by
        split_ifs
        rfl
      rw [h1_ite]
      have hprod_d : ∏ i ∈ Finset.univ \ S, (if σ i = i then d i else 0) =
          ∏ i ∈ Finset.univ \ S, d i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [hfix i (Finset.mem_sdiff.mp hi).2]
      have hprod_x : ∏ i ∈ S, (-x (σ i) * A (σ i) i) =
          (-1 : α) ^ S.card * (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) := by
        have hperm : ∏ i ∈ S, x (σ i) = ∏ i ∈ S, x i := by
          refine Finset.prod_bij (fun i _ => σ i) ?_ ?_ ?_ ?_
          · intro i hi
            by_contra hnot
            have h1 : σ (σ i) = σ i := hfix (σ i) hnot
            rw [σ.injective h1] at hnot
            exact hnot hi
          · intro a _ b _ hab; exact σ.injective hab
          · intro j hj
            refine ⟨σ.symm j, ?_, by simp⟩
            by_contra hnot
            have h1 : σ (σ.symm j) = σ.symm j := hfix (σ.symm j) hnot
            rw [σ.apply_symm_apply] at h1
            exact hnot (h1 ▸ hj)
          · intro i _; rfl
        calc ∏ i ∈ S, (-x (σ i) * A (σ i) i)
            = ∏ i ∈ S, ((-1 : α) * A (σ i) i * x (σ i)) := by
              refine Finset.prod_congr rfl fun i _ => by ring
          _ = (∏ _i ∈ S, (-1 : α)) * (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x (σ i)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          _ = (-1 : α) ^ S.card * (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) := by
              rw [Finset.prod_const, hperm]
      rw [hprod_d, hprod_x]
      ring
    · have h0_ite : (if ∀ i ∉ S, σ i = i then
          (-1 : α) ^ S.card * ((Equiv.Perm.sign σ : ℤ) : α) *
            (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i)
          else 0) = 0 := by simp [hfix]
      rw [h0_ite]
      push Not at hfix
      obtain ⟨i₀, hi₀, hne⟩ := hfix
      have h0 : ∏ i ∈ Finset.univ \ S, (if σ i = i then d i else 0) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩) ?_
        simp [hne]
      rw [h0, mul_zero, mul_zero]
  simp_rw [h_fix]
  -- Sum over σ fixing Sᶜ is Equiv.Perm S
  let e : Equiv.Perm S ≃ {σ : Equiv.Perm ι // ∀ i ∉ S, σ i = i} :=
    { toFun := fun τ =>
        ⟨{ toFun := fun i => if hi : i ∈ S then (τ ⟨i, hi⟩).1 else i
           invFun := fun i => if hi : i ∈ S then (τ.symm ⟨i, hi⟩).1 else i
           left_inv := fun i => by
             by_cases hi : i ∈ S
             · simp [hi]
             · simp [hi]
           right_inv := fun i => by
             by_cases hi : i ∈ S
             · simp [hi]
             · simp [hi] },
         fun i hi => by simp [hi]⟩
      invFun := fun σ =>
        { toFun := fun i => ⟨σ.1 i.1, by
            by_contra hnot
            have h1 := σ.2 (σ.1 i.1) hnot
            rw [σ.1.injective h1] at hnot
            exact hnot i.2⟩
          invFun := fun i => ⟨σ.1.symm i.1, by
            by_contra hnot
            have h1 := σ.2 (σ.1.symm i.1) hnot
            rw [σ.1.apply_symm_apply] at h1
            exact hnot (h1 ▸ i.2)⟩
          left_inv := fun i => by ext; simp
          right_inv := fun i => by ext; simp }
      left_inv := fun τ => by ext i; simp
      right_inv := fun σ => by
        ext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, σ.2 i hi] }
  rw [← Finset.sum_filter]
  have h_bij : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι => ∀ i ∉ S, σ i = i),
      (-1 : α) ^ S.card * ((Equiv.Perm.sign σ : ℤ) : α) *
        (∏ i ∈ S, A (σ i) i) * (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i) =
      (-1 : α) ^ S.card * Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1)) *
        (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i) := by
    rw [Matrix.det_apply']
    have hsum_eq : ∑ τ : Equiv.Perm S,
        (-1 : α) ^ S.card * (((Equiv.Perm.sign τ : ℤ) : α) *
          ∏ i : S, A (τ i).1 i.1) *
          (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i) =
        (-1 : α) ^ S.card * (∑ τ : Equiv.Perm S,
          ((Equiv.Perm.sign τ : ℤ) : α) * ∏ i : S, A (τ i).1 i.1) *
          (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i) := by
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    change _ = (-1 : α) ^ S.card * (∑ τ : Equiv.Perm S,
        ((Equiv.Perm.sign τ : ℤ) : α) * ∏ i : S, A (τ i).1 i.1) *
        (∏ i ∈ S, x i) * (∏ i ∈ Finset.univ \ S, d i)
    rw [← hsum_eq]
    refine Finset.sum_bij (fun σ hσ => e.symm ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun σ₁ hσ₁ σ₂ hσ₂ h => by
        have h' := congrArg e h
        simp only [Equiv.apply_symm_apply, Subtype.mk.injEq] at h'
        exact h')
      (fun τ _ => ⟨(e τ).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e τ).2⟩, by simp⟩)
      (fun σ hσ => ?_)
    have hσ_fix := (Finset.mem_filter.mp hσ).2
    have hsign : Equiv.Perm.sign (e.symm ⟨σ, hσ_fix⟩) = Equiv.Perm.sign σ := by
      -- sign of restriction equals sign of σ
      let f : S ≃ {i : ι // i ∈ S} := Equiv.refl S
      have h_emb : (e.symm ⟨σ, hσ_fix⟩).extendDomain f = σ := by
        ext i
        by_cases hi : i ∈ S
        · rw [Equiv.Perm.extendDomain_apply_subtype _ f hi]
          simp [f, e]
        · rw [Equiv.Perm.extendDomain_apply_not_subtype]
          · exact (hσ_fix i hi).symm
          · exact hi
      rw [← Equiv.Perm.sign_extendDomain (e.symm ⟨σ, hσ_fix⟩) f, h_emb]
    rw [hsign]
    have hprod_A : ∏ i : S, A ((e.symm ⟨σ, hσ_fix⟩) i).1 i.1 = ∏ i ∈ S, A (σ i) i := by
      rw [← Finset.prod_attach S (fun i => A (σ i) i)]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [e]
    rw [hprod_A]
    ring
  rw [h_bij]

private lemma finsupp_sum_single_apply {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) :
    (∑ c ∈ s, Finsupp.single c (1 : ℕ)) i = if i ∈ s then 1 else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hia : a = i
    · subst hia; simp [has]
    · simp [hia, Ne.symm hia]

private lemma prod_X_mul_eq_zero_imp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (P : MvPowerSeries ι R)
    (h : P * (∏ i ∈ s, MvPowerSeries.X i) = 0) : P = 0 := by
  ext e
  have h1 : MvPowerSeries.coeff (e + ∑ i ∈ s, Finsupp.single i 1)
      (P * ∏ i ∈ s, MvPowerSeries.X i) = 0 := by
    rw [h, map_zero]
  have hprod : (∏ i ∈ s, (MvPowerSeries.X i : MvPowerSeries ι R)) =
      MvPowerSeries.monomial (R := R) (∑ i ∈ s, Finsupp.single i 1) 1 := by
    clear h h1
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.prod_insert has, Finset.sum_insert has, ih]
      change MvPowerSeries.monomial (Finsupp.single a 1) (1 : R) *
          MvPowerSeries.monomial (∑ i ∈ s, Finsupp.single i 1) 1 = _
      rw [MvPowerSeries.monomial_mul_monomial, one_mul]
  rw [hprod] at h1
  have hcoeff : MvPowerSeries.coeff (e + ∑ i ∈ s, Finsupp.single i 1)
      (P * MvPowerSeries.monomial (R := R) (∑ i ∈ s, Finsupp.single i 1) 1) =
      MvPowerSeries.coeff e P := by
    rw [MvPowerSeries.coeff_mul_monomial]
    simp
  rwa [hcoeff] at h1

private lemma det_sub_diag_eq_zero {T : Type*} [Fintype T] [DecidableEq T] [Nonempty T]
    (A : Matrix T T R) :
    let L : T → MvPowerSeries T R := fun i => ∑ j : T, MvPowerSeries.C (A i j) * MvPowerSeries.X j
    Matrix.det (Matrix.diagonal L - Matrix.diagonal MvPowerSeries.X * A.map MvPowerSeries.C) = 0 := by
  intro L
  let M : Matrix T T (MvPowerSeries T R) :=
    Matrix.diagonal L - Matrix.diagonal MvPowerSeries.X * A.map MvPowerSeries.C
  have hmul : Matrix.det (M * Matrix.diagonal MvPowerSeries.X) = 0 := by
    let N := M * Matrix.diagonal MvPowerSeries.X
    have hsum_zero : ∀ i : T, ∑ j : T, N i j = 0 := by
      intro i
      simp only [N, Matrix.mul_diagonal, M, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.diagonal_mul, Matrix.map_apply, sub_mul, ite_mul, zero_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
      simp only [↓reduceIte, L, Finset.sum_mul, sub_eq_zero]
      refine Finset.sum_congr rfl fun j _ => by ring
    let i₀ : T := Classical.arbitrary T
    have h1 : (1 : MvPowerSeries T R) • Matrix.det N = 0 := by
      rw [← Matrix.det_updateCol_sum N i₀ (fun _ => 1)]
      apply Matrix.det_eq_zero_of_column_eq_zero i₀
      intro i
      simp only [Matrix.updateCol_self, smul_eq_mul, one_mul]
      exact hsum_zero i
    simpa [N] using h1
  rw [Matrix.det_mul, Matrix.det_diagonal] at hmul
  exact prod_X_mul_eq_zero_imp Finset.univ (Matrix.det M) hmul

/-- **MacMahon's Master Theorem** (Q6722024), identity form:
`det (1 - diagonal X * A) * masterSeries A = 1` in `MvPowerSeries (Fin n) R`. -/
public theorem detFactor_mul_masterSeries (A : Matrix (Fin n) (Fin n) R) :
    detFactor A * masterSeries A = 1 := by
  have hdet : detFactor A =
      ∑ S : Finset (Fin n), (-1 : MvPowerSeries (Fin n) R) ^ S.card *
        MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1))) *
        (∏ i ∈ S, MvPowerSeries.X i) := by
    rw [detFactor, show (1 : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin n) R)) =
        Matrix.diagonal (fun _ => 1) from rfl]
    rw [det_diag_sub_diag_mul (fun _ => 1) MvPowerSeries.X (A.map MvPowerSeries.C)]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [Finset.prod_const_one, mul_one]
    have hsub : (A.map (MvPowerSeries.C (R := R) (σ := Fin n))).submatrix
          (fun i : S => i.1) (fun j : S => j.1) =
        (MvPowerSeries.C (R := R) (σ := Fin n)).mapMatrix
          (A.submatrix (fun i : S => i.1) (fun j : S => j.1)) := rfl
    congr 2
    rw [hsub, ← RingHom.map_det]
  ext e
  by_cases he : e = 0
  · subst he
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_one]
    have hc1 : MvPowerSeries.constantCoeff (detFactor A) = 1 := by
      rw [hdet, map_sum]
      rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
      · simp
      · intro S _ hS
        obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hS
        simp only [map_mul, map_pow, map_neg, map_one, map_prod, constantCoeff_X]
        rw [Finset.prod_eq_zero hi (rfl), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hc2 : MvPowerSeries.constantCoeff (masterSeries A) = 1 := by
      rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_masterSeries]
      simp only [coeffG, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one]
      have hz : (Finsupp.equivFunOnFinite.symm fun _ : Fin n => (0 : ℕ)) = 0 := by ext; simp
      rw [hz, MvPowerSeries.coeff_zero_eq_constantCoeff, map_one]
    rw [hc1, hc2, one_mul]
  · have h1 : MvPowerSeries.coeff e (1 : MvPowerSeries (Fin n) R) = 0 := by
      simp [MvPowerSeries.coeff_one, he]
    rw [h1, hdet, Finset.sum_mul, map_sum]
    let T : Finset (Fin n) := e.support
    have hT_ne : T.Nonempty := Finsupp.support_nonempty_iff.mpr he
    have : Nonempty T := hT_ne.to_subtype
    -- Only S ⊆ T can contribute to coeff e
    have hterm : ∀ S : Finset (Fin n),
        MvPowerSeries.coeff e ((-1 : MvPowerSeries (Fin n) R) ^ S.card *
          MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1))) *
          (∏ i ∈ S, MvPowerSeries.X i) * masterSeries A) =
        if S ⊆ T then
          (-1 : R) ^ S.card * Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1)) *
            coeffG A (fun i => e i - if i ∈ S then 1 else 0)
        else 0 := by
      intro S
      have hprod_S : (∏ i ∈ S, (MvPowerSeries.X i : MvPowerSeries (Fin n) R)) =
          MvPowerSeries.monomial (R := R) (∑ i ∈ S, Finsupp.single i 1) 1 := by
        induction S using Finset.induction_on with
        | empty => simp
        | @insert a S has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, ih]
          change MvPowerSeries.monomial (Finsupp.single a 1) (1 : R) *
              MvPowerSeries.monomial (∑ i ∈ S, Finsupp.single i 1) 1 = _
          rw [MvPowerSeries.monomial_mul_monomial, one_mul]
      rw [hprod_S]
      have hfactor : (-1 : MvPowerSeries (Fin n) R) ^ S.card *
          MvPowerSeries.C (Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1))) *
          MvPowerSeries.monomial (R := R) (∑ i ∈ S, Finsupp.single i 1) 1 *
          masterSeries A =
          MvPowerSeries.C (R := R) (σ := Fin n) ((-1 : R) ^ S.card *
            Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1))) *
          (MvPowerSeries.monomial (R := R) (∑ i ∈ S, Finsupp.single i 1) 1 *
            masterSeries A) := by
        simp only [map_mul, map_pow, map_neg, map_one]
        ring
      rw [hfactor, MvPowerSeries.coeff_C_mul]
      by_cases hST : S ⊆ T
      · simp only [hST, ↓reduceIte]
        have hle : ∑ i ∈ S, Finsupp.single i 1 ≤ e := by
          intro i
          rw [finsupp_sum_single_apply]
          split_ifs with hi
          · exact Finsupp.mem_support_iff.mp (hST hi) |> Nat.pos_of_ne_zero
          · exact Nat.zero_le _
        let e' : Fin n →₀ ℕ := e - ∑ i ∈ S, Finsupp.single i 1
        have he' : e = e' + ∑ i ∈ S, Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
        rw [mul_comm (MvPowerSeries.monomial (R := R) (∑ i ∈ S, Finsupp.single i 1) 1)]
        conv_lhs => rhs; rw [he']
        rw [MvPowerSeries.coeff_mul_monomial]
        simp only [add_tsub_cancel_right, le_add_iff_nonneg_left, zero_le, ↓reduceIte, mul_one,
          coeff_masterSeries]
        have hfun : (fun i => e' i) = (fun i => e i - if i ∈ S then 1 else 0) := by
          ext i
          simp only [e', Finsupp.tsub_apply, finsupp_sum_single_apply]
        rw [hfun, mul_assoc]
      · simp only [hST, ↓reduceIte]
        rw [Finset.not_subset] at hST
        obtain ⟨i₀, hi₀S, hi₀T⟩ := hST
        have he0 : e i₀ = 0 := Finsupp.notMem_support_iff.mp hi₀T
        have hcoeff0 : MvPowerSeries.coeff e
            (MvPowerSeries.monomial (R := R) (∑ i ∈ S, Finsupp.single i 1) 1 *
              masterSeries A) = 0 := by
          rw [MvPowerSeries.coeff_mul, Finset.sum_eq_zero]
          intro x hx
          have hadd := Finset.mem_antidiagonal.mp hx
          by_cases h1 : x.1 = ∑ i ∈ S, Finsupp.single i 1
          · exfalso
            have hle : x.1 i₀ ≤ e i₀ := by
              rw [← hadd, Finsupp.add_apply]; exact Nat.le_add_right _ _
            rw [h1] at hle
            rw [finsupp_sum_single_apply] at hle
            simp [hi₀S, he0] at hle
          · simp [MvPowerSeries.coeff_monomial, h1]
        rw [hcoeff0, mul_zero]
    simp_rw [hterm, ← Finset.sum_filter]
    -- Restrict to T: evaluate X i ↦ X i (i ∈ T), 0 (i ∉ T)
    let A_T : Matrix T T R := A.submatrix Subtype.val Subtype.val
    let L' : T → MvPowerSeries T R := fun i =>
      ∑ j : T, MvPowerSeries.C (A_T i j) * MvPowerSeries.X j
    let emb : T ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
    let eT : T →₀ ℕ := Finsupp.onFinset Finset.univ (fun i : T => e i.1) (fun _ _ => Finset.mem_univ _)
    let zeroOff (P : MvPowerSeries (Fin n) R) : Prop :=
      ∀ k : Fin n →₀ ℕ, (∀ j ∉ T, k j = 0) → MvPowerSeries.coeff k P = 0
    have hzero_add : ∀ P Q, zeroOff P → zeroOff Q → zeroOff (P + Q) := by
      intro P Q hP hQ k hk
      rw [map_add, hP k hk, hQ k hk, add_zero]
    have hzero_mul_right : ∀ P Q, zeroOff Q → zeroOff (P * Q) := by
      intro P Q hQ k hk
      rw [MvPowerSeries.coeff_mul, Finset.sum_eq_zero]
      intro x hx
      have hadd := Finset.mem_antidiagonal.mp hx
      have hxb : ∀ j ∉ T, x.2 j = 0 := fun j hj => by
        have hle : x.2 j ≤ k j := by rw [← hadd, Finsupp.add_apply]; exact Nat.le_add_left _ _
        have hkj := hk j hj
        omega
      rw [hQ x.2 hxb, mul_zero]
    have hzero_X : ∀ j ∉ T, zeroOff (MvPowerSeries.X j : MvPowerSeries (Fin n) R) := by
      intro j hj k hk
      rw [MvPowerSeries.coeff_X]
      split_ifs with h
      · have := hk j hj
        rw [h, Finsupp.single_eq_same] at this
        omega
      · rfl
    have hzero_pow_sub : ∀ (a b : MvPowerSeries (Fin n) R) (m : ℕ),
        zeroOff b → zeroOff ((a + b) ^ m - a ^ m) := by
      intro a b m hb
      induction m with
      | zero => simp [zeroOff]
      | succ m ih =>
        have hEq : (a + b) ^ (m + 1) - a ^ (m + 1) =
            ((a + b) ^ m - a ^ m) * (a + b) + a ^ m * b := by ring
        rw [hEq]
        refine hzero_add _ _ ?_ (hzero_mul_right _ _ hb)
        rw [mul_comm]
        exact hzero_mul_right _ _ ih
    have hzero_prod_sub : ∀ (s : Finset (Fin n))
        (f g : Fin n → MvPowerSeries (Fin n) R),
        (∀ i ∈ s, zeroOff (f i - g i)) → zeroOff (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by
      intro s f g hfg
      induction s using Finset.induction_on with
      | empty => simp [zeroOff]
      | @insert a s has ih =>
        rw [Finset.prod_insert has, Finset.prod_insert has]
        have hEq : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
            (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
        rw [hEq]
        refine hzero_add _ _ ?_ (hzero_mul_right _ _ (ih fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
        rw [mul_comm]
        exact hzero_mul_right _ _ (hfg a (Finset.mem_insert_self a s))
    have hcoeff_G : ∀ S' : Finset T,
        coeffG A (fun i => e i - if i ∈ S'.image Subtype.val then 1 else 0) =
          MvPowerSeries.coeff (eT - ∑ i ∈ S', Finsupp.single i 1)
            (∏ i : T, L' i ^ (e i.1 - if i ∈ S' then 1 else 0)) := by
      intro S'
      let m : Fin n → ℕ := fun i => e i - if i ∈ S'.image Subtype.val then 1 else 0
      let eS : T →₀ ℕ := eT - ∑ i ∈ S', Finsupp.single i 1
      have heS_emb : Finsupp.embDomain emb eS = Finsupp.equivFunOnFinite.symm m := by
        ext i
        change _ = m i
        simp only [m]
        by_cases hi : i ∈ T
        · have hmem : (⟨i, hi⟩ : T) ∈ S' ↔ i ∈ S'.image Subtype.val :=
            ⟨fun h => Finset.mem_image_of_mem _ h, fun h => by
              obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp h
              have hxeq : x = ⟨i, hi⟩ := Subtype.ext hxi
              exact hxeq ▸ hx⟩
          rw [show i = emb ⟨i, hi⟩ from rfl, Finsupp.embDomain_apply_self]
          simp only [eS, eT, Finsupp.tsub_apply, Finsupp.onFinset_apply,
            finsupp_sum_single_apply, hmem]
          rfl
        · have he0 : e i = 0 := Finsupp.notMem_support_iff.mp hi
          have hnot : i ∉ Set.range emb := by
            rintro ⟨j, rfl⟩; exact hi j.2
          rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot, he0, Nat.zero_sub]
      rw [coeffG, ← heS_emb]
      let L_full : Fin n → MvPowerSeries (Fin n) R := fun i =>
        ∑ j : Fin n, MvPowerSeries.C (A i j) * MvPowerSeries.X j
      let L_T : Fin n → MvPowerSeries (Fin n) R := fun i =>
        ∑ j ∈ T, MvPowerSeries.C (A i j) * MvPowerSeries.X j
      let L_Tc : Fin n → MvPowerSeries (Fin n) R := fun i =>
        ∑ j ∈ Finset.univ \ T, MvPowerSeries.C (A i j) * MvPowerSeries.X j
      have hL_split : ∀ i, L_full i = L_T i + L_Tc i := by
        intro i
        simp only [L_full, L_T, L_Tc]
        rw [← Finset.sum_sdiff (Finset.subset_univ T), add_comm]
      have hm_off : ∀ i ∉ T, m i = 0 := fun i hi => by
        have he0 : e i = 0 := Finsupp.notMem_support_iff.mp hi
        simp [m, he0]
      have hprod_T : (∏ i : Fin n, L_full i ^ m i) = ∏ i ∈ T, L_full i ^ m i := by
        rw [← Finset.prod_subset (Finset.subset_univ T)]
        intro i _ hi
        rw [hm_off i hi, pow_zero]
      have hzero_Tc : ∀ i, zeroOff (L_Tc i) := by
        intro i k hk
        simp only [L_Tc, map_sum]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjT : j ∉ T := (Finset.mem_sdiff.mp hj).2
        rw [MvPowerSeries.coeff_C_mul]
        have := hzero_X j hjT k hk
        simp [this]
      have hzero_diff : zeroOff (∏ i ∈ T, L_full i ^ m i - ∏ i ∈ T, L_T i ^ m i) := by
        refine hzero_prod_sub T _ _ fun i _ => ?_
        rw [hL_split i]
        exact hzero_pow_sub _ _ _ (hzero_Tc i)
      have hk_off : ∀ j ∉ T, (Finsupp.embDomain emb eS) j = 0 := by
        intro j hj
        have hnot : j ∉ Set.range emb := by rintro ⟨x, rfl⟩; exact hj x.2
        exact Finsupp.embDomain_of_notMem_range _ _ _ hnot
      have hcoeff_eq : MvPowerSeries.coeff (Finsupp.embDomain emb eS) (∏ i ∈ T, L_full i ^ m i) =
          MvPowerSeries.coeff (Finsupp.embDomain emb eS) (∏ i ∈ T, L_T i ^ m i) := by
        have h0 := hzero_diff (Finsupp.embDomain emb eS) hk_off
        rwa [map_sub, sub_eq_zero] at h0
      have hrename : (∏ i ∈ T, L_T i ^ m i) =
          MvPowerSeries.rename emb (∏ i : T, L' i ^ (e i.1 - if i ∈ S' then 1 else 0)) := by
        rw [map_prod]
        rw [← Finset.prod_attach T (fun i => L_T i ^ m i)]
        change (∏ x : T, L_T x.1 ^ m x.1) = _
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [map_pow]
        have hmem : i ∈ S' ↔ i.1 ∈ S'.image Subtype.val := by simp [Finset.mem_image]
        simp only [m, hmem]
        congr 1
        simp only [L', L_T, map_sum, map_mul, MvPowerSeries.rename_C, MvPowerSeries.rename_X]
        rw [← Finset.sum_attach T (fun j => MvPowerSeries.C (A i.1 j) * MvPowerSeries.X j)]
        rfl
      rw [hprod_T, hcoeff_eq, hrename, MvPowerSeries.coeff_embDomain_rename]
    -- Reindex sum over S ⊆ T to sum over S' : Finset T
    have hsum_bij : (∑ S ∈ Finset.univ.filter (· ⊆ T),
        (-1 : R) ^ S.card * Matrix.det (A.submatrix (fun i : S => i.1) (fun j : S => j.1)) *
          coeffG A (fun i => e i - if i ∈ S then 1 else 0)) =
        ∑ S' : Finset T,
          (-1 : R) ^ S'.card * Matrix.det (A_T.submatrix (fun i : S' => i.1) (fun j : S' => j.1)) *
            MvPowerSeries.coeff (eT - ∑ i ∈ S', Finsupp.single i 1)
              (∏ i : T, L' i ^ (e i.1 - if i ∈ S' then 1 else 0)) := by
      symm
      refine Finset.sum_bij (fun S' _ => S'.image Subtype.val) ?_ ?_ ?_ ?_
      · intro S' _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx => ?_⟩
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
        exact y.2
      · intro S₁ _ S₂ _ h
        ext x
        have hx : x.1 ∈ S₁.image Subtype.val ↔ x.1 ∈ S₂.image Subtype.val := by rw [h]
        simpa [Finset.mem_image] using hx
      · intro S hS
        rw [Finset.mem_filter] at hS
        refine ⟨S.attach.map ⟨fun x : S => (⟨x.1, hS.2 x.2⟩ : T), fun a b h =>
          Subtype.ext (congrArg (fun z : T => z.1) h)⟩, Finset.mem_univ _, ?_⟩
        ext x
        constructor
        · intro hx
          obtain ⟨⟨y, hy⟩, hy_mem, hyx⟩ := Finset.mem_image.mp hx
          obtain ⟨⟨z, hz⟩, _, hzy⟩ := Finset.mem_map.mp hy_mem
          have hzx : z = x := by rw [← hyx]; exact congrArg (fun t : T => t.1) hzy
          exact hzx ▸ hz
        · intro hx
          exact Finset.mem_image.mpr
            ⟨⟨x, hS.2 hx⟩, Finset.mem_map.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩, rfl⟩
      · intro S' _
        rw [hcoeff_G S', Finset.card_image_of_injective S' Subtype.val_injective]
        congr 2
        let eqv : S' ≃ (S'.image Subtype.val) :=
          ⟨fun x => ⟨x.1.1, Finset.mem_image_of_mem _ x.2⟩,
           fun y => ⟨⟨y.1, by obtain ⟨z, _, hz⟩ := Finset.mem_image.mp y.2; rw [← hz]; exact z.2⟩,
             by obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp y.2
                have hzeq : (⟨y.1, by rw [← hzx]; exact z.2⟩ : T) = z := Subtype.ext hzx.symm
                rw [hzeq]; exact hz⟩,
           fun x => by ext; rfl,
           fun y => by ext; rfl⟩
        rw [← Matrix.det_reindex_self eqv]
        congr 1
    rw [hsum_bij]
    -- Factor out P₀ = ∏ i : T, L' i ^ (e i.1 - 1) and use det_sub_diag_eq_zero
    let P₀ : MvPowerSeries T R := ∏ i : T, L' i ^ (e i.1 - 1)
    have hprod_split : ∀ S' : Finset T,
        (∏ i : T, L' i ^ (e i.1 - if i ∈ S' then 1 else 0)) =
          P₀ * ∏ i ∈ Finset.univ \ S', L' i := by
      intro S'
      have hfactor : ∀ i : T, L' i ^ (e i.1 - if i ∈ S' then 1 else 0) =
          L' i ^ (e i.1 - 1) * (if i ∈ S' then 1 else L' i) := by
        intro i
        have hi_pos : 1 ≤ e i.1 := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp i.2)
        by_cases h : i ∈ S'
        · simp [h]
        · simp only [h, ↓reduceIte, Nat.sub_zero]
          conv_lhs => rw [← Nat.sub_add_cancel hi_pos, pow_add, pow_one]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
      refine Finset.prod_congr (by ext x; simp) fun _ _ => rfl
    have hcoeff_shift : ∀ S' : Finset T,
        MvPowerSeries.coeff (eT - ∑ i ∈ S', Finsupp.single i 1)
          (P₀ * ∏ i ∈ Finset.univ \ S', L' i) =
        MvPowerSeries.coeff eT
          (P₀ * (∏ i ∈ Finset.univ \ S', L' i) * (∏ i ∈ S', MvPowerSeries.X i)) := by
      intro S'
      have hle : ∑ i ∈ S', Finsupp.single i 1 ≤ eT := by
        intro i
        simp only [eT, Finsupp.onFinset_apply, finsupp_sum_single_apply]
        split_ifs
        · exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp i.2)
        · exact Nat.zero_le _
      have heT_eq : eT = (eT - ∑ i ∈ S', Finsupp.single i 1) + ∑ i ∈ S', Finsupp.single i 1 :=
        (tsub_add_cancel_of_le hle).symm
      have hprod_X : (∏ i ∈ S', (MvPowerSeries.X i : MvPowerSeries T R)) =
          MvPowerSeries.monomial (R := R) (∑ i ∈ S', Finsupp.single i 1) 1 := by
        clear hle heT_eq
        induction S' using Finset.induction_on with
        | empty => simp
        | @insert a S' has ih =>
          rw [Finset.prod_insert has, Finset.sum_insert has, ih]
          change MvPowerSeries.monomial (Finsupp.single a 1) (1 : R) *
              MvPowerSeries.monomial (∑ i ∈ S', Finsupp.single i 1) 1 = _
          rw [MvPowerSeries.monomial_mul_monomial, one_mul]
      conv_rhs =>
        rw [heT_eq, hprod_X, MvPowerSeries.coeff_mul_monomial]
        simp only [add_tsub_cancel_right, le_add_iff_nonneg_left, zero_le, ↓reduceIte, mul_one]
    simp_rw [hprod_split, hcoeff_shift]
    have hdet_zero : MvPowerSeries.coeff eT
        (P₀ * Matrix.det (Matrix.diagonal L' - Matrix.diagonal MvPowerSeries.X * A_T.map MvPowerSeries.C)) = 0 := by
      rw [det_sub_diag_eq_zero A_T, mul_zero, map_zero]
    rw [det_diag_sub_diag_mul L' MvPowerSeries.X (A_T.map MvPowerSeries.C), Finset.mul_sum,
      map_sum] at hdet_zero
    rw [← hdet_zero]
    refine Finset.sum_congr rfl fun S' _ => ?_
    have hdet_C : ((A_T.map (MvPowerSeries.C (R := R) (σ := T))).submatrix
          (fun i : S' => i.1) (fun j : S' => j.1)).det =
        MvPowerSeries.C (R := R) (σ := T)
          (Matrix.det (A_T.submatrix (fun i : S' => i.1) (fun j : S' => j.1))) := by
      change ((MvPowerSeries.C (R := R) (σ := T)).mapMatrix
        (A_T.submatrix (fun i : S' => i.1) (fun j : S' => j.1))).det = _
      exact (RingHom.map_det _ _).symm
    rw [hdet_C]
    have hrhs : P₀ * (((-1 : MvPowerSeries T R) ^ S'.card *
          (MvPowerSeries.C (R := R) (σ := T))
            (Matrix.det (A_T.submatrix (fun i : S' => i.1) (fun j : S' => j.1))) *
          ∏ i ∈ S', MvPowerSeries.X i) * ∏ i ∈ Finset.univ \ S', L' i) =
        MvPowerSeries.C (R := R) (σ := T) ((-1 : R) ^ S'.card *
          Matrix.det (A_T.submatrix (fun i : S' => i.1) (fun j : S' => j.1))) *
        ((P₀ * ∏ i ∈ Finset.univ \ S', L' i) * ∏ i ∈ S', MvPowerSeries.X i) := by
      simp only [map_mul, map_pow, map_neg, map_one]
      ring
    rw [hrhs, MvPowerSeries.coeff_C_mul]

/-- **MacMahon's Master Theorem** (Q6722024), coefficient form:
the coefficient of `∏ i, X i ^ e i` in `(det (1 - diagonal X * A))⁻¹` equals
`coeffG A (fun i => e i)`, i.e. the coefficient of `∏ i, X i ^ e i` in
`∏ i, (∑ j, A i j * X j) ^ e i`. -/
public theorem macmahon_master {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (e : Fin n →₀ ℕ) :
    MvPowerSeries.coeff e (detFactor A)⁻¹ = coeffG A (fun i => e i) := by
  have hc : MvPowerSeries.constantCoeff (detFactor A) = 1 := by
    rw [detFactor]
    have hmat : (1 - Matrix.diagonal (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) *
        A.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff (R := K) (σ := Fin n)) = 1 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_mul,
        map_sub, map_mul, MvPowerSeries.constantCoeff_X, zero_mul, sub_zero]
      split_ifs <;> simp
    have hdet : MvPowerSeries.constantCoeff (R := K) (σ := Fin n)
        (Matrix.det (1 - Matrix.diagonal (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) *
          A.map MvPowerSeries.C)) =
        Matrix.det ((1 - Matrix.diagonal (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K) *
          A.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff (R := K) (σ := Fin n))) := by
      change MvPowerSeries.constantCoeff _ = Matrix.det ((MvPowerSeries.constantCoeff (R := K) (σ := Fin n)).mapMatrix _)
      rw [RingHom.map_det]
    rw [hdet, hmat, Matrix.det_one]
  have hc_ne : MvPowerSeries.constantCoeff (detFactor A) ≠ 0 := by
    rw [hc]; exact one_ne_zero
  have hunit : IsUnit (detFactor A) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hc]
    exact isUnit_one
  have hinv : (detFactor A)⁻¹ = masterSeries A := by
    apply hunit.mul_left_cancel
    rw [MvPowerSeries.mul_inv_cancel _ hc_ne, detFactor_mul_masterSeries]
  rw [hinv, coeff_masterSeries]

end Proofs

end MacMahonMaster
