/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Aronszajn-Smith Theorem

This file formalizes the Aronszajn-Smith theorem (1954): every compact linear operator
`T : E →L[ℂ] E` on a complex Banach space `E` of dimension at least `2` has a nontrivial proper
closed `T`-invariant subspace.

## Main results
* `AronszajnSmith.aronszajn_smith`: For any complex Banach space `E` with `2 ≤ Module.rank ℂ E`
  and any compact operator `T : E →L[ℂ] E`, there exists a closed `Submodule ℂ E` `M` with
  `M ≠ ⊥`, `M ≠ ⊤`, and `∀ x ∈ M, T x ∈ M`.
-/

@[expose] public section

open Filter Topology Metric

namespace AronszajnSmith

section FiniteDimHelpers

private lemma exists_nearest_in_finiteDim {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Submodule ℂ E) [FiniteDimensional ℂ M] (x : E) :
    ∃ m ∈ M, ‖x - m‖ = infDist x (M : Set E) := by
  have : ProperSpace M := FiniteDimensional.proper ℂ M
  let S : Set M := {m : M | ‖(m : E)‖ ≤ 2 * ‖x‖ + 1}
  have hS_comp : IsCompact S := by
    have h_eq : S = closedBall (0 : M) (2 * ‖x‖ + 1) := by
      ext m
      simp [S, mem_closedBall, dist_zero_right]
    rw [h_eq]
    exact isCompact_closedBall 0 _
  have hS_ne : S.Nonempty := ⟨0, by
    change ‖((0 : M) : E)‖ ≤ 2 * ‖x‖ + 1
    simp only [ZeroMemClass.coe_zero, norm_zero]
    linarith [norm_nonneg x]⟩
  have h_cont : Continuous (fun m : M => dist x (m : E)) :=
    continuous_const.dist continuous_subtypeVal
  obtain ⟨m₀, hm₀S, hm₀_min⟩ := hS_comp.exists_isMinOn hS_ne h_cont.continuousOn
  refine ⟨m₀.1, m₀.2, ?_⟩
  rw [← dist_eq_norm]
  refine le_antisymm ?_ (infDist_le_dist_of_mem m₀.2)
  rw [infDist_eq_iInf]
  refine le_ciInf fun m => ?_
  by_cases hm : ‖(m.1 : E)‖ ≤ 2 * ‖x‖ + 1
  · exact hm₀_min (show (⟨m.1, m.2⟩ : M) ∈ S from hm)
  · push Not at hm
    have h1 : dist x (m₀.1 : E) ≤ dist x (0 : E) := hm₀_min (by
      change ‖((0 : M) : E)‖ ≤ 2 * ‖x‖ + 1
      simp only [ZeroMemClass.coe_zero, norm_zero]
      linarith [norm_nonneg x])
    have h2 : dist x (0 : E) = ‖x‖ := dist_zero_right x
    have h3 : ‖(m.1 : E)‖ - ‖x‖ ≤ dist x (m.1 : E) := by
      rw [dist_eq_norm]
      have := norm_sub_norm_le m.1 x
      rw [norm_sub_rev] at this
      exact this
    linarith

private lemma exists_unit_dist_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M : Submodule ℂ E) [FiniteDimensional ℂ M] {v : E} (hv : v ∉ M) :
    ∃ e : E, ‖e‖ = 1 ∧ infDist e (M : Set E) = 1 ∧ e ∈ M ⊔ Submodule.span ℂ {v} := by
  obtain ⟨m₀, hm₀, hm₀_dist⟩ := exists_nearest_in_finiteDim M v
  have h_ne : v - m₀ ≠ 0 := fun h => hv (by rwa [sub_eq_zero.mp h])
  have h_pos : 0 < ‖v - m₀‖ := norm_pos_iff.mpr h_ne
  let r : ℝ := ‖v - m₀‖
  let e : E := r⁻¹ • (v - m₀)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le), inv_mul_cancel₀ h_pos.ne']
  have he_mem : e ∈ M ⊔ Submodule.span ℂ {v} := by
    have he_c : e = ((r⁻¹ : ℝ) : ℂ) • (v - m₀) := (Complex.coe_smul r⁻¹ (v - m₀)).symm
    rw [he_c]
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ ?_ ?_)
    · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton v))
    · exact Submodule.mem_sup_left hm₀
  refine ⟨e, he_norm, le_antisymm ?_ ?_, he_mem⟩
  · calc infDist e (M : Set E) ≤ dist e 0 := infDist_le_dist_of_mem M.zero_mem
      _ = ‖e‖ := dist_zero_right e
      _ = 1 := he_norm
  · rw [infDist_eq_iInf]
    refine le_ciInf fun m => ?_
    rw [dist_eq_norm]
    have h_scale : e - m.1 = r⁻¹ • (v - (m₀ + r • m.1)) := by
      dsimp [e]
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ h_pos.ne', one_smul]
      abel
    rw [h_scale, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_pos.le)]
    have h_in_M : m₀ + r • m.1 ∈ M := by
      have : r • m.1 = (r : ℂ) • m.1 := (Complex.coe_smul r m.1).symm
      rw [this]
      exact M.add_mem hm₀ (M.smul_mem _ m.2)
    have h_ge : infDist v (M : Set E) ≤ ‖v - (m₀ + r • m.1)‖ := by
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem h_in_M
    rw [← hm₀_dist] at h_ge
    rw [← inv_mul_cancel₀ h_pos.ne']
    exact mul_le_mul_of_nonneg_left h_ge (inv_nonneg.mpr h_pos.le)

private lemma exists_hyperplane_proj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M N : Submodule ℂ E) [FiniteDimensional ℂ M] [FiniteDimensional ℂ N]
    (hMN : M ≤ N) (h_dim : Module.finrank ℂ M + 1 = Module.finrank ℂ N) :
    ∃ P : N →ₗ[ℂ] M, (∀ x : M, (P ⟨x.1, hMN x.2⟩ : E) = x.1) ∧
      (∀ y : N, ‖(y : E) - (P y : E)‖ = infDist (y : E) (M : Set E)) ∧
      (∀ y : N, ‖(P y : E)‖ ≤ 2 * ‖(y : E)‖) := by
  have h_lt : M < N := lt_of_le_of_ne hMN fun h => by subst h; omega
  obtain ⟨v, hvN, hvM⟩ := exists_mem_notMem_of_lt h_lt
  obtain ⟨e, he_norm, he_dist, he_mem⟩ := exists_unit_dist_one M hvM
  have he_N : e ∈ N := by
    have : M ⊔ Submodule.span ℂ {v} ≤ N :=
      sup_le hMN (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvN))
    exact this he_mem
  have he_not_M : e ∉ M := fun h => by
    have := infDist_zero_of_mem h
    linarith
  let K := M ⊔ Submodule.span ℂ {e}
  have hK_eq : K = N := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact sup_le hMN (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he_N))
    · have h_disj : Disjoint M (Submodule.span ℂ {e}) := by
        rw [Submodule.disjoint_span_singleton]
        intro h
        exact (he_not_M h).elim
      have h_span_dim : Module.finrank ℂ (Submodule.span ℂ {e}) = 1 :=
        finrank_span_singleton fun h => by rw [h, norm_zero] at he_norm; linarith
      have h_sup := Submodule.finrank_sup_add_finrank_inf_eq M (Submodule.span ℂ {e})
      rw [h_disj.eq_bot, finrank_bot, add_zero, h_span_dim] at h_sup
      dsimp [K]
      omega
  have h_decomp : ∀ y : N, ∃ m : M, ∃ c : ℂ, (y : E) = m.1 + c • e := by
    intro y
    have hyK : (y : E) ∈ M ⊔ Submodule.span ℂ {e} := hK_eq ▸ y.2
    rcases Submodule.mem_sup.mp hyK with ⟨m, hm, z, hz, hyz⟩
    rw [Submodule.mem_span_singleton] at hz
    rcases hz with ⟨c, rfl⟩
    exact ⟨⟨m, hm⟩, c, hyz.symm⟩
  choose m_of c_of hm_eq using h_decomp
  have h_c_uniq : ∀ (m₁ m₂ : M) (c₁ c₂ : ℂ), m₁.1 + c₁ • e = m₂.1 + c₂ • e → c₁ = c₂ := by
    intro m₁ m₂ c₁ c₂ h_eq
    by_contra h_ne
    have h_e : e = (c₁ - c₂)⁻¹ • (m₂.1 - m₁.1) := by
      have h1 : (c₁ - c₂) • e = m₂.1 - m₁.1 := by
        rw [sub_smul]
        have : m₁.1 + c₁ • e - m₁.1 - c₂ • e = m₂.1 + c₂ • e - m₁.1 - c₂ • e := by rw [h_eq]
        calc c₁ • e - c₂ • e = m₁.1 + c₁ • e - m₁.1 - c₂ • e := by abel
          _ = m₂.1 + c₂ • e - m₁.1 - c₂ • e := this
          _ = m₂.1 - m₁.1 := by abel
      rw [← h1, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h_ne), one_smul]
    exact he_not_M (h_e ▸ M.smul_mem _ (M.sub_mem m₂.2 m₁.2))
  have hc_add : ∀ y₁ y₂ : N, c_of (y₁ + y₂) = c_of y₁ + c_of y₂ := fun y₁ y₂ => by
    apply h_c_uniq (m_of (y₁ + y₂)) (m_of y₁ + m_of y₂)
    calc ((m_of (y₁ + y₂) : E) + c_of (y₁ + y₂) • e)
        = ((y₁ + y₂ : N) : E) := (hm_eq (y₁ + y₂)).symm
      _ = (y₁ : E) + (y₂ : E) := rfl
      _ = (m_of y₁ : E) + c_of y₁ • e + ((m_of y₂ : E) + c_of y₂ • e) := by
          rw [← hm_eq y₁, ← hm_eq y₂]
      _ = ((m_of y₁ + m_of y₂ : M) : E) + (c_of y₁ + c_of y₂) • e := by
          push_cast; rw [add_smul]; abel
  have hc_smul : ∀ (a : ℂ) (y : N), c_of (a • y) = a * c_of y := fun a y => by
    apply h_c_uniq (m_of (a • y)) (a • m_of y)
    calc ((m_of (a • y) : E) + c_of (a • y) • e)
        = ((a • y : N) : E) := (hm_eq (a • y)).symm
      _ = a • (y : E) := rfl
      _ = a • ((m_of y : E) + c_of y • e) := by rw [← hm_eq y]
      _ = ((a • m_of y : M) : E) + (a * c_of y) • e := by
          push_cast; rw [smul_add, smul_smul]
  have hm_mem : ∀ y : N, (y : E) - c_of y • e ∈ M := fun y => by
    have h := hm_eq y
    rw [show (y : E) - c_of y • e = (m_of y : E) by rw [h]; abel]
    exact (m_of y).2
  let P : N →ₗ[ℂ] M :=
    { toFun := fun y => ⟨(y : E) - c_of y • e, hm_mem y⟩
      map_add' := fun y₁ y₂ => by ext; simp [hc_add, add_smul]; abel
      map_smul' := fun a y => by ext; simp [hc_smul, smul_sub, smul_smul] }
  have hP_dist : ∀ y : N, ‖(y : E) - (P y : E)‖ = infDist (y : E) (M : Set E) := by
    intro y
    have h_lhs : ‖(y : E) - (P y : E)‖ = ‖c_of y‖ := by
      change ‖(y : E) - ((y : E) - c_of y • e)‖ = ‖c_of y‖
      rw [sub_sub_cancel, norm_smul, he_norm, mul_one]
    rw [h_lhs]
    apply le_antisymm
    · rw [infDist_eq_iInf]
      refine le_ciInf fun m => ?_
      rw [dist_eq_norm]
      by_cases hc0 : c_of y = 0
      · simp [hc0]
      · have h_eq : (y : E) - m.1 = c_of y • (e - (-(c_of y)⁻¹ • ((m_of y : E) - m.1))) := by
          rw [hm_eq y, smul_sub, smul_smul, mul_neg, mul_inv_cancel₀ hc0, neg_one_smul]
          abel
        rw [h_eq, norm_smul]
        have h_in_M : -(c_of y)⁻¹ • ((m_of y : E) - m.1) ∈ M :=
          M.smul_mem _ (M.sub_mem (m_of y).2 m.2)
        have h_ge : infDist e (M : Set E) ≤ ‖e - (-(c_of y)⁻¹ • ((m_of y : E) - m.1))‖ := by
          rw [← dist_eq_norm]
          exact infDist_le_dist_of_mem h_in_M
        rw [he_dist] at h_ge
        exact le_mul_of_one_le_right (norm_nonneg _) h_ge
    · have h_in_M : (y : E) - c_of y • e ∈ M := hm_mem y
      have := infDist_le_dist_of_mem h_in_M (x := (y : E))
      rwa [dist_eq_norm, sub_sub_cancel, norm_smul, he_norm, mul_one] at this
  refine ⟨P, ?_, hP_dist, ?_⟩
  · intro x
    have hc0 : c_of ⟨x.1, hMN x.2⟩ = 0 := by
      apply h_c_uniq (m_of ⟨x.1, hMN x.2⟩) x
      rw [zero_smul, add_zero]
      exact (hm_eq ⟨x.1, hMN x.2⟩).symm
    simp [P, hc0]
  · intro y
    have h_dist_0 : infDist (y : E) (M : Set E) ≤ ‖(y : E)‖ := by
      rw [← dist_zero_right (y : E)]
      exact infDist_le_dist_of_mem M.zero_mem
    have h1 := hP_dist y
    have h_tri : ‖(P y : E)‖ ≤ ‖(y : E)‖ + ‖(y : E) - (P y : E)‖ := by
      have h_eq : (P y : E) = (y : E) - ((y : E) - (P y : E)) := by abel
      conv_lhs => rw [h_eq]
      exact norm_sub_le (y : E) ((y : E) - (P y : E))
    linarith

private lemma exists_invariant_flag :
    ∀ (n : ℕ) (V : Type _) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
      Module.finrank ℂ V = n → ∀ (S : Module.End ℂ V),
      ∃ (M : Fin (n + 1) → Submodule ℂ V) (lam : Fin n → ℂ),
        M 0 = ⊥ ∧ M ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
        (∀ i : Fin n, M i.castSucc ≤ M i.succ) ∧
        (∀ i : Fin (n + 1), Module.finrank ℂ (M i) = i.1) ∧
        (∀ i : Fin (n + 1), ∀ x ∈ M i, S x ∈ M i) ∧
        (∀ i : Fin n, ∀ x ∈ M i.succ, S x - lam i • x ∈ M i.castSucc) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ h_dim S
    refine ⟨fun _ => ⊥, Fin.elim0, rfl, ?_, fun i => Fin.elim0 i, ?_, ?_, fun i => Fin.elim0 i⟩
    · exact (Submodule.finrank_eq_zero.mp (by rw [finrank_top]; exact h_dim)).symm
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi; simp
    · intro i x hx
      simp only [Submodule.mem_bot] at hx
      subst hx
      simp
  | succ n ih =>
    intro V _ _ _ h_dim S
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [h_dim]; exact Nat.succ_pos n)
    obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue S
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    let L : Submodule ℂ V := Submodule.span ℂ {v}
    have hL_dim : Module.finrank ℂ L = 1 := finrank_span_singleton hv.2
    have hL_inv : ∀ x ∈ L, S x ∈ L := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      rw [map_smul, hv.apply_eq_smul, smul_smul]
      exact L.smul_mem _ (Submodule.subset_span (Set.mem_singleton v))
    let q : V →ₗ[ℂ] V ⧸ L := L.mkQ
    let S' : Module.End ℂ (V ⧸ L) := L.mapQ L S hL_inv
    have hQ_dim : Module.finrank ℂ (V ⧸ L) = n := by
      have h_add := Submodule.finrank_quotient_add_finrank L
      omega
    obtain ⟨Q, lam', hQ0, hQtop, hQ_mono, hQ_dim', hQ_inv, hQ_eig⟩ := ih (V ⧸ L) hQ_dim S'
    let M : Fin (n + 2) → Submodule ℂ V := fun i =>
      if h0 : i.1 = 0 then ⊥
      else Submodule.comap q (Q ⟨i.1 - 1, by omega⟩)
    let lam : Fin (n + 1) → ℂ := fun i =>
      if h0 : i.1 = 0 then μ else lam' ⟨i.1 - 1, by omega⟩
    refine ⟨M, lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [M]; rfl
    · change (if h0 : (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)).1 = 0 then ⊥
        else Submodule.comap q (Q ⟨(n + 1) - 1, by omega⟩)) = ⊤
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      change Submodule.comap q (Q ⟨n, Nat.lt_succ_self n⟩) = ⊤
      rw [hQtop, Submodule.comap_top]
    · intro i
      have hi_lt := i.2
      by_cases hi : i.1 = 0
      · simp only [M, Fin.val_castSucc, hi, ↓reduceDIte, bot_le]
      · simp only [M, Fin.val_castSucc, Fin.val_succ, hi, ↓reduceDIte,
          show i.1 + 1 ≠ 0 by omega]
        refine Submodule.comap_mono ?_
        have h_le : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) =
            (⟨i.1 - 1, by omega⟩ : Fin n).castSucc := rfl
        have h_succ : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n + 1)) =
            (⟨i.1 - 1, by omega⟩ : Fin n).succ := by ext; simp only [Fin.val_succ]; omega
        rw [h_le, h_succ]
        exact hQ_mono _
    · intro i
      by_cases hi : i.1 = 0
      · simp [M, hi]
      · have hi_lt := i.2
        have hM_eq : M i = Submodule.comap q (Q ⟨i.1 - 1, by omega⟩) := by
          simp only [M, hi, ↓reduceDIte]
        rw [hM_eq]
        have h_surj : Function.Surjective q := L.mkQ_surjective
        have h_quot := LinearMap.finrank_range_add_finrank_ker
          (q.domRestrict (Submodule.comap q (Q ⟨i.1 - 1, by omega⟩)))
        have h_L_le : L ≤ Submodule.comap q (Q ⟨i.1 - 1, by omega⟩) := by
          intro x hx
          rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr hx]
          exact (Q _).zero_mem
        have h_ker_dim : Module.finrank ℂ
            (LinearMap.ker (q.domRestrict (Submodule.comap q (Q ⟨i.1 - 1, by omega⟩)))) = 1 := by
          have h_iso : LinearMap.ker (q.domRestrict (Submodule.comap q (Q ⟨i.1 - 1, by omega⟩))) ≃ₗ[ℂ] L :=
            { toFun := fun x => ⟨x.1.1, by
                have := x.2
                simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, q,
                  Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at this
                exact this⟩
              invFun := fun x => ⟨⟨x.1, h_L_le x.2⟩, by
                simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, q,
                  Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
                exact x.2⟩
              left_inv := fun x => by ext; rfl
              right_inv := fun x => by ext; rfl
              map_add' := fun _ _ => by ext; rfl
              map_smul' := fun _ _ => by ext; rfl }
          rw [h_iso.finrank_eq, hL_dim]
        have h_ran : LinearMap.range (q.domRestrict (Submodule.comap q (Q ⟨i.1 - 1, by omega⟩))) =
            Q ⟨i.1 - 1, by omega⟩ := by
          ext y
          simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
            Submodule.mem_comap]
          constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy
            obtain ⟨x, rfl⟩ := h_surj y
            exact ⟨x, hy, rfl⟩
        rw [h_ran, h_ker_dim, hQ_dim' ⟨i.1 - 1, by omega⟩] at h_quot
        have h_goal : Module.finrank ℂ ↥(Submodule.comap q (Q ⟨i.1 - 1, by omega⟩)) = i.1 := by
          calc Module.finrank ℂ ↥(Submodule.comap q (Q ⟨i.1 - 1, by omega⟩))
              = (i.1 - 1) + 1 := h_quot.symm
            _ = i.1 := Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
        exact h_goal
    · intro i x hx
      by_cases hi : i.1 = 0
      · simp only [M, hi, ↓reduceDIte, Submodule.mem_bot] at hx
        subst hx; simp [M, hi]
      · simp only [M, hi, ↓reduceDIte, Submodule.mem_comap] at hx ⊢
        have h_comm : q (S x) = S' (q x) := rfl
        rw [h_comm]
        exact hQ_inv _ _ hx
    · intro i x hx
      by_cases hi : i.1 = 0
      · simp only [M, lam, Fin.val_succ, Fin.val_castSucc, hi, ↓reduceDIte,
          Submodule.mem_bot] at hx ⊢
        have hx0 : q x = 0 := by
          simp only [zero_add, Nat.sub_self] at hx
          erw [Fin.mk_zero, hQ0] at hx
          exact hx
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx0
        rw [Submodule.mem_span_singleton] at hx0
        rcases hx0 with ⟨c, rfl⟩
        rw [map_smul, hv.apply_eq_smul, smul_comm, sub_self]
      · have hi_lt := i.2
        simp only [M, lam, Fin.val_succ, Fin.val_castSucc, hi, ↓reduceDIte,
          show i.1 + 1 ≠ 0 by omega, Submodule.mem_comap] at hx ⊢
        have h_comm : q (S x - lam' ⟨i.1 - 1, by omega⟩ • x) =
            S' (q x) - lam' ⟨i.1 - 1, by omega⟩ • q x := by
          rw [map_sub, map_smul]; rfl
        rw [h_comm]
        have h_succ : (⟨i.1 + 1 - 1, by omega⟩ : Fin (n + 1)) =
            (⟨i.1 - 1, by omega⟩ : Fin n).succ := by ext; simp only [Fin.val_succ]; omega
        have h_cast : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)) =
            (⟨i.1 - 1, by omega⟩ : Fin n).castSucc := rfl
        rw [h_succ] at hx
        rw [h_cast]
        exact hQ_eig ⟨i.1 - 1, by omega⟩ (q x) hx

end FiniteDimHelpers

section CompactHelpers

private lemma uniform_infDist_tendsto_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (K : Set E) (hK : IsCompact K) (F : ℕ → Submodule ℂ E)
    (h_dense : ∀ y ∈ K, Tendsto (fun n => infDist y (F n : Set E)) atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ K, infDist y (F n : Set E) < ε := by
  intro ε hε
  by_cases hK_empty : K = ∅
  · subst hK_empty; exact ⟨0, fun _ _ _ h => False.elim h⟩
  have h_cov : K ⊆ ⋃ y ∈ K, ball y (ε / 2) := fun y hy =>
    Set.mem_iUnion₂.mpr ⟨y, hy, mem_ball_self (half_pos hε)⟩
  obtain ⟨G, hG_sub, hG_fin, hG_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ => isOpen_ball) h_cov
  have h_each : ∀ y ∈ G, ∃ N_y : ℕ, ∀ n ≥ N_y, infDist y (F n : Set E) < ε / 2 := fun y hy =>
    eventually_atTop.mp ((h_dense y (hG_sub hy)).eventually (Iio_mem_nhds (half_pos hε)))
  choose N_of hN_of using fun y : G => h_each y.1 y.2
  let G_fin : Finset E := hG_fin.toFinset
  refine ⟨G_fin.attach.sup (fun y => N_of ⟨y.1, hG_fin.mem_toFinset.mp y.2⟩), fun n hn y hyK => ?_⟩
  rcases Set.mem_iUnion₂.mp (hG_cov hyK) with ⟨p, hpG, hp_ball⟩
  have hp_fin : p ∈ G_fin := hG_fin.mem_toFinset.mpr hpG
  have h_le_sup : N_of ⟨p, hpG⟩ ≤
      G_fin.attach.sup (fun y => N_of ⟨y.1, hG_fin.mem_toFinset.mp y.2⟩) :=
    Finset.le_sup (f := fun y : {x // x ∈ G_fin} => N_of ⟨y.1, hG_fin.mem_toFinset.mp y.2⟩)
      (Finset.mem_attach G_fin ⟨p, hp_fin⟩)
  have h_pn : infDist p (F n : Set E) < ε / 2 := hN_of ⟨p, hpG⟩ n (h_le_sup.trans hn)
  have h_tri : infDist y (F n : Set E) ≤ infDist p (F n : Set E) + dist y p :=
    infDist_le_infDist_add_dist
  rw [mem_ball] at hp_ball
  linarith

private lemma extract_convergent_subseq {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) {z : ℕ → E} (hz : ∀ n, z n ∈ K)
    {lam : ℕ → ℂ} {R : ℝ} (hlam : ∀ n, ‖lam n‖ ≤ R) :
    ∃ (w : E) (μ : ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ w ∈ K ∧
      Tendsto (fun k => z (φ k)) atTop (𝓝 w) ∧
      Tendsto (fun k => lam (φ k)) atTop (𝓝 μ) := by
  have h_prod_comp : IsCompact (K ×ˢ closedBall (0 : ℂ) R) :=
    hK.prod (isCompact_closedBall 0 R)
  have h_mem : ∀ n, (z n, lam n) ∈ K ×ˢ closedBall (0 : ℂ) R := fun n =>
    ⟨hz n, by simpa [mem_closedBall, dist_zero_right] using hlam n⟩
  obtain ⟨⟨w, μ⟩, ⟨hwK, _⟩, φ, hφ_mono, hφ_lim⟩ := h_prod_comp.tendsto_subseq h_mem
  refine ⟨w, μ, φ, hφ_mono, hwK, ?_, ?_⟩
  · exact (continuous_fst.continuousAt.tendsto.comp hφ_lim)
  · exact (continuous_snd.continuousAt.tendsto.comp hφ_lim)

private lemma infDist_add_le_of_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (y₁ y₂ : E) :
    infDist (y₁ + y₂) (S : Set E) ≤ infDist y₁ (S : Set E) + infDist y₂ (S : Set E) := by
  by_contra hlt
  push Not at hlt
  set ε : ℝ := (infDist (y₁ + y₂) (S : Set E) - (infDist y₁ (S : Set E) + infDist y₂ (S : Set E))) / 2
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by norm_num)
  have h_ne : (S : Set E).Nonempty := ⟨0, S.zero_mem⟩
  obtain ⟨m₁, hm₁, hm₁_lt⟩ := (infDist_lt_iff h_ne).mp
    (lt_add_of_pos_right (infDist y₁ (S : Set E)) hε)
  obtain ⟨m₂, hm₂, hm₂_lt⟩ := (infDist_lt_iff h_ne).mp
    (lt_add_of_pos_right (infDist y₂ (S : Set E)) hε)
  have h_le := infDist_le_dist_of_mem (S.add_mem hm₁ hm₂) (x := y₁ + y₂)
  have h_tri : dist (y₁ + y₂) (m₁ + m₂) ≤ dist y₁ m₁ + dist y₂ m₂ := by
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have : y₁ + y₂ - (m₁ + m₂) = (y₁ - m₁) + (y₂ - m₂) := by abel
    rw [this]
    exact norm_add_le _ _
  have hε_def : 2 * ε = infDist (y₁ + y₂) (S : Set E) - (infDist y₁ (S : Set E) + infDist y₂ (S : Set E)) := by
    dsimp [ε]; ring
  linarith

private lemma infDist_smul_le_of_submodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) (c : ℂ) (y : E) :
    infDist (c • y) (S : Set E) ≤ ‖c‖ * infDist y (S : Set E) := by
  by_cases hc : c = 0
  · simp [hc, infDist_zero_of_mem S.zero_mem]
  · have h_ne : (S : Set E).Nonempty := ⟨0, S.zero_mem⟩
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, hm, hm_lt⟩ := (infDist_lt_iff h_ne).mp
      (lt_add_of_pos_right _ (div_pos hε (norm_pos_iff.mpr hc)))
    have h_le := infDist_le_dist_of_mem (S.smul_mem c hm) (x := c • y)
    rw [dist_eq_norm, ← smul_sub, norm_smul] at h_le
    have h_mul : ‖c‖ * dist y m < ‖c‖ * (infDist y (S : Set E) + ε / ‖c‖) :=
      mul_lt_mul_of_pos_left hm_lt (norm_pos_iff.mpr hc)
    rw [mul_add, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc)] at h_mul
    rw [← dist_eq_norm] at h_le
    linarith

private noncomputable def limitSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M_sub : ℕ → Submodule ℂ E) : Submodule ℂ E where
  carrier := {y : E | Tendsto (fun k => infDist y (M_sub k : Set E)) atTop (𝓝 0)}
  zero_mem' := by simp [infDist_zero_of_mem (M_sub _).zero_mem]
  add_mem' {y₁ y₂} hy₁ hy₂ := by
    change Tendsto (fun k => infDist y₁ (M_sub k : Set E)) atTop (𝓝 0) at hy₁
    change Tendsto (fun k => infDist y₂ (M_sub k : Set E)) atTop (𝓝 0) at hy₂
    change Tendsto (fun k => infDist (y₁ + y₂) (M_sub k : Set E)) atTop (𝓝 0)
    rw [Metric.tendsto_atTop] at hy₁ hy₂ ⊢
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hy₁ (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := hy₂ (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    have h1 := hN₁ k (le_trans (le_max_left _ _) hk)
    have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h1 h2
    linarith [infDist_add_le_of_submodule (M_sub k) y₁ y₂]
  smul_mem' c {y} hy := by
    change Tendsto (fun k => infDist y (M_sub k : Set E)) atTop (𝓝 0) at hy
    change Tendsto (fun k => infDist (c • y) (M_sub k : Set E)) atTop (𝓝 0)
    rw [Metric.tendsto_atTop] at hy ⊢
    intro ε hε
    by_cases hc : c = 0
    · simp [hc, infDist_zero_of_mem (M_sub _).zero_mem, hε]
    · obtain ⟨N, hN⟩ := hy (ε / ‖c‖) (div_pos hε (norm_pos_iff.mpr hc))
      refine ⟨N, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
      have h1 := hN k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h1
      have h2 : ‖c‖ * infDist y (M_sub k : Set E) < ‖c‖ * (ε / ‖c‖) :=
        mul_lt_mul_of_pos_left h1 (norm_pos_iff.mpr hc)
      rw [mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hc)] at h2
      linarith [infDist_smul_le_of_submodule (M_sub k) c y]

private lemma isClosed_limitSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (M_sub : ℕ → Submodule ℂ E) : IsClosed (limitSubmodule M_sub : Set E) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq y h_seq h_lim
  change Tendsto (fun k => infDist y (M_sub k : Set E)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp h_lim (ε / 2) (half_pos hε)
  have hm_in : seq m ∈ limitSubmodule M_sub := h_seq m
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hm_in (ε / 2) (half_pos hε)
  refine ⟨N, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
  have h1 := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h1
  have h2 : dist y (seq m) < ε / 2 := by rw [dist_comm]; exact hm m le_rfl
  linarith [infDist_le_infDist_add_dist (x := y) (y := seq m) (s := (M_sub k : Set E))]

end CompactHelpers

section CyclicCase

private lemma cyclic_dense_invariant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsCompactOperator T)
    (h_eig : ∀ μ : ℂ, ¬ Module.End.HasEigenvalue (T : Module.End ℂ E) μ)
    (x₀ : E) (hx₀_norm : ‖x₀‖ = 1) (δ r₀ : ℝ) (hr₀_pos : 0 < r₀)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2) (h_away : ∀ x ∈ closedBall x₀ δ, r₀ ≤ ‖T x‖)
    (E_sub : ℕ → Submodule ℂ E)
    (hE_def : E_sub = fun n => Submodule.span ℂ ((fun k : ℕ => (T ^ k) x₀) '' Set.Iio n))
    (hE_fin : ∀ n, FiniteDimensional ℂ (E_sub n))
    (hE_mono : Monotone E_sub)
    (hE_step : ∀ n, ∀ x ∈ E_sub n, T x ∈ E_sub (n + 1))
    (hE_finrank : ∀ n : ℕ, Module.finrank ℂ (E_sub n) = n)
    (h_dense : ∀ y : E, Tendsto (fun n => infDist y (E_sub n : Set E)) atTop (𝓝 0)) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  have h_proj_exists : ∀ n : ℕ, ∃ P : E_sub (n + 1) →ₗ[ℂ] E_sub n,
      (∀ x : E_sub n, (P ⟨x.1, hE_mono (Nat.le_succ n) x.2⟩ : E) = x.1) ∧
      (∀ y : E_sub (n + 1), ‖(y : E) - (P y : E)‖ = infDist (y : E) (E_sub n : Set E)) ∧
      (∀ y : E_sub (n + 1), ‖(P y : E)‖ ≤ 2 * ‖(y : E)‖) := fun n => by
    have h := hE_fin n
    have h' := hE_fin (n + 1)
    exact exists_hyperplane_proj (E_sub n) (E_sub (n + 1)) (hE_mono (Nat.le_succ n))
      (by rw [hE_finrank n, hE_finrank (n + 1)])
  choose P hP_id hP_dist hP_norm using h_proj_exists
  let T_n : ∀ n : ℕ, Module.End ℂ (E_sub n) := fun n =>
    { toFun := fun x => P n ⟨T x.1, hE_step n x.1 x.2⟩
      map_add' := fun x y => by
        have h_eq : (⟨T (x + y).1, hE_step n (x + y).1 (x + y).2⟩ : E_sub (n + 1)) =
            ⟨T x.1, hE_step n x.1 x.2⟩ + ⟨T y.1, hE_step n y.1 y.2⟩ := by ext; simp
        rw [h_eq, map_add]
      map_smul' := fun c x => by
        have h_eq : (⟨T (c • x).1, hE_step n (c • x).1 (c • x).2⟩ : E_sub (n + 1)) =
            c • ⟨T x.1, hE_step n x.1 x.2⟩ := by ext; simp
        rw [h_eq, map_smul]; rfl }
  have h_flags : ∀ n : ℕ, ∃ (M : Fin (n + 1) → Submodule ℂ (E_sub n)) (lam : Fin n → ℂ),
      M 0 = ⊥ ∧ M ⟨n, Nat.lt_succ_self n⟩ = ⊤ ∧
      (∀ i : Fin n, M i.castSucc ≤ M i.succ) ∧
      (∀ i : Fin (n + 1), Module.finrank ℂ (M i) = i.1) ∧
      (∀ i : Fin (n + 1), ∀ x ∈ M i, T_n n x ∈ M i) ∧
      (∀ i : Fin n, ∀ x ∈ M i.succ, T_n n x - lam i • x ∈ M i.castSucc) := fun n => by
    have h := hE_fin n
    exact exists_invariant_flag n (E_sub n) (hE_finrank n) (T_n n)
  choose M_flag lam_flag hM0 hMtop hM_mono hM_dim hM_flag_inv hM_eig using h_flags
  let M_E : ∀ n : ℕ, Fin (n + 1) → Submodule ℂ E := fun n i =>
    (M_flag n i).map (E_sub n).subtype
  have h_pick_k : ∀ n ≥ 1, ∃ k : Fin n,
      δ / 2 ≤ infDist x₀ (M_E n k.castSucc : Set E) ∧
      infDist x₀ (M_E n k.succ : Set E) < δ / 2 := by
    intro n hn
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i => infDist x₀ (M_E n i : Set E) < δ / 2
    have h_top_in : ⟨n, Nat.lt_succ_self n⟩ ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hx₀_top : x₀ ∈ M_E n ⟨n, Nat.lt_succ_self n⟩ := by
        dsimp [M_E]
        rw [hMtop n]
        have hx₀_En : x₀ ∈ E_sub n := by
          rw [hE_def]
          exact Submodule.subset_span ⟨0, by simp only [Set.mem_Iio]; omega, rfl⟩
        exact Submodule.mem_map.mpr ⟨⟨x₀, hx₀_En⟩, Submodule.mem_top, rfl⟩
      rw [infDist_zero_of_mem hx₀_top]
      positivity
    have hS_ne : S.Nonempty := ⟨⟨n, Nat.lt_succ_self n⟩, h_top_in⟩
    let i_min : Fin (n + 1) := S.min' hS_ne
    have hi_min_mem : i_min ∈ S := Finset.min'_mem S hS_ne
    have hi_min_pos : 0 < i_min.1 := by
      by_contra h0
      have hi0_val : i_min.1 = 0 := by omega
      have hi0 : i_min = 0 := Fin.ext hi0_val
      have h_bot : M_E n 0 = ⊥ := by simp [M_E, hM0 n]
      have h_lt := (Finset.mem_filter.mp hi_min_mem).2
      rw [hi0, h_bot] at h_lt
      have h_eq1 : infDist x₀ ((⊥ : Submodule ℂ E) : Set E) = 1 := by
        have : ((⊥ : Submodule ℂ E) : Set E) = {0} := rfl
        rw [this, infDist_singleton, dist_zero_right, hx₀_norm]
      rw [h_eq1] at h_lt
      linarith
    refine ⟨⟨i_min.1 - 1, by omega⟩, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have h_mem : (⟨i_min.1 - 1, by omega⟩ : Fin (n + 1)) ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have h_le := Finset.min'_le S _ h_mem
      change i_min.1 ≤ i_min.1 - 1 at h_le
      omega
    · have h_eq : (⟨i_min.1 - 1, by omega⟩ : Fin n).succ = i_min := by
        ext; simp only [Fin.val_succ]; omega
      rw [h_eq]
      exact (Finset.mem_filter.mp hi_min_mem).2
  choose k_idx hk_ge hk_lt using fun (n : ℕ) (hn : n ≥ 1) => h_pick_k n hn
  have h_pick_z : ∀ (n : ℕ) (hn : n ≥ 1),
      ∃ z : E, z ∈ M_E n (k_idx n hn).succ ∧ z ∈ closedBall x₀ δ := by
    intro n hn
    have h_inf := hk_lt n hn
    have h_ne : (M_E n (k_idx n hn).succ : Set E).Nonempty := ⟨0, (M_E _ _).zero_mem⟩
    obtain ⟨z, hz_mem, hz_dist⟩ := (infDist_lt_iff h_ne).mp h_inf
    refine ⟨z, hz_mem, ?_⟩
    rw [mem_closedBall, dist_comm]
    linarith
  choose z_seq hz_mem hz_ball using fun (n : ℕ) (hn : n ≥ 1) => h_pick_z n hn
  let z' : ℕ → E := fun n => z_seq (n + 1) (by omega)
  let lam_seq : ℕ → ℂ := fun n => lam_flag (n + 1) (k_idx (n + 1) (by omega))
  let K : Set E := closure (T '' closedBall x₀ δ)
  have hK_comp : IsCompact K := by
    refine IsCompact.of_isClosed_subset (hT.isCompact_closure_image_closedBall (‖x₀‖ + δ))
      isClosed_closure (closure_mono (Set.image_mono fun x hx => ?_))
    simp only [mem_closedBall, dist_zero_right] at hx ⊢
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ δ + ‖x₀‖ := by rw [← dist_eq_norm]; linarith
      _ = ‖x₀‖ + δ := add_comm _ _
  have hz'_K : ∀ n, T (z' n) ∈ K := fun n =>
    subset_closure ⟨z' n, hz_ball (n + 1) (by omega), rfl⟩
  have hlam_bound : ∀ (n : ℕ) (hn : n ≥ 1), ‖lam_flag n (k_idx n hn)‖ ≤ 2 * ‖T‖ := by
    intro n hn
    let k := k_idx n hn
    have h_fin_n := hE_fin n
    have h_sub_lt : M_flag n k.castSucc < M_flag n k.succ := by
      refine lt_of_le_of_ne (hM_mono n k) fun h_eq => ?_
      have h1 := hM_dim n k.castSucc
      have h2 := hM_dim n k.succ
      rw [h_eq] at h1
      rw [h1] at h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h2
      omega
    obtain ⟨v, hv_succ, hv_cast⟩ := exists_mem_notMem_of_lt h_sub_lt
    have hv_not_E : (v : E) ∉ (M_E n k.castSucc : Set E) := by
      rintro ⟨w, hw, hweq⟩
      exact hv_cast (Subtype.ext hweq ▸ hw)
    have h_fin_ME : FiniteDimensional ℂ (M_E n k.castSucc) := by
      have h_iso : (M_flag n k.castSucc) ≃ₗ[ℂ] (M_E n k.castSucc) :=
        Submodule.equivMapOfInjective (E_sub n).subtype (Submodule.injective_subtype _) _
      exact Module.Finite.equiv h_iso
    obtain ⟨e, he_norm, he_dist, he_mem⟩ := exists_unit_dist_one (M_E n k.castSucc) hv_not_E
    have he_succ : e ∈ M_E n k.succ := by
      have h_le : M_E n k.castSucc ⊔ Submodule.span ℂ {(v : E)} ≤ M_E n k.succ := by
        refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
        · exact Submodule.map_mono (hM_mono n k)
        · exact Submodule.mem_map_of_mem hv_succ
      exact h_le he_mem
    rcases Submodule.mem_map.mp he_succ with ⟨e_sub, he_sub_mem, he_sub_eq⟩
    have h_eig_step := hM_eig n k e_sub he_sub_mem
    have h_diff_mem : (T_n n e_sub : E) - lam_flag n k • e ∈ M_E n k.castSucc := by
      rw [← he_sub_eq]
      exact Submodule.mem_map_of_mem h_eig_step
    have h_Tn_norm : ‖(T_n n e_sub : E)‖ ≤ 2 * ‖T‖ := by
      have h1 : ‖(T_n n e_sub : E)‖ ≤ 2 * ‖T (e_sub : E)‖ :=
        hP_norm n ⟨T e_sub.1, hE_step n e_sub.1 e_sub.2⟩
      have h_eq : (e_sub : E) = e := he_sub_eq
      have h2 : ‖T (e_sub : E)‖ ≤ ‖T‖ := by
        rw [h_eq]
        simpa [he_norm] using T.le_opNorm e
      linarith
    have h_inf_le : infDist (lam_flag n k • e) (M_E n k.castSucc : Set E) ≤ ‖(T_n n e_sub : E)‖ := by
      have h_mem_neg : lam_flag n k • e - (T_n n e_sub : E) ∈ M_E n k.castSucc := by
        have h_neg := (M_E n k.castSucc).neg_mem h_diff_mem
        have h_eq : -(↑((T_n n) e_sub) - lam_flag n k • e) = lam_flag n k • e - ↑((T_n n) e_sub) := by abel
        rwa [h_eq] at h_neg
      have h1 := infDist_le_dist_of_mem h_mem_neg (x := lam_flag n k • e)
      rw [dist_eq_norm] at h1
      have h_eq : lam_flag n k • e - (lam_flag n k • e - (T_n n e_sub : E)) = (T_n n e_sub : E) := by abel
      rwa [h_eq] at h1
    have h_inf_eq : infDist (lam_flag n k • e) (M_E n k.castSucc : Set E) =
        ‖lam_flag n k‖ := by
      by_cases h0 : lam_flag n k = 0
      · simp [h0, infDist_zero_of_mem (M_E n k.castSucc).zero_mem]
      · rw [infDist_eq_iInf]
        apply le_antisymm
        · have h_ge := infDist_le_dist_of_mem (M_E n k.castSucc).zero_mem (x := lam_flag n k • e)
          rw [dist_zero_right, norm_smul, he_norm, mul_one] at h_ge
          rwa [← infDist_eq_iInf]
        · refine le_ciInf fun m => ?_
          rw [dist_eq_norm]
          have h_eq : lam_flag n k • e - m.1 =
              lam_flag n k • (e - (lam_flag n k)⁻¹ • m.1) := by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ h0, one_smul]
          rw [h_eq, norm_smul]
          have h_ge := infDist_le_dist_of_mem ((M_E n k.castSucc).smul_mem (lam_flag n k)⁻¹ m.2) (x := e)
          rw [he_dist, dist_eq_norm] at h_ge
          exact le_mul_of_one_le_right (norm_nonneg _) h_ge
    linarith
  have hlam_seq_bd : ∀ n, ‖lam_seq n‖ ≤ 2 * ‖T‖ := fun n => hlam_bound (n + 1) (by omega)
  obtain ⟨w, μ, φ, hφ_mono, hwK, hw_lim, hμ_lim⟩ :=
    extract_convergent_subseq hK_comp hz'_K hlam_seq_bd
  let M_sub : ℕ → Submodule ℂ E := fun k =>
    M_E (φ k + 1) (k_idx (φ k + 1) (by omega)).castSucc
  let M := limitSubmodule M_sub
  have hM_closed : IsClosed (M : Set E) := isClosed_limitSubmodule M_sub
  have hM_ne_top : M ≠ ⊤ := by
    intro h_top
    have hx₀_mem : x₀ ∈ M := h_top ▸ Submodule.mem_top
    have h_ev := Metric.tendsto_atTop.mp hx₀_mem (δ / 2) (by positivity)
    obtain ⟨N, hN⟩ := h_ev
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h1
    have h2 := hk_ge (φ N + 1) (by omega)
    linarith
  let K₀ : Set E := closure (T '' closedBall 0 1)
  have hK₀_comp : IsCompact K₀ := hT.isCompact_closure_image_closedBall 1
  have h_unif_K₀ := uniform_infDist_tendsto_zero K₀ hK₀_comp E_sub (fun y _ => h_dense y)
  have hM_inv : ∀ y ∈ M, T y ∈ M := by
    intro y hy
    change Tendsto (fun k => infDist (T y) (M_sub k : Set E)) atTop (𝓝 0)
    rw [Metric.tendsto_atTop]
    intro ε hε
    let R : ℝ := ‖y‖ + 1
    have hR_pos : 0 < R := by positivity
    obtain ⟨N₁, hN₁⟩ := h_unif_K₀ (ε / (2 * R)) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hy (min 1 (ε / (2 * (‖T‖ + 1)))) (by positivity)
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    have hy_k := hN₂ k (le_trans (le_max_right _ _) hk)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at hy_k
    have h_ne : (M_sub k : Set E).Nonempty := ⟨0, (M_sub k).zero_mem⟩
    obtain ⟨m, hm_mem, hm_dist⟩ := (infDist_lt_iff h_ne).mp hy_k
    have hm_norm : ‖m‖ ≤ R := by
      have : ‖m‖ - ‖y‖ ≤ dist y m := by
        rw [dist_eq_norm]; have := norm_sub_norm_le m y; rw [norm_sub_rev] at this; exact this
      have : dist y m < 1 := lt_of_lt_of_le hm_dist (min_le_left _ _)
      linarith
    have h_Tm_in : ((R⁻¹ : ℝ) : ℂ) • T m ∈ K₀ := by
      rw [← map_smul]
      refine subset_closure ⟨((R⁻¹ : ℝ) : ℂ) • m, ?_, rfl⟩
      rw [mem_closedBall, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le)]
      rw [inv_mul_le_iff₀ hR_pos, mul_one]
      exact hm_norm
    have hn_ge : φ k + 1 ≥ N₁ := by
      have h1 : k ≤ φ k := hφ_mono.id_le k
      have h2 : N₁ ≤ k := le_trans (le_max_left _ _) hk
      omega
    have h_inf_K₀ : infDist (((R⁻¹ : ℝ) : ℂ) • T m) (E_sub (φ k + 1) : Set E) < ε / (2 * R) :=
      hN₁ (φ k + 1) hn_ge _ h_Tm_in
    have h_inf_Tm : infDist (T m) (E_sub (φ k + 1) : Set E) < ε / 2 := by
      have h_ne_E : (E_sub (φ k + 1) : Set E).Nonempty := ⟨0, (E_sub _).zero_mem⟩
      obtain ⟨e_pt, he_mem, he_dist⟩ := (infDist_lt_iff h_ne_E).mp h_inf_K₀
      have h_le := infDist_le_dist_of_mem ((E_sub (φ k + 1)).smul_mem (R : ℂ) he_mem) (x := T m)
      have h_eq : dist (T m) ((R : ℂ) • e_pt) = R * dist (((R⁻¹ : ℝ) : ℂ) • T m) e_pt := by
        calc dist (T m) ((R : ℂ) • e_pt)
            = ‖(R : ℂ) • (((R⁻¹ : ℝ) : ℂ) • T m - e_pt)‖ := by
                rw [dist_eq_norm, smul_sub, smul_smul]
                have h_cancel : (R : ℂ) * ((R⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hR_pos.ne'
                rw [h_cancel, one_smul]
          _ = R * dist (((R⁻¹ : ℝ) : ℂ) • T m) e_pt := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, dist_eq_norm]
      have h_mul : R * dist (((R⁻¹ : ℝ) : ℂ) • T m) e_pt < R * (ε / (2 * R)) :=
        mul_lt_mul_of_pos_left he_dist hR_pos
      have h_eq2 : R * (ε / (2 * R)) = ε / 2 := by field_simp [hR_pos.ne']
      linarith
    rcases Submodule.mem_map.mp hm_mem with ⟨m_sub, hm_sub_mem, rfl⟩
    let Tm_proj : E_sub (φ k + 1) := T_n (φ k + 1) m_sub
    have h_Tm_proj_mem : (Tm_proj : E) ∈ M_sub k :=
      Submodule.mem_map_of_mem (hM_flag_inv (φ k + 1) _ m_sub hm_sub_mem)
    have h_proj_dist : ‖T (m_sub : E) - (Tm_proj : E)‖ =
        infDist (T (m_sub : E)) (E_sub (φ k + 1) : Set E) := by
      dsimp [Tm_proj, T_n]
      exact hP_dist (φ k + 1) ⟨T m_sub.1, hE_step (φ k + 1) m_sub.1 m_sub.2⟩
    have h_Ty_le : infDist (T y) (M_sub k : Set E) ≤ ‖T y - T (m_sub : E)‖ +
        ‖T (m_sub : E) - (Tm_proj : E)‖ := by
      have h1 := infDist_le_dist_of_mem h_Tm_proj_mem (x := T y)
      rw [dist_eq_norm] at h1
      have h_tri : ‖T y - (Tm_proj : E)‖ ≤ ‖T y - T (m_sub : E)‖ + ‖T (m_sub : E) - (Tm_proj : E)‖ := by
        have : T y - (Tm_proj : E) = (T y - T (m_sub : E)) + (T (m_sub : E) - (Tm_proj : E)) := by abel
        rw [this]; exact norm_add_le _ _
      linarith
    have h_T_lip : ‖T y - T (m_sub : E)‖ < ε / 2 := by
      rw [← map_sub]
      have h1 : ‖T (y - m_sub.1)‖ ≤ ‖T‖ * ‖y - m_sub.1‖ := T.le_opNorm _
      have h2 : ‖y - m_sub.1‖ < ε / (2 * (‖T‖ + 1)) := by
        rw [← dist_eq_norm]
        exact lt_of_lt_of_le hm_dist (min_le_right _ _)
      have h3 : ‖T‖ * ‖y - m_sub.1‖ ≤ ‖T‖ * (ε / (2 * (‖T‖ + 1))) :=
        mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
      have h4 : ‖T‖ * (ε / (2 * (‖T‖ + 1))) < ε / 2 := by
        have : ‖T‖ < ‖T‖ + 1 := by linarith
        calc ‖T‖ * (ε / (2 * (‖T‖ + 1))) < (‖T‖ + 1) * (ε / (2 * (‖T‖ + 1))) := by gcongr
          _ = ε / 2 := by field_simp [(by positivity : 0 < ‖T‖ + 1).ne']
      linarith
    rw [h_proj_dist] at h_Ty_le
    calc infDist (T y) (M_sub k : Set E)
        ≤ ‖T y - T (m_sub : E)‖ + infDist (T (m_sub : E)) (E_sub (φ k + 1) : Set E) := h_Ty_le
      _ < ε / 2 + ε / 2 := add_lt_add h_T_lip h_inf_Tm
      _ = ε := add_halves ε
  have hw_ne : w ≠ 0 := by
    intro hw0
    have hw_away : r₀ ≤ ‖w‖ := by
      have h_ev : ∀ k, r₀ ≤ ‖T (z' (φ k))‖ := fun k => h_away _ (hz_ball (φ k + 1) (by omega))
      exact ge_of_tendsto (continuous_norm.continuousAt.tendsto.comp hw_lim)
        (Eventually.of_forall h_ev)
    rw [hw0, norm_zero] at hw_away
    linarith
  have h_key_mem : T w - μ • w ∈ M := by
    change Tendsto (fun k => infDist (T w - μ • w) (M_sub k : Set E)) atTop (𝓝 0)
    have h_unif_K := uniform_infDist_tendsto_zero K hK_comp E_sub (fun y _ => h_dense y)
    have h_Tz_dist : Tendsto (fun k => infDist (T (z' (φ k))) (E_sub (φ k + 1) : Set E))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε₁ hε₁
      obtain ⟨N₁, hN₁⟩ := h_unif_K ε₁ hε₁
      refine ⟨N₁, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
      exact hN₁ (φ k + 1) (by have h_id : k ≤ φ k := hφ_mono.id_le k; omega) _ (hz'_K (φ k))
    have h_zk_mem : ∀ k, z' (φ k) ∈ M_E (φ k + 1) (k_idx (φ k + 1) (by omega)).succ :=
      fun k => hz_mem (φ k + 1) (by omega)
    let z_sub : ∀ k, E_sub (φ k + 1) := fun k =>
      (Submodule.mem_map.mp (h_zk_mem k)).choose
    have hz_sub_mem : ∀ k, z_sub k ∈ M_flag (φ k + 1) (k_idx (φ k + 1) (by omega)).succ :=
      fun k => (Submodule.mem_map.mp (h_zk_mem k)).choose_spec.1
    have hz_sub_eq : ∀ k, ((z_sub k : E_sub (φ k + 1)) : E) = z' (φ k) :=
      fun k => (Submodule.mem_map.mp (h_zk_mem k)).choose_spec.2
    let y_seq : ∀ k, E_sub (φ k + 1) := fun k => T_n (φ k + 1) (z_sub k)
    have hy_diff : Tendsto (fun k => T (z' (φ k)) - (y_seq k : E)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have h_eq : (fun k => ‖T (z' (φ k)) - (y_seq k : E)‖) =
          (fun k => infDist (T (z' (φ k))) (E_sub (φ k + 1) : Set E)) := by
        ext k
        dsimp [y_seq, T_n]
        rw [← hz_sub_eq k]
        exact hP_dist (φ k + 1) ⟨T (z_sub k).1, hE_step (φ k + 1) (z_sub k).1 (z_sub k).2⟩
      rw [h_eq]
      exact h_Tz_dist
    have hy_lim : Tendsto (fun k => (y_seq k : E)) atTop (𝓝 w) := by
      simpa using hw_lim.sub hy_diff
    have hTy_lim : Tendsto (fun k => T (y_seq k : E)) atTop (𝓝 (T w)) :=
      T.continuous.continuousAt.tendsto.comp hy_lim
    have hTy_diff : Tendsto (fun k => T (y_seq k : E) - (T_n (φ k + 1) (y_seq k) : E))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop]
      intro ε₁ hε₁
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (h_dense (T w)) (ε₁ / 2) (half_pos hε₁)
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hTy_lim (ε₁ / 2) (half_pos hε₁)
      refine ⟨max N₁ N₂, fun k hk => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have h_dist_eq : ‖T (y_seq k : E) - (T_n (φ k + 1) (y_seq k) : E)‖ =
          infDist (T (y_seq k : E)) (E_sub (φ k + 1) : Set E) := by
        dsimp [T_n]
        exact hP_dist (φ k + 1) ⟨T (y_seq k).1, hE_step (φ k + 1) (y_seq k).1 (y_seq k).2⟩
      rw [h_dist_eq]
      have h1 := hN₁ (φ k + 1) (by
        have h_id : k ≤ φ k := hφ_mono.id_le k
        have h_le : N₁ ≤ k := le_trans (le_max_left _ _) hk
        exact Nat.le_trans h_le (Nat.le_trans h_id (Nat.le_succ _)))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg] at h1
      have h2 := hN₂ k (le_trans (le_max_right _ _) hk)
      linarith [infDist_le_infDist_add_dist (x := T (y_seq k : E)) (y := T w)
        (s := (E_sub (φ k + 1) : Set E))]
    have hTny_lim : Tendsto (fun k => (T_n (φ k + 1) (y_seq k) : E)) atTop (𝓝 (T w)) := by
      simpa using hTy_lim.sub hTy_diff
    have h_lam_y_lim : Tendsto (fun k => lam_seq (φ k) • (y_seq k : E)) atTop (𝓝 (μ • w)) :=
      hμ_lim.smul hy_lim
    have h_diff_lim : Tendsto (fun k =>
        (T_n (φ k + 1) (y_seq k) : E) - lam_seq (φ k) • (y_seq k : E))
        atTop (𝓝 (T w - μ • w)) :=
      hTny_lim.sub h_lam_y_lim
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h_diff_lim ε hε
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    have h_in_Msub : (T_n (φ k + 1) (y_seq k) : E) - lam_seq (φ k) • (y_seq k : E) ∈ M_sub k := by
      have hy_in_flag : y_seq k ∈ M_flag (φ k + 1) (k_idx (φ k + 1) (by omega)).succ :=
        hM_flag_inv (φ k + 1) _ (z_sub k) (hz_sub_mem k)
      have h_eig_k := hM_eig (φ k + 1) (k_idx (φ k + 1) (by omega)) (y_seq k) hy_in_flag
      exact Submodule.mem_map_of_mem h_eig_k
    have h_le := infDist_le_dist_of_mem h_in_Msub (x := T w - μ • w)
    have h_lt := hN k hk
    rw [dist_comm] at h_lt
    linarith
  have hM_ne_bot : M ≠ ⊥ := by
    intro h_bot
    rw [h_bot, Submodule.mem_bot] at h_key_mem
    have h_ev : Module.End.HasEigenvalue (T : Module.End ℂ E) μ :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp h_key_mem), hw_ne⟩
    exact h_eig μ h_ev
  exact ⟨M, hM_closed, hM_ne_bot, hM_ne_top, hM_inv⟩

end CyclicCase

/-- **Aronszajn-Smith Theorem**:
Every compact linear operator `T : E →L[ℂ] E` on a complex Banach space `E` of dimension at least `2`
admits a nontrivial proper closed `T`-invariant subspace. -/
theorem aronszajn_smith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (h_dim : 2 ≤ Module.rank ℂ E) (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    ∃ M : Submodule ℂ E, IsClosed (M : Set E) ∧ M ≠ ⊥ ∧ M ≠ ⊤ ∧ ∀ x ∈ M, T x ∈ M := by
  by_cases h_eig : ∃ μ : ℂ, Module.End.HasEigenvalue (T : Module.End ℂ E) μ
  · obtain ⟨μ, hμ⟩ := h_eig
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    refine ⟨Submodule.span ℂ {v}, (Submodule.span ℂ {v}).isClosed_of_finiteDimensional, ?_, ?_, ?_⟩
    · intro h_bot
      have : v ∈ (⊥ : Submodule ℂ E) := h_bot ▸ Submodule.subset_span (Set.mem_singleton v)
      exact hv.2 ((Submodule.mem_bot ℂ).mp this)
    · intro h_top
      have h_rk : Module.rank ℂ (Submodule.span ℂ {v}) ≤ 1 := by
        simpa using rank_span_le (R := ℂ) ({v} : Set E)
      rw [h_top, rank_top] at h_rk
      exact absurd (h_dim.trans h_rk) (by norm_num)
    · intro x hx
      rw [Submodule.mem_span_singleton] at hx
      rcases hx with ⟨c, rfl⟩
      have hv_eq : T v = μ • v := hv.apply_eq_smul
      rw [map_smul, hv_eq, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  push Not at h_eig
  have h_inf_dim : ¬ Module.Finite ℂ E := by
    intro h_fin
    have : Nontrivial E := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) h_dim)
    exact absurd (Module.End.exists_eigenvalue (T : Module.End ℂ E)) (by push Not; exact h_eig)
  have h_inj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have h_ev : Module.End.HasEigenvalue (T : Module.End ℂ E) 0 :=
      Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr (by simpa using hv), hv_ne⟩
    exact h_eig 0 h_ev
  have : Nontrivial E := rank_pos_iff_nontrivial.mp (lt_of_lt_of_le (by norm_num) h_dim)
  obtain ⟨x₀_raw, hx₀_ne⟩ := exists_ne (0 : E)
  let x₀ : E := (‖x₀_raw‖⁻¹ : ℝ) • x₀_raw
  have hx₀_norm : ‖x₀‖ = 1 := by
    dsimp [x₀]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne)]
  have hTx₀_ne : T x₀ ≠ 0 := fun h => by
    have := h_inj (h.trans (map_zero T).symm)
    rw [this, norm_zero] at hx₀_norm
    linarith
  let r₀ : ℝ := ‖T x₀‖ / 2
  have hr₀_pos : 0 < r₀ := div_pos (norm_pos_iff.mpr hTx₀_ne) (by norm_num)
  have hT_cont := Metric.continuousAt_iff.mp (T.continuous.continuousAt (x := x₀)) r₀ hr₀_pos
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hT_cont
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := by positivity
  have h_away : ∀ x ∈ closedBall x₀ δ, r₀ ≤ ‖T x‖ := by
    intro x hx
    rw [mem_closedBall] at hx
    have h_lt : dist x x₀ < δ₀ := lt_of_le_of_lt hx (by have := min_le_right (1 / 2) (δ₀ / 2); linarith)
    have h_Tlt : dist (T x) (T x₀) < r₀ := hδ₀ h_lt
    rw [dist_eq_norm] at h_Tlt
    have := norm_sub_norm_le (T x₀) (T x)
    rw [norm_sub_rev] at this
    dsimp [r₀] at h_Tlt ⊢
    linarith
  let E_sub : ℕ → Submodule ℂ E := fun n =>
    Submodule.span ℂ ((fun k : ℕ => (T ^ k) x₀) '' Set.Iio n)
  have hE_fin : ∀ n, FiniteDimensional ℂ (E_sub n) := fun n =>
    FiniteDimensional.span_of_finite ℂ ((Set.finite_Iio n).image _)
  have hE_mono : Monotone E_sub := by
    intro m n hmn
    apply Submodule.span_mono
    exact Set.image_mono (Set.Iio_subset_Iio hmn)
  have hE_step : ∀ n, ∀ x ∈ E_sub n, T x ∈ E_sub (n + 1) := by
    intro n x hx
    have h_sub : E_sub n ≤ (E_sub (n + 1)).comap (T : E →ₗ[ℂ] E) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, hk, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change T ((T ^ k) x₀) ∈ E_sub (n + 1)
      have h_pow : T ((T ^ k) x₀) = (T ^ (k + 1)) x₀ := by
        rw [pow_succ']
        rfl
      rw [h_pow]
      exact Submodule.subset_span ⟨k + 1, by simp only [Set.mem_Iio] at hk ⊢; omega, rfl⟩
    exact h_sub hx
  by_cases h_inv_some : ∃ n ≥ 1, ∀ x ∈ E_sub n, T x ∈ E_sub n
  · obtain ⟨n, hn, h_inv_n⟩ := h_inv_some
    have h_fin_n := hE_fin n
    refine ⟨E_sub n, (E_sub n).isClosed_of_finiteDimensional, ?_, ?_, h_inv_n⟩
    · intro h_bot
      have hx₀_mem : x₀ ∈ E_sub n :=
        Submodule.subset_span ⟨0, by simp only [Set.mem_Iio]; omega, rfl⟩
      rw [h_bot, Submodule.mem_bot] at hx₀_mem
      rw [hx₀_mem, norm_zero] at hx₀_norm
      linarith
    · intro h_top
      have : Module.Finite ℂ E := Module.Finite.equiv (LinearEquiv.ofTop (E_sub n) h_top)
      exact h_inf_dim this
  push Not at h_inv_some
  have hE_strict : ∀ n ≥ 1, E_sub n < E_sub (n + 1) := by
    intro n hn
    refine lt_of_le_of_ne (hE_mono (Nat.le_succ n)) fun h_eq => ?_
    rcases h_inv_some n hn with ⟨x, hx, hx_not⟩
    exact hx_not (h_eq ▸ hE_step n x hx)
  have hE_finrank : ∀ n : ℕ, Module.finrank ℂ (E_sub n) = n := by
    intro n
    induction n with
    | zero =>
      have h0 : E_sub 0 = ⊥ := by simp [E_sub]
      rw [h0, finrank_bot]
    | succ n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        have h1 : E_sub 1 = Submodule.span ℂ {x₀} := by
          simp [E_sub]
        rw [h1]
        exact finrank_span_singleton fun h => by rw [h, norm_zero] at hx₀_norm; linarith
      · have hn1 : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn0
        have h_lt := hE_strict n hn1
        have h_le : E_sub (n + 1) ≤ E_sub n ⊔ Submodule.span ℂ {(T ^ n) x₀} := by
          rw [Submodule.span_le]
          rintro _ ⟨k, hk, rfl⟩
          simp only [Set.mem_Iio] at hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | rfl
          · exact Submodule.mem_sup_left (Submodule.subset_span ⟨k, hk', rfl⟩)
          · exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
        have := hE_fin n
        have := hE_fin (n + 1)
        have : FiniteDimensional ℂ (Submodule.span ℂ {(T ^ n) x₀}) :=
          FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
        have h_rk_le : Module.finrank ℂ (E_sub (n + 1)) ≤ Module.finrank ℂ (E_sub n) + 1 := by
          calc Module.finrank ℂ (E_sub (n + 1))
              ≤ Module.finrank ℂ ↥(E_sub n ⊔ Submodule.span ℂ {(T ^ n) x₀}) :=
                Submodule.finrank_mono h_le
            _ ≤ Module.finrank ℂ (E_sub n) + Module.finrank ℂ (Submodule.span ℂ {(T ^ n) x₀}) := by
                have := Submodule.finrank_sup_add_finrank_inf_eq (E_sub n) (Submodule.span ℂ {(T ^ n) x₀})
                omega
            _ ≤ Module.finrank ℂ (E_sub n) + 1 := by
                have h_le1 : Module.finrank ℂ (Submodule.span ℂ {(T ^ n) x₀}) ≤ 1 := by
                  by_cases h0 : (T ^ n) x₀ = 0
                  · have h_bot : Submodule.span ℂ {(0 : E)} = ⊥ := by simp
                    rw [h0, h_bot, finrank_bot]
                    norm_num
                  · rw [finrank_span_singleton h0]
                omega
        have h_rk_lt : Module.finrank ℂ (E_sub n) < Module.finrank ℂ (E_sub (n + 1)) :=
          Submodule.finrank_lt_finrank_of_lt h_lt
        omega
  let E_inf : Submodule ℂ E := (⨆ n : ℕ, E_sub n).topologicalClosure
  by_cases hE_inf_top : E_inf = ⊤
  case neg =>
    refine ⟨E_inf, Submodule.isClosed_topologicalClosure _, ?_, hE_inf_top, ?_⟩
    · intro h_bot
      have hx₀_mem : x₀ ∈ E_inf := by
        apply Submodule.le_topologicalClosure
        exact Submodule.mem_iSup_of_mem 1 (Submodule.subset_span ⟨0, by simp, rfl⟩)
      rw [h_bot, Submodule.mem_bot] at hx₀_mem
      rw [hx₀_mem, norm_zero] at hx₀_norm
      linarith
    · intro x hx
      have h_sub : (⨆ n : ℕ, E_sub n : Submodule ℂ E) ≤ E_inf.comap (T : E →ₗ[ℂ] E) := by
        rw [iSup_le_iff]
        intro n y hy
        rw [Submodule.mem_comap]
        exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem (n + 1) (hE_step n y hy))
      have h_cl_le : E_inf ≤ E_inf.comap (T : E →ₗ[ℂ] E) :=
        Submodule.topologicalClosure_minimal _ h_sub
          ((Submodule.isClosed_topologicalClosure _).preimage T.continuous)
      exact h_cl_le hx
  have h_dense : ∀ y : E, Tendsto (fun n => infDist y (E_sub n : Set E)) atTop (𝓝 0) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hy_mem : y ∈ (E_inf : Set E) := hE_inf_top ▸ Submodule.mem_top
    rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hy_mem
    obtain ⟨z, hz_mem, hz_dist⟩ := hy_mem ε hε
    have hz_in_union : ∃ N : ℕ, z ∈ E_sub N := by
      have h_dir : Directed (· ≤ ·) E_sub := fun i j => ⟨max i j, hE_mono (le_max_left _ _), hE_mono (le_max_right _ _)⟩
      rw [SetLike.mem_coe, Submodule.mem_iSup_of_directed E_sub h_dir] at hz_mem
      exact hz_mem
    obtain ⟨N, hN⟩ := hz_in_union
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    have h_zn : z ∈ E_sub n := hE_mono hn hN
    have h1 : infDist y (E_sub n : Set E) ≤ dist y z := infDist_le_dist_of_mem h_zn
    linarith
  exact cyclic_dense_invariant T hT h_eig x₀ hx₀_norm δ r₀ hr₀_pos hδ_pos (min_le_left _ _)
    h_away E_sub rfl hE_fin hE_mono hE_step hE_finrank h_dense

end AronszajnSmith
