module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import XerjMath.FrobeniusDiffTop

/-!
# Caratheodory-Jacobi-Lie Theorem

This file formalizes the **Caratheodory-Jacobi-Lie theorem** in symplectic linear algebra and
symplectic differential geometry:

1. **Linear-algebraic Darboux extension** (`symplectic_darboux_basis_extend`): any `k` linearly
   independent vectors `v : Fin k → V` in an isotropic subspace of a finite-dimensional symplectic
   real vector space `(V, ω)` satisfy `2 * k ≤ finrank ℝ V` and extend to a symplectic Darboux
   basis `(e, f)` of `V` with `ω (e i) (e j) = 0`, `ω (f i) (f j) = 0`, and
   `ω (e i) (f j) = if i = j then 1 else 0`.
2. **Hamiltonian vector fields and Poisson involution**
   (`lieBracket_hamiltonianVF_eq_hamiltonianVF_poissonBracket`): for `C²` functions `p, q : E → ℝ`
   on a finite-dimensional symplectic vector space `(E, ω)`, the Lie bracket of their Hamiltonian
   vector fields satisfies `[X_p, X_q] = X_{ {p, q} }`. In particular, functions in Poisson
   involution (`{p_i, p_j} = 0`) have commuting Hamiltonian vector fields `[X_{p_i}, X_{p_j}] = 0`.
3. **Local canonical straightening** (`caratheodory_jacobi_lie_conjugate_chart`): for canonically
   conjugate `C³` functions `{p, q} = 1`, `X_p` and `X_q` commute and straighten via
   `FrobeniusDiffTop.frobenius_straightening_chart` to canonical coordinate directions.
-/

public section

namespace CaratheodoryJacobiLie

open Module

section SymplecticLinearAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private lemma alt_skew {ω : LinearMap.BilinForm ℝ V} (h_alt : ω.IsAlt) (x y : V) :
    ω x y = -ω y x := by
  have h := h_alt (x + y)
  simp only [map_add, LinearMap.add_apply, h_alt x, h_alt y, zero_add, add_zero] at h
  linarith

omit [FiniteDimensional ℝ V] in
private lemma bilinform_nondegenerate_on_compl {ω : LinearMap.BilinForm ℝ V}
    (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate) {e₀ f₀ : V} (h_ef : ω e₀ f₀ = 1) :
    let H : Submodule ℝ V :=
      { carrier := {x : V | ω e₀ x = 0 ∧ ω f₀ x = 0}
        add_mem' := fun hx hy => ⟨by simp [map_add, hx.1, hy.1], by simp [map_add, hx.2, hy.2]⟩
        zero_mem' := ⟨map_zero _, map_zero _⟩
        smul_mem' := fun c _ hx => ⟨by simp [map_smul, hx.1], by simp [map_smul, hx.2]⟩ }
    IsCompl (Submodule.span ℝ {e₀, f₀}) H ∧
      (ω.restrict H).IsAlt ∧ (ω.restrict H).Nondegenerate := by
  intro H
  have h_pair_indep : LinearIndependent ℝ ![e₀, f₀] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ω (∑ i : Fin 2, c i • ![e₀, f₀] i) f₀ = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h_ef, h_alt f₀, mul_zero, add_zero,
      mul_one] at h0
    have h1 : ω e₀ (∑ i : Fin 2, c i • ![e₀, f₀] i) = 0 := by rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, h_alt e₀, mul_zero, zero_add, h_ef, mul_one] at h1
    intro i
    fin_cases i
    · exact h0
    · exact h1
  have h_compl : IsCompl (Submodule.span ℝ {e₀, f₀}) H := by
    rw [isCompl_iff]
    constructor
    · rw [disjoint_iff]
      ext x
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨hxS, hxH⟩
        obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hxS
        have h1 : ω e₀ (c₀ • e₀ + c₁ • f₀) = 0 := hxH.1
        have h2 : ω f₀ (c₀ • e₀ + c₁ • f₀) = 0 := hxH.2
        simp only [map_add, map_smul, smul_eq_mul,
          h_alt e₀, mul_zero, zero_add, h_ef, mul_one, alt_skew h_alt f₀ e₀, h_alt f₀,
          add_zero] at h1 h2
        have hc0 : c₀ = 0 := by linarith
        have hc1 : c₁ = 0 := h1
        simp [hc0, hc1]
      · rintro rfl
        exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    · rw [codisjoint_iff]
      ext x
      simp only [Submodule.mem_sup, Submodule.mem_top, iff_true]
      let a : ℝ := ω x f₀
      let b : ℝ := ω e₀ x
      let y : V := x - a • e₀ - b • f₀
      refine ⟨a • e₀ + b • f₀, ?_, y, ?_, ?_⟩
      · exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ b (Submodule.subset_span (by simp)))
      · refine ⟨?_, ?_⟩
        · dsimp only [y, a, b]
          simp only [map_sub, map_smul, smul_eq_mul, h_alt e₀, mul_zero, sub_zero, h_ef, mul_one,
            sub_self]
        · dsimp only [y, a, b]
          simp only [map_sub, map_smul, smul_eq_mul, alt_skew h_alt f₀ e₀, h_ef, mul_neg, mul_one,
            h_alt f₀]
          rw [alt_skew h_alt f₀ x]
          ring
      · dsimp only [y]; abel
  refine ⟨h_compl, fun x => h_alt x.1, ⟨?_, ?_⟩⟩
  · intro x hx
    apply Subtype.ext
    apply h_nd.1 x.1
    intro y
    have hy_top : y ∈ Submodule.span ℝ {e₀, f₀} ⊔ H := by
      rw [h_compl.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hy_top
    obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hu
    have h_xu : ω x.1 (c₀ • e₀ + c₁ • f₀) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul]
      rw [alt_skew h_alt x.1 e₀, x.2.1, alt_skew h_alt x.1 f₀, x.2.2]
      ring
    have h_xz : ω x.1 z = 0 := hx ⟨z, hz⟩
    simp only [map_add, h_xu, h_xz, add_zero]
  · intro y hy
    apply Subtype.ext
    apply h_nd.2 y.1
    intro x
    have hx_top : x ∈ Submodule.span ℝ {e₀, f₀} ⊔ H := by
      rw [h_compl.codisjoint.eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_top
    obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hu
    have h_uy : ω (c₀ • e₀ + c₁ • f₀) y.1 = 0 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        y.2.1, y.2.2, mul_zero, add_zero]
    have h_zy : ω z y.1 = 0 := hy ⟨z, hz⟩
    rw [map_add, LinearMap.add_apply, h_uy, h_zy, add_zero]

private lemma exists_dual_pair_of_linearIndependent {ω : LinearMap.BilinForm ℝ V}
    (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate) {k : ℕ} {v : Fin (k + 1) → V}
    (hv : LinearIndependent ℝ v) :
    ∃ f₀ : V, ω (v 0) f₀ = 1 ∧ ∀ i : Fin k, ω (v i.succ) f₀ = 0 := by
  let ψ_sub : (Submodule.span ℝ (Set.range v)) →ₗ[ℝ] ℝ :=
    (Basis.span hv).constr ℝ (Pi.single 0 (1 : ℝ))
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℝ (Set.range v))
  let ψ : V →ₗ[ℝ] ℝ := ψ_sub.comp
    (LinearMap.linearProjOfIsCompl W (Submodule.span ℝ (Set.range v)).subtype
      (Submodule.injective_subtype _) (by simpa [Submodule.range_subtype] using hW))
  let ω_to_dual : V →ₗ[ℝ] Module.Dual ℝ V :=
    { toFun := fun x =>
        { toFun := fun y => ω x y
          map_add' := fun y₁ y₂ => map_add _ _ _
          map_smul' := fun c y => map_smul _ _ _ }
      map_add' := fun x₁ x₂ => by ext y; simp [map_add]
      map_smul' := fun c x => by ext y; simp [map_smul] }
  have h_inj : Function.Injective ω_to_dual := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply h_nd.1 x
    intro y
    have h0 : ω_to_dual x y = 0 := by rw [hx]; rfl
    exact h0
  have h_surj : Function.Surjective ω_to_dual :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp h_inj
  obtain ⟨g₀, hg₀⟩ := h_surj ψ
  refine ⟨-g₀, ?_, fun i => ?_⟩
  · have h_eval : ω g₀ (v 0) = ψ (v 0) := by
      have : ω_to_dual g₀ (v 0) = ψ (v 0) := by rw [hg₀]
      exact this
    have h_psi : ψ (v 0) = 1 := by
      dsimp only [ψ, ψ_sub]
      have h_mem : v 0 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
      rw [LinearMap.comp_apply]
      change ψ_sub (LinearMap.linearProjOfIsCompl W (Submodule.span ℝ (Set.range v)).subtype
        (Submodule.injective_subtype _) (by simpa [Submodule.range_subtype] using hW)
        ((Submodule.span ℝ (Set.range v)).subtype ⟨v 0, h_mem⟩)) = 1
      rw [LinearMap.linearProjOfIsCompl_apply_left]
      have h_b : (Basis.span hv) 0 = ⟨v 0, h_mem⟩ := Basis.span_apply hv 0
      rw [← h_b, Basis.constr_basis]
      simp
    rw [map_neg, alt_skew h_alt (v 0) g₀, neg_neg, h_eval, h_psi]
  · have h_eval : ω g₀ (v i.succ) = ψ (v i.succ) := by
      have : ω_to_dual g₀ (v i.succ) = ψ (v i.succ) := by rw [hg₀]
      exact this
    have h_psi : ψ (v i.succ) = 0 := by
      dsimp only [ψ, ψ_sub]
      have h_mem : v i.succ ∈ Submodule.span ℝ (Set.range v) :=
        Submodule.subset_span ⟨i.succ, rfl⟩
      rw [LinearMap.comp_apply]
      change ψ_sub (LinearMap.linearProjOfIsCompl W (Submodule.span ℝ (Set.range v)).subtype
        (Submodule.injective_subtype _) (by simpa [Submodule.range_subtype] using hW)
        ((Submodule.span ℝ (Set.range v)).subtype ⟨v i.succ, h_mem⟩)) = 0
      rw [LinearMap.linearProjOfIsCompl_apply_left]
      have h_b : (Basis.span hv) i.succ = ⟨v i.succ, h_mem⟩ := Basis.span_apply hv i.succ
      rw [← h_b, Basis.constr_basis]
      simp [Fin.succ_ne_zero]
    rw [map_neg, alt_skew h_alt (v i.succ) g₀, neg_neg, h_eval, h_psi]

private lemma symplectic_darboux_basis_extend_aux :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
      finrank ℝ V = d →
      ∀ {ω : LinearMap.BilinForm ℝ V}, ω.IsAlt → ω.Nondegenerate →
      ∀ {k : ℕ} {v : Fin k → V}, LinearIndependent ℝ v → (∀ i j, ω (v i) (v j) = 0) →
      ∃ (n : ℕ) (_hn : finrank ℝ V = 2 * n) (hk : k ≤ n) (e f : Fin n → V),
        LinearIndependent ℝ (Sum.elim e f) ∧
        Submodule.span ℝ (Set.range (Sum.elim e f)) = ⊤ ∧
        (∀ i : Fin k, e ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = v i) ∧
        (∀ i j, ω (e i) (e j) = 0) ∧
        (∀ i j, ω (f i) (f j) = 0) ∧
        (∀ i j, ω (e i) (f j) = if i = j then 1 else 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ hd ω h_alt h_nd k v hv_indep hv_iso
    cases k with
    | zero =>
      by_cases hd0 : d = 0
      · subst hd0
        refine ⟨0, hd, Nat.zero_le 0, Fin.elim0, Fin.elim0, ?_, ?_,
          fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        · exact linearIndependent_empty_type
        · rw [eq_top_iff]
          intro x _
          have : Subsingleton V := Module.finrank_zero_iff.mp hd
          rw [Subsingleton.elim x 0]
          exact Submodule.zero_mem _
      · have h_pos : 0 < finrank ℝ V := hd ▸ Nat.pos_of_ne_zero hd0
        have h_nontriv : Nontrivial V := finrank_pos_iff.mp h_pos
        obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
        have h_ex_f : ∃ f₀ : V, ω e₀ f₀ ≠ 0 := by
          by_contra h_all
          push Not at h_all
          exact he₀ (h_nd.1 e₀ h_all)
        obtain ⟨f₁, hf₁⟩ := h_ex_f
        let f₀ : V := (ω e₀ f₁)⁻¹ • f₁
        have h_ef : ω e₀ f₀ = 1 := by
          dsimp only [f₀]
          rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hf₁]
        obtain ⟨h_compl, hH_alt, hH_nd⟩ := bilinform_nondegenerate_on_compl h_alt h_nd h_ef
        let H : Submodule ℝ V :=
          { carrier := {x : V | ω e₀ x = 0 ∧ ω f₀ x = 0}
            add_mem' := fun hx hy => ⟨by simp [map_add, hx.1, hy.1], by simp [map_add, hx.2, hy.2]⟩
            zero_mem' := ⟨map_zero _, map_zero _⟩
            smul_mem' := fun c _ hx => ⟨by simp [map_smul, hx.1], by simp [map_smul, hx.2]⟩ }
        have h_dim_sum : finrank ℝ (Submodule.span ℝ {e₀, f₀}) + finrank ℝ H = finrank ℝ V :=
          Submodule.finrank_add_eq_of_isCompl h_compl
        have h_pair_indep : LinearIndependent ℝ ![e₀, f₀] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have h0 : ω (∑ i : Fin 2, c i • ![e₀, f₀] i) f₀ = 0 := by
            rw [hc, map_zero, LinearMap.zero_apply]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
            LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h_ef, h_alt f₀, mul_zero, add_zero,
            mul_one] at h0
          have h1 : ω e₀ (∑ i : Fin 2, c i • ![e₀, f₀] i) = 0 := by rw [hc, map_zero]
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
            smul_eq_mul, h_alt e₀, mul_zero, zero_add, h_ef, mul_one] at h1
          intro i; fin_cases i
          · exact h0
          · exact h1
        have h_dim_span : finrank ℝ (Submodule.span ℝ {e₀, f₀}) = 2 := by
          have h_eq : ({e₀, f₀} : Set V) = Set.range ![e₀, f₀] := by
            ext z; simp [Matrix.range_cons, Matrix.range_empty, or_comm]
          rw [h_eq, finrank_span_eq_card h_pair_indep, Fintype.card_fin]
        have h_dim_H : finrank ℝ H < d := by omega
        obtain ⟨n', hn', _, e', f', h_ind', h_span', _, hee', hff', hef'⟩ :=
          ih (finrank ℝ H) h_dim_H rfl hH_alt hH_nd (k := 0) (v := Fin.elim0)
            linearIndependent_empty_type (fun i => i.elim0)
        let e : Fin (n' + 1) → V := Fin.cons e₀ (fun i => (e' i : V))
        let f : Fin (n' + 1) → V := Fin.cons f₀ (fun i => (f' i : V))
        refine ⟨n' + 1, by omega, Nat.zero_le _, e, f, ?_, ?_, fun i => i.elim0, ?_, ?_, ?_⟩
        · rw [Fintype.linearIndependent_iff]
          intro c hc
          have h_sum_split : (∑ i : Fin (n' + 1), c (Sum.inl i) • e i) +
              (∑ i : Fin (n' + 1), c (Sum.inr i) • f i) = 0 := by
            simpa [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hc
          have h_in_span : c (Sum.inl 0) • e₀ + c (Sum.inr 0) • f₀ ∈ Submodule.span ℝ {e₀, f₀} :=
            Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
              (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          have h_in_H : (∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
              (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V)) ∈ H :=
            Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => H.smul_mem _ (e' i).2)
              (Submodule.sum_mem _ fun i _ => H.smul_mem _ (f' i).2)
          have h_rearr : (c (Sum.inl 0) • e₀ + c (Sum.inr 0) • f₀) +
              ((∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
                (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V))) = 0 := by
            rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h_sum_split
            dsimp only [e, f] at h_sum_split
            simp only [Fin.cons_zero, Fin.cons_succ] at h_sum_split
            abel_nf at h_sum_split ⊢
            exact h_sum_split
          have h_eq_neg : c (Sum.inl 0) • e₀ + c (Sum.inr 0) • f₀ =
              -((∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
                (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V))) :=
            eq_neg_of_add_eq_zero_left h_rearr
          have h_bot1 : c (Sum.inl 0) • e₀ + c (Sum.inr 0) • f₀ = 0 := by
            rw [← Submodule.mem_bot ℝ]
            exact h_compl.disjoint.le_bot ⟨h_in_span, by rw [h_eq_neg]; exact H.neg_mem h_in_H⟩
          have h_bot2 : (∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
              (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V)) = 0 := by
            rw [h_bot1, zero_add] at h_rearr
            exact h_rearr
          have hc0 : c (Sum.inl 0) = 0 ∧ c (Sum.inr 0) = 0 := by
            have h_sum2 : ∑ i : Fin 2, ![c (Sum.inl 0), c (Sum.inr 0)] i • ![e₀, f₀] i = 0 := by
              simpa [Fin.sum_univ_two] using h_bot1
            have hc2 := Fintype.linearIndependent_iff.mp h_pair_indep ![c (Sum.inl 0), c (Sum.inr 0)] h_sum2
            exact ⟨hc2 0, hc2 1⟩
          have hc_rest : ∀ s : Fin n' ⊕ Fin n',
              Sum.elim (fun i => c (Sum.inl i.succ)) (fun i => c (Sum.inr i.succ)) s = 0 := by
            refine Fintype.linearIndependent_iff.mp h_ind' _ ?_
            apply Subtype.ext
            simpa [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Submodule.coe_sum,
              Submodule.coe_smul_of_tower] using h_bot2
          rintro (i | i)
          · refine Fin.cases hc0.1 (fun j => hc_rest (Sum.inl j)) i
          · refine Fin.cases hc0.2 (fun j => hc_rest (Sum.inr j)) i
        · rw [eq_top_iff]
          intro x _
          have hx_top : x ∈ Submodule.span ℝ {e₀, f₀} ⊔ H := by
            rw [h_compl.codisjoint.eq_top]; exact Submodule.mem_top
          obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_top
          refine Submodule.add_mem _ ?_ ?_
          · obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hu
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
              (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
            · exact ⟨Sum.inl 0, rfl⟩
            · exact ⟨Sum.inr 0, rfl⟩
          · have hz_mem : (⟨z, hz⟩ : H) ∈ Submodule.span ℝ (Set.range (Sum.elim e' f')) := by
              rw [h_span']; exact Submodule.mem_top
            obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz_mem
            have hc' : ∑ s : Fin n' ⊕ Fin n', c s • ((Sum.elim e' f' s : H) : V) = z := by
              have := congrArg Subtype.val hc
              simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
            rw [← hc']
            refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
            rcases s with i | i
            · exact ⟨Sum.inl i.succ, rfl⟩
            · exact ⟨Sum.inr i.succ, rfl⟩
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · exact h_alt e₀
          · exact (e' j').2.1
          · rw [alt_skew h_alt]; dsimp [e]; simp [(e' i').2.1]
          · exact hee' i' j'
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · exact h_alt f₀
          · exact (f' j').2.2
          · rw [alt_skew h_alt]; dsimp [f]; simp [(f' i').2.2]
          · exact hff' i' j'
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
          · dsimp [e, f]; simpa using h_ef
          · dsimp [e, f]; simp [(f' j').2.1, (Fin.succ_ne_zero j').symm]
          · rw [alt_skew h_alt]; dsimp [e, f]; simp [(e' i').2.2]
          · dsimp [e, f]; simpa [Fin.succ_inj] using hef' i' j'
    | succ k' =>
      obtain ⟨f₀, hf0_one, hf_zero⟩ := exists_dual_pair_of_linearIndependent h_alt h_nd hv_indep
      obtain ⟨h_compl, hH_alt, hH_nd⟩ := bilinform_nondegenerate_on_compl h_alt h_nd hf0_one
      let H : Submodule ℝ V :=
        { carrier := {x : V | ω (v 0) x = 0 ∧ ω f₀ x = 0}
          add_mem' := fun hx hy => ⟨by simp [map_add, hx.1, hy.1], by simp [map_add, hx.2, hy.2]⟩
          zero_mem' := ⟨map_zero _, map_zero _⟩
          smul_mem' := fun c _ hx => ⟨by simp [map_smul, hx.1], by simp [map_smul, hx.2]⟩ }
      have h_dim_sum : finrank ℝ (Submodule.span ℝ {v 0, f₀}) + finrank ℝ H = finrank ℝ V :=
        Submodule.finrank_add_eq_of_isCompl h_compl
      have h_pair_indep : LinearIndependent ℝ ![v 0, f₀] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 : ω (∑ i : Fin 2, c i • ![v 0, f₀] i) f₀ = 0 := by
          rw [hc, map_zero, LinearMap.zero_apply]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf0_one, h_alt f₀, mul_zero,
          add_zero, mul_one] at h0
        have h1 : ω (v 0) (∑ i : Fin 2, c i • ![v 0, f₀] i) = 0 := by rw [hc, map_zero]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
          smul_eq_mul, h_alt (v 0), mul_zero, zero_add, hf0_one, mul_one] at h1
        intro i; fin_cases i
        · exact h0
        · exact h1
      have h_dim_span : finrank ℝ (Submodule.span ℝ {v 0, f₀}) = 2 := by
        have h_eq : ({v 0, f₀} : Set V) = Set.range ![v 0, f₀] := by
          ext z; simp [Matrix.range_cons, Matrix.range_empty, or_comm]
        rw [h_eq, finrank_span_eq_card h_pair_indep, Fintype.card_fin]
      have h_dim_H : finrank ℝ H < d := by omega
      let v' : Fin k' → H := fun i =>
        ⟨v i.succ, hv_iso 0 i.succ, by rw [alt_skew h_alt]; simp [hf_zero i]⟩
      have hv'_indep : LinearIndependent ℝ v' := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc_V : ∑ i : Fin k', c i • v i.succ = 0 := by
          have := congrArg Subtype.val hc
          simpa [v', Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
        have hc_full : ∑ i : Fin (k' + 1), Fin.cons (α := fun _ => ℝ) 0 c i • v i = 0 := by
          rw [Fin.sum_univ_succ]; simp [hc_V]
        have h_zero := Fintype.linearIndependent_iff.mp hv_indep (Fin.cons (α := fun _ => ℝ) 0 c) hc_full
        intro i
        simpa using h_zero i.succ
      have hv'_iso : ∀ i j, (ω.restrict H) (v' i) (v' j) = 0 := fun i j => hv_iso i.succ j.succ
      obtain ⟨n', hn', hk', e', f', h_ind', h_span', h_ext', hee', hff', hef'⟩ :=
        ih (finrank ℝ H) h_dim_H rfl hH_alt hH_nd hv'_indep hv'_iso
      let e : Fin (n' + 1) → V := Fin.cons (v 0) (fun i => (e' i : V))
      let f : Fin (n' + 1) → V := Fin.cons f₀ (fun i => (f' i : V))
      refine ⟨n' + 1, by omega, Nat.succ_le_succ hk', e, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Fintype.linearIndependent_iff]
        intro c hc
        have h_sum_split : (∑ i : Fin (n' + 1), c (Sum.inl i) • e i) +
            (∑ i : Fin (n' + 1), c (Sum.inr i) • f i) = 0 := by
          simpa [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using hc
        have h_in_span : c (Sum.inl 0) • v 0 + c (Sum.inr 0) • f₀ ∈ Submodule.span ℝ {v 0, f₀} :=
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have h_in_H : (∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
            (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V)) ∈ H :=
          Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => H.smul_mem _ (e' i).2)
            (Submodule.sum_mem _ fun i _ => H.smul_mem _ (f' i).2)
        have h_rearr : (c (Sum.inl 0) • v 0 + c (Sum.inr 0) • f₀) +
            ((∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
              (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V))) = 0 := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h_sum_split
          dsimp only [e, f] at h_sum_split
          simp only [Fin.cons_zero, Fin.cons_succ] at h_sum_split
          abel_nf at h_sum_split ⊢
          exact h_sum_split
        have h_eq_neg : c (Sum.inl 0) • v 0 + c (Sum.inr 0) • f₀ =
            -((∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
              (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V))) :=
          eq_neg_of_add_eq_zero_left h_rearr
        have h_bot1 : c (Sum.inl 0) • v 0 + c (Sum.inr 0) • f₀ = 0 := by
          rw [← Submodule.mem_bot ℝ]
          exact h_compl.disjoint.le_bot ⟨h_in_span, by rw [h_eq_neg]; exact H.neg_mem h_in_H⟩
        have h_bot2 : (∑ i : Fin n', c (Sum.inl i.succ) • (e' i : V)) +
            (∑ i : Fin n', c (Sum.inr i.succ) • (f' i : V)) = 0 := by
          rw [h_bot1, zero_add] at h_rearr
          exact h_rearr
        have hc0 : c (Sum.inl 0) = 0 ∧ c (Sum.inr 0) = 0 := by
          have h_sum2 : ∑ i : Fin 2, ![c (Sum.inl 0), c (Sum.inr 0)] i • ![v 0, f₀] i = 0 := by
            simpa [Fin.sum_univ_two] using h_bot1
          have hc2 := Fintype.linearIndependent_iff.mp h_pair_indep ![c (Sum.inl 0), c (Sum.inr 0)] h_sum2
          exact ⟨hc2 0, hc2 1⟩
        have hc_rest : ∀ s : Fin n' ⊕ Fin n',
            Sum.elim (fun i => c (Sum.inl i.succ)) (fun i => c (Sum.inr i.succ)) s = 0 := by
          refine Fintype.linearIndependent_iff.mp h_ind' _ ?_
          apply Subtype.ext
          simpa [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Submodule.coe_sum,
            Submodule.coe_smul_of_tower] using h_bot2
        rintro (i | i)
        · refine Fin.cases hc0.1 (fun j => hc_rest (Sum.inl j)) i
        · refine Fin.cases hc0.2 (fun j => hc_rest (Sum.inr j)) i
      · rw [eq_top_iff]
        intro x _
        have hx_top : x ∈ Submodule.span ℝ {v 0, f₀} ⊔ H := by
          rw [h_compl.codisjoint.eq_top]; exact Submodule.mem_top
        obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hx_top
        refine Submodule.add_mem _ ?_ ?_
        · obtain ⟨c₀, c₁, rfl⟩ := Submodule.mem_span_pair.mp hu
          refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
            (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
          · exact ⟨Sum.inl 0, rfl⟩
          · exact ⟨Sum.inr 0, rfl⟩
        · have hz_mem : (⟨z, hz⟩ : H) ∈ Submodule.span ℝ (Set.range (Sum.elim e' f')) := by
            rw [h_span']; exact Submodule.mem_top
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hz_mem
          have hc' : ∑ s : Fin n' ⊕ Fin n', c s • ((Sum.elim e' f' s : H) : V) = z := by
            have := congrArg Subtype.val hc
            simpa [Submodule.coe_sum, Submodule.coe_smul_of_tower] using this
          rw [← hc']
          refine Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          rcases s with i | i
          · exact ⟨Sum.inl i.succ, rfl⟩
          · exact ⟨Sum.inr i.succ, rfl⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · have h_eq := congrArg Subtype.val (h_ext' j)
          change Fin.cons (α := fun _ => V) (v 0) (fun i => (e' i : V))
            (Fin.succ ⟨j.1, Nat.lt_of_lt_of_le j.2 hk'⟩) = v j.succ
          rw [Fin.cons_succ]
          exact h_eq
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · exact h_alt (v 0)
        · exact (e' j').2.1
        · rw [alt_skew h_alt]; dsimp [e]; simp [(e' i').2.1]
        · exact hee' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · exact h_alt f₀
        · exact (f' j').2.2
        · rw [alt_skew h_alt]; dsimp [f]; simp [(f' i').2.2]
        · exact hff' i' j'
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
        · dsimp [e, f]; simpa using hf0_one
        · dsimp [e, f]; simp [(f' j').2.1, (Fin.succ_ne_zero j').symm]
        · rw [alt_skew h_alt]; dsimp [e, f]; simp [(e' i').2.2]
        · dsimp [e, f]; simpa [Fin.succ_inj] using hef' i' j'

/-- **Linear-algebraic Caratheodory-Jacobi-Lie / Darboux basis extension theorem**:
any `k` linearly independent vectors `v : Fin k → V` in an isotropic subspace of a
finite-dimensional symplectic real vector space `(V, ω)` satisfy `2 * k ≤ finrank ℝ V`
and extend to a symplectic Darboux basis `(e, f)` of `V`. -/
theorem symplectic_darboux_basis_extend {ω : LinearMap.BilinForm ℝ V}
    (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate) {k : ℕ} {v : Fin k → V}
    (hv_indep : LinearIndependent ℝ v) (hv_iso : ∀ i j, ω (v i) (v j) = 0) :
    ∃ (n : ℕ) (_hn : finrank ℝ V = 2 * n) (hk : k ≤ n) (e f : Fin n → V),
      LinearIndependent ℝ (Sum.elim e f) ∧
      Submodule.span ℝ (Set.range (Sum.elim e f)) = ⊤ ∧
      (∀ i : Fin k, e ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = v i) ∧
      (∀ i j, ω (e i) (e j) = 0) ∧
      (∀ i j, ω (f i) (f j) = 0) ∧
      (∀ i j, ω (e i) (f j) = if i = j then 1 else 0) :=
  symplectic_darboux_basis_extend_aux (finrank ℝ V) rfl h_alt h_nd hv_indep hv_iso

end SymplecticLinearAlgebra

section HamiltonianVectorFields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a finite-dimensional real normed space `E`, a nondegenerate alternating bilinear form `ω`
induces a continuous linear equivalence `E ≃L[ℝ] (E →L[ℝ] ℝ)` sending `w ↦ (v ↦ ω v w)`. -/
@[expose]
noncomputable def symplecticDualEquiv (ω : LinearMap.BilinForm ℝ E) (h_nd : ω.Nondegenerate) :
    E ≃L[ℝ] (E →L[ℝ] ℝ) :=
  let toFun : E →ₗ[ℝ] (E →L[ℝ] ℝ) :=
    { toFun := fun w => (ω.flip w).toContinuousLinearMap
      map_add' := fun w₁ w₂ => by ext v; simp [map_add]
      map_smul' := fun c w => by ext v; simp [map_smul] }
  have h_inj : Function.Injective toFun := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    apply h_nd.2 w
    intro v
    have h0 : toFun w v = 0 := by rw [hw]; rfl
    exact h0
  have h_finrank : finrank ℝ E = finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← Subspace.dual_finrank_eq (K := ℝ) (V := E)]
    let e : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ) :=
      { toFun := LinearMap.toContinuousLinearMap
        invFun := ContinuousLinearMap.toLinearMap
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  have h_surj : Function.Surjective toFun :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_finrank).mp h_inj
  (LinearEquiv.ofBijective toFun ⟨h_inj, h_surj⟩).toContinuousLinearEquiv

@[simp]
lemma symplecticDualEquiv_apply (ω : LinearMap.BilinForm ℝ E) (h_nd : ω.Nondegenerate)
    (w v : E) : symplecticDualEquiv ω h_nd w v = ω v w := rfl

/-- The **Hamiltonian vector field** `X_p` of a function `p : E → ℝ` with respect to a
symplectic form `ω`, characterized by `ω v (X_p x) = fderiv ℝ p x v` for all `v : E`. -/
@[expose]
noncomputable def hamiltonianVF (ω : LinearMap.BilinForm ℝ E) (h_nd : ω.Nondegenerate)
    (p : E → ℝ) (x : E) : E :=
  (symplecticDualEquiv ω h_nd).symm (fderiv ℝ p x)

lemma hamiltonianVF_spec (ω : LinearMap.BilinForm ℝ E) (h_nd : ω.Nondegenerate)
    (p : E → ℝ) (x v : E) :
    ω v (hamiltonianVF ω h_nd p x) = fderiv ℝ p x v := by
  have h := congrArg (fun (f : E →L[ℝ] ℝ) => f v)
    ((symplecticDualEquiv ω h_nd).apply_symm_apply (fderiv ℝ p x))
  rw [← symplecticDualEquiv_apply ω h_nd]
  exact h

lemma hamiltonianVF_contDiffAt {ω : LinearMap.BilinForm ℝ E} (h_nd : ω.Nondegenerate)
    {p : E → ℝ} {x₀ : E} {n : ℕ} (hp : ContDiffAt ℝ (n + 1 : ℕ) p x₀) :
    ContDiffAt ℝ n (hamiltonianVF ω h_nd p) x₀ := by
  have h_fderiv : ContDiffAt ℝ n (fderiv ℝ p) x₀ := hp.fderiv_right (le_refl _)
  exact (symplecticDualEquiv ω h_nd).symm.toContinuousLinearMap.contDiff.contDiffAt.comp x₀ h_fderiv

/-- The **Poisson bracket** `{p, q}` of two functions `p, q : E → ℝ` with respect to a
symplectic form `ω`, defined by `{p, q} x = ω (X_p x) (X_q x)`. -/
@[expose]
noncomputable def poissonBracket (ω : LinearMap.BilinForm ℝ E) (h_nd : ω.Nondegenerate)
    (p q : E → ℝ) (x : E) : ℝ :=
  ω (hamiltonianVF ω h_nd p x) (hamiltonianVF ω h_nd q x)

lemma poissonBracket_eq_fderiv (ω : LinearMap.BilinForm ℝ E) (h_nd : ω.Nondegenerate)
    (p q : E → ℝ) (x : E) :
    poissonBracket ω h_nd p q x = fderiv ℝ q x (hamiltonianVF ω h_nd p x) :=
  hamiltonianVF_spec ω h_nd q x (hamiltonianVF ω h_nd p x)

lemma poissonBracket_antisymm (ω : LinearMap.BilinForm ℝ E) (h_alt : ω.IsAlt)
    (h_nd : ω.Nondegenerate) (p q : E → ℝ) (x : E) :
    poissonBracket ω h_nd p q x = -poissonBracket ω h_nd q p x :=
  alt_skew h_alt _ _

lemma poissonBracket_contDiffAt {ω : LinearMap.BilinForm ℝ E} (h_nd : ω.Nondegenerate)
    {p q : E → ℝ} {x₀ : E} {n : ℕ}
    (hp : ContDiffAt ℝ (n + 1 : ℕ) p x₀) (hq : ContDiffAt ℝ (n + 1 : ℕ) q x₀) :
    ContDiffAt ℝ n (poissonBracket ω h_nd p q) x₀ := by
  have hXp : ContDiffAt ℝ n (hamiltonianVF ω h_nd p) x₀ := hamiltonianVF_contDiffAt h_nd hp
  have h_dq : ContDiffAt ℝ n (fderiv ℝ q) x₀ := hq.fderiv_right (le_refl _)
  have h_eval : ContDiffAt ℝ n (fun x => fderiv ℝ q x (hamiltonianVF ω h_nd p x)) x₀ :=
    h_dq.clm_apply hXp
  have h_pb_eq : poissonBracket ω h_nd p q = fun x => fderiv ℝ q x (hamiltonianVF ω h_nd p x) := by
    ext x; exact poissonBracket_eq_fderiv ω h_nd p q x
  rw [h_pb_eq]
  exact h_eval

/-- **Jacobi-Lie identity for Hamiltonian vector fields**: for `C²` functions `p, q : E → ℝ`,
the Lie bracket of their Hamiltonian vector fields equals the Hamiltonian vector field of their
Poisson bracket: `[X_p, X_q] = X_{ {p, q} }`. -/
theorem lieBracket_hamiltonianVF_eq_hamiltonianVF_poissonBracket
    {ω : LinearMap.BilinForm ℝ E} (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate)
    {p q : E → ℝ} {x₀ : E} (hp : ContDiffAt ℝ 2 p x₀) (hq : ContDiffAt ℝ 2 q x₀) :
    VectorField.lieBracket ℝ (hamiltonianVF ω h_nd p) (hamiltonianVF ω h_nd q) x₀ =
      hamiltonianVF ω h_nd (poissonBracket ω h_nd p q) x₀ := by
  apply eq_of_sub_eq_zero
  apply h_nd.2
  intro v
  rw [map_sub, sub_eq_zero]
  rw [hamiltonianVF_spec ω h_nd (poissonBracket ω h_nd p q) x₀ v]
  let Xp := hamiltonianVF ω h_nd p
  let Xq := hamiltonianVF ω h_nd q
  have hXp_diff : DifferentiableAt ℝ Xp x₀ :=
    (hamiltonianVF_contDiffAt h_nd hp (n := 1)).differentiableAt one_ne_zero
  have hXq_diff : DifferentiableAt ℝ Xq x₀ :=
    (hamiltonianVF_contDiffAt h_nd hq (n := 1)).differentiableAt one_ne_zero
  have h_dp_diff : DifferentiableAt ℝ (fderiv ℝ p) x₀ :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_dq_diff : DifferentiableAt ℝ (fderiv ℝ q) x₀ :=
    (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h_symm_p : fderiv ℝ (fderiv ℝ p) x₀ (Xq x₀) v = fderiv ℝ (fderiv ℝ p) x₀ v (Xq x₀) :=
    (hp.isSymmSndFDerivAt (by simp)).eq (Xq x₀) v
  have h_symm_q : fderiv ℝ (fderiv ℝ q) x₀ (Xp x₀) v = fderiv ℝ (fderiv ℝ q) x₀ v (Xp x₀) :=
    (hq.isSymmSndFDerivAt (by simp)).eq (Xp x₀) v
  let ωv : E →L[ℝ] ℝ := (ω v).toContinuousLinearMap
  have h_ωv_Xq : ωv (fderiv ℝ Xq x₀ (Xp x₀)) = fderiv ℝ (fderiv ℝ q) x₀ (Xp x₀) v := by
    have h_comp : fderiv ℝ (fun x => ωv (Xq x)) x₀ = ωv.comp (fderiv ℝ Xq x₀) :=
      (ωv.hasFDerivAt.comp x₀ hXq_diff.hasFDerivAt).fderiv
    have h_eq : (fun x => ωv (Xq x)) = (fun x => fderiv ℝ q x v) := by
      ext x; exact hamiltonianVF_spec ω h_nd q x v
    have h_eval : fderiv ℝ (fun x => fderiv ℝ q x v) x₀ =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ q) x₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x₀ h_dq_diff.hasFDerivAt).fderiv
    have h1 : ωv (fderiv ℝ Xq x₀ (Xp x₀)) = fderiv ℝ (fun x => ωv (Xq x)) x₀ (Xp x₀) := by
      rw [h_comp]; rfl
    rw [h1, h_eq, h_eval]; rfl
  have h_ωv_Xp : ωv (fderiv ℝ Xp x₀ (Xq x₀)) = fderiv ℝ (fderiv ℝ p) x₀ (Xq x₀) v := by
    have h_comp : fderiv ℝ (fun x => ωv (Xp x)) x₀ = ωv.comp (fderiv ℝ Xp x₀) :=
      (ωv.hasFDerivAt.comp x₀ hXp_diff.hasFDerivAt).fderiv
    have h_eq : (fun x => ωv (Xp x)) = (fun x => fderiv ℝ p x v) := by
      ext x; exact hamiltonianVF_spec ω h_nd p x v
    have h_eval : fderiv ℝ (fun x => fderiv ℝ p x v) x₀ =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ p) x₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x₀ h_dp_diff.hasFDerivAt).fderiv
    have h1 : ωv (fderiv ℝ Xp x₀ (Xq x₀)) = fderiv ℝ (fun x => ωv (Xp x)) x₀ (Xq x₀) := by
      rw [h_comp]; rfl
    rw [h1, h_eq, h_eval]; rfl
  have h_lhs : ω v (VectorField.lieBracket ℝ Xp Xq x₀) =
      fderiv ℝ (fderiv ℝ q) x₀ (Xp x₀) v - fderiv ℝ (fderiv ℝ p) x₀ (Xq x₀) v := by
    change ωv (fderiv ℝ Xq x₀ (Xp x₀) - fderiv ℝ Xp x₀ (Xq x₀)) = _
    rw [map_sub, h_ωv_Xq, h_ωv_Xp]
  have h_pb_eq : poissonBracket ω h_nd p q = fun x => fderiv ℝ q x (Xp x) := by
    ext x; exact poissonBracket_eq_fderiv ω h_nd p q x
  have h_rhs_deriv : fderiv ℝ (poissonBracket ω h_nd p q) x₀ v =
      fderiv ℝ (fderiv ℝ q) x₀ v (Xp x₀) + fderiv ℝ q x₀ (fderiv ℝ Xp x₀ v) := by
    rw [h_pb_eq]
    have h_clm := h_dq_diff.hasFDerivAt.clm_apply hXp_diff.hasFDerivAt
    rw [h_clm.fderiv]
    simp [add_comm]
  let ωXq : E →L[ℝ] ℝ := (ω (Xq x₀)).toContinuousLinearMap
  have h_second_term : fderiv ℝ q x₀ (fderiv ℝ Xp x₀ v) = -fderiv ℝ (fderiv ℝ p) x₀ (Xq x₀) v := by
    rw [← hamiltonianVF_spec ω h_nd q x₀ (fderiv ℝ Xp x₀ v), alt_skew h_alt]
    have h_comp : fderiv ℝ (fun x => ωXq (Xp x)) x₀ = ωXq.comp (fderiv ℝ Xp x₀) :=
      (ωXq.hasFDerivAt.comp x₀ hXp_diff.hasFDerivAt).fderiv
    have h_eq : (fun x => ωXq (Xp x)) = (fun x => fderiv ℝ p x (Xq x₀)) := by
      ext x; exact hamiltonianVF_spec ω h_nd p x (Xq x₀)
    have h_eval : fderiv ℝ (fun x => fderiv ℝ p x (Xq x₀)) x₀ =
        (ContinuousLinearMap.apply ℝ ℝ (Xq x₀)).comp (fderiv ℝ (fderiv ℝ p) x₀) :=
      ((ContinuousLinearMap.apply ℝ ℝ (Xq x₀)).hasFDerivAt.comp x₀ h_dp_diff.hasFDerivAt).fderiv
    have h1 : ω (Xq x₀) (fderiv ℝ Xp x₀ v) = fderiv ℝ (fun x => ωXq (Xp x)) x₀ v := by
      change ωXq (fderiv ℝ Xp x₀ v) = _; rw [h_comp]; rfl
    rw [h1, h_eq, h_eval]
    change -(fderiv ℝ (fderiv ℝ p) x₀ v (Xq x₀)) = _
    rw [h_symm_p]
  rw [h_lhs, h_rhs_deriv, h_symm_q, h_second_term]
  ring

/-- If `{p, q}` is constant (in particular `0`) in a neighborhood of `x₀`, then the Hamiltonian
vector fields `X_p` and `X_q` commute at `x₀`: `[X_p, X_q] x₀ = 0`. -/
theorem commute_hamiltonianVF_of_poissonBracket_const
    {ω : LinearMap.BilinForm ℝ E} (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate)
    {p q : E → ℝ} {x₀ : E} {c : ℝ}
    (hp : ContDiffAt ℝ 2 p x₀) (hq : ContDiffAt ℝ 2 q x₀)
    (h_const : ∀ᶠ x in nhds x₀, poissonBracket ω h_nd p q x = c) :
    VectorField.lieBracket ℝ (hamiltonianVF ω h_nd p) (hamiltonianVF ω h_nd q) x₀ = 0 := by
  rw [lieBracket_hamiltonianVF_eq_hamiltonianVF_poissonBracket h_alt h_nd hp hq]
  have h_deriv : fderiv ℝ (poissonBracket ω h_nd p q) x₀ = 0 := by
    have h_ev : poissonBracket ω h_nd p q =ᶠ[nhds x₀] fun _ => c := h_const
    rw [h_ev.fderiv_eq]
    simp
  simp [hamiltonianVF, h_deriv]

/-- For `k` functions `p : Fin k → E → ℝ` with linearly independent differentials at `x₀` and
pairwise vanishing Poisson brackets `{p_i, p_j} x₀ = 0`, their Hamiltonian vector fields
`X_{p_i}(x₀)` are linearly independent, isotropic for `ω`, satisfy `2 * k ≤ finrank ℝ E`, and
extend to a symplectic Darboux basis of `(E, ω)`. -/
theorem hamiltonianVF_darboux_extend_of_involutive
    {ω : LinearMap.BilinForm ℝ E} (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate)
    {k : ℕ} {p : Fin k → E → ℝ} {x₀ : E}
    (hp_indep : LinearIndependent ℝ (fun i => fderiv ℝ (p i) x₀))
    (hp_inv : ∀ i j, poissonBracket ω h_nd (p i) (p j) x₀ = 0) :
    ∃ (n : ℕ) (_hn : finrank ℝ E = 2 * n) (hk : k ≤ n) (e f : Fin n → E),
      LinearIndependent ℝ (Sum.elim e f) ∧
      Submodule.span ℝ (Set.range (Sum.elim e f)) = ⊤ ∧
      (∀ i : Fin k, e ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ = hamiltonianVF ω h_nd (p i) x₀) ∧
      (∀ i j, ω (e i) (e j) = 0) ∧
      (∀ i j, ω (f i) (f j) = 0) ∧
      (∀ i j, ω (e i) (f j) = if i = j then 1 else 0) := by
  have h_vf_indep : LinearIndependent ℝ (fun i => hamiltonianVF ω h_nd (p i) x₀) := by
    have h_eq : (fun i => hamiltonianVF ω h_nd (p i) x₀) =
        fun i => ((symplecticDualEquiv ω h_nd).symm : (E →L[ℝ] ℝ) →ₗ[ℝ] E) (fderiv ℝ (p i) x₀) := rfl
    rw [h_eq]
    exact hp_indep.map' _ ((symplecticDualEquiv ω h_nd).symm.toLinearEquiv.ker)
  exact symplectic_darboux_basis_extend h_alt h_nd h_vf_indep hp_inv

end HamiltonianVectorFields

section CaratheodoryJacobiLieCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Caratheodory-Jacobi-Lie local canonical straightening** (rank-2 Darboux conjugate pair):
given `C³` functions `p, q : E → ℝ` on a finite-dimensional symplectic vector space `(E, ω)` that
are locally canonically conjugate (`{p, q} = 1` near `x₀`), their Hamiltonian vector fields
`X_p, X_q` commute near `x₀`, are linearly independent at `x₀`, and admit a local `C¹`-diffeomorphic
chart `ψ : ℝ × ℝ × W ≃ E` around `(0, 0, 0) ↔ x₀` straightening `X_p` and `X_q` to the first two
coordinate vector fields `∂/∂u` and `∂/∂v`. -/
theorem caratheodory_jacobi_lie_conjugate_chart
    {ω : LinearMap.BilinForm ℝ E} (h_alt : ω.IsAlt) (h_nd : ω.Nondegenerate)
    {p q : E → ℝ} {x₀ : E}
    (hp : ContDiffAt ℝ 3 p x₀) (hq : ContDiffAt ℝ 3 q x₀)
    (h_conj : ∀ᶠ z in nhds x₀, poissonBracket ω h_nd p q z = 1) :
    ∃ (W : Submodule ℝ E) (L : (ℝ × ℝ × W) ≃L[ℝ] E)
      (ψ : ℝ × ℝ × W → E) (ψ_inv : E → ℝ × ℝ × W),
      ψ (0, 0, 0) = x₀ ∧ ψ_inv x₀ = (0, 0, 0) ∧
      HasStrictFDerivAt ψ (L : (ℝ × ℝ × W) →L[ℝ] E) (0, 0, 0) ∧
      HasStrictFDerivAt ψ_inv (L.symm : E →L[ℝ] (ℝ × ℝ × W)) x₀ ∧
      (∀ᶠ z in nhds x₀, ψ (ψ_inv z) = z) ∧
      (∀ᶠ uvw in nhds (0, 0, 0), ψ_inv (ψ uvw) = uvw) ∧
      (∀ᶠ uvw : ℝ × ℝ × W in nhds (0, 0, 0),
        HasDerivAt (fun u => ψ (u, uvw.2.1, uvw.2.2)) (hamiltonianVF ω h_nd p (ψ uvw)) uvw.1 ∧
        HasDerivAt (fun v => ψ (uvw.1, v, uvw.2.2)) (hamiltonianVF ω h_nd q (ψ uvw)) uvw.2.1) := by
  have hXp : ContDiffAt ℝ 2 (hamiltonianVF ω h_nd p) x₀ :=
    hamiltonianVF_contDiffAt h_nd (n := 2) hp
  have hXq : ContDiffAt ℝ 2 (hamiltonianVF ω h_nd q) x₀ :=
    hamiltonianVF_contDiffAt h_nd (n := 2) hq
  have hp2 : ∀ᶠ z in nhds x₀, ContDiffAt ℝ 2 p z :=
    (hp.of_le (by norm_num)).eventually (by norm_num)
  have hq2 : ∀ᶠ z in nhds x₀, ContDiffAt ℝ 2 q z :=
    (hq.of_le (by norm_num)).eventually (by norm_num)
  have h_bracket : ∀ᶠ z in nhds x₀,
      VectorField.lieBracket ℝ (hamiltonianVF ω h_nd p) (hamiltonianVF ω h_nd q) z = 0 := by
    have h_conj_ev : ∀ᶠ z in nhds x₀, ∀ᶠ y in nhds z, poissonBracket ω h_nd p q y = 1 :=
      eventually_eventually_nhds.mpr h_conj
    filter_upwards [hp2, hq2, h_conj_ev] with z hpz hqz hcz
    exact commute_hamiltonianVF_of_poissonBracket_const h_alt h_nd hpz hqz hcz
  have h_conj_x₀ : ω (hamiltonianVF ω h_nd p x₀) (hamiltonianVF ω h_nd q x₀) = 1 :=
    h_conj.self_of_nhds
  have h_indep : LinearIndependent ℝ ![hamiltonianVF ω h_nd p x₀, hamiltonianVF ω h_nd q x₀] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ω (∑ i : Fin 2, c i • ![hamiltonianVF ω h_nd p x₀, hamiltonianVF ω h_nd q x₀] i)
        (hamiltonianVF ω h_nd q x₀) = 0 := by
      rw [hc, map_zero, LinearMap.zero_apply]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, h_conj_x₀,
      h_alt (hamiltonianVF ω h_nd q x₀), mul_zero, add_zero, mul_one] at h0
    have h1 : ω (hamiltonianVF ω h_nd p x₀)
        (∑ i : Fin 2, c i • ![hamiltonianVF ω h_nd p x₀, hamiltonianVF ω h_nd q x₀] i) = 0 := by
      rw [hc, map_zero]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      smul_eq_mul, h_alt (hamiltonianVF ω h_nd p x₀), mul_zero, zero_add, h_conj_x₀,
      mul_one] at h1
    intro i; fin_cases i
    · exact h0
    · exact h1
  exact FrobeniusDiffTop.frobenius_straightening_chart hXp hXq h_bracket h_indep

end CaratheodoryJacobiLieCoordinates

end CaratheodoryJacobiLie