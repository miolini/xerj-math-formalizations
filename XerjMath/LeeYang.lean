module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Complex.Basic

/-!
# Lee–Yang Circle Theorem

This file formalizes the **Lee–Yang circle theorem** via **Asano's contraction lemma**:

* `LeeYang.evalMultilinear`: evaluation of a multilinear polynomial `c : Finset ι → ℂ` at `z : ι → ℂ`.
* `LeeYang.asano_contraction`: **Asano's contraction lemma**: if `A + B z₁ + C z₂ + D z₁ z₂ ≠ 0`
  for all `‖z₁‖ < 1` and `‖z₂‖ < 1`, then `A + D z ≠ 0` for all `‖z‖ < 1`.
* `LeeYang.isingPoly`: the multivariate Ising partition polynomial
  `P(z) = ∑ S : Finset (Fin n), (∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)) * ∏ i ∈ S, z i`.
* `LeeYang.lee_yang_multivariate`: for any symmetric `a : Fin n → Fin n → ℝ` with `|a i j| ≤ 1`,
  `isingPoly a z ≠ 0` whenever `∀ i, ‖z i‖ < 1`.
* `LeeYang.lee_yang_circle`: for the univariate specialization `z ↦ isingPoly a (fun _ => z)`,
  every root `z : ℂ` lies on the unit circle `‖z‖ = 1`.
* `LeeYang.lee_yang_ising_multivariate` / `LeeYang.lee_yang_ising_circle`: specialization to
  ferromagnetic couplings `J i j ≥ 0` with `a i j = Real.exp (-2 * J i j)`.
-/

namespace LeeYang

/-- Evaluation of a multilinear polynomial with coefficient function `c : Finset ι → ℂ`
at `z : ι → ℂ`. -/
noncomputable def evalMultilinear {ι : Type*} [Fintype ι] (c : Finset ι → ℂ) (z : ι → ℂ) : ℂ :=
  ∑ S : Finset ι, c S * ∏ i ∈ S, z i

/-- A multilinear polynomial is non-vanishing on the open unit polydisk. -/
def NonVanishingOnOpenPolydisk {ι : Type*} [Fintype ι] (c : Finset ι → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) → evalMultilinear c z ≠ 0

/-- **Asano's contraction lemma (4-coefficient form)**:
if `A + B z₁ + C z₂ + D z₁ z₂ ≠ 0` for all `‖z₁‖ < 1` and `‖z₂‖ < 1`,
then `A + D z ≠ 0` for all `‖z‖ < 1`. -/
theorem asano_contraction {A B C D : ℂ}
    (h : ∀ z₁ z₂ : ℂ, ‖z₁‖ < 1 → ‖z₂‖ < 1 → A + B * z₁ + C * z₂ + D * z₁ * z₂ ≠ 0) :
    ∀ z : ℂ, ‖z‖ < 1 → A + D * z ≠ 0 := by
  intro z hz had
  by_cases hD : D = 0
  · have hA : A = 0 := by simpa [hD] using had
    have h0 := h 0 0 (by norm_num) (by norm_num)
    simp [hA, hD] at h0
  · have hA : A = -D * z := by
      linear_combination had
    let q : Polynomial ℂ := Polynomial.C D * Polynomial.X ^ 2 +
      Polynomial.C (B + C) * Polynomial.X + Polynomial.C A
    have hdeg : q.natDegree = 2 := by
      have h1 : (Polynomial.C D * Polynomial.X ^ 2 + Polynomial.C (B + C) * Polynomial.X).natDegree = 2 := by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
        · simp [Polynomial.natDegree_C_mul_X_pow _ _ hD]
        · rw [Polynomial.natDegree_C_mul_X_pow _ _ hD, ← pow_one Polynomial.X]
          exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ 1) (by norm_num)
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact h1
      · rw [h1, Polynomial.natDegree_C]
        norm_num
    have hroots : q.roots.card = 2 := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hdeg]
    obtain ⟨w₁, w₂, hlist⟩ : ∃ w₁ w₂ : ℂ, q.roots = {w₁, w₂} := by
      have hcard := hroots
      rcases Multiset.card_eq_two.mp hcard with ⟨w₁, w₂, hw⟩
      exact ⟨w₁, w₂, hw⟩
    have hsplits : q = Polynomial.C D * (Polynomial.X - Polynomial.C w₁) * (Polynomial.X - Polynomial.C w₂) := by
      have hs := IsAlgClosed.splits q
      have hprod := hs.eq_prod_roots
      rw [hlist] at hprod
      have hlead : q.leadingCoeff = D := by
        rw [Polynomial.leadingCoeff, hdeg]
        simp [q, Polynomial.coeff_X_pow]
      rw [hlead] at hprod
      simpa [mul_assoc] using hprod
    have hconst : D * w₁ * w₂ = A := by
      have := congrArg (fun p : Polynomial ℂ => p.coeff 0) hsplits
      simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_zero,
      Polynomial.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Polynomial.coeff_sub, Polynomial.coeff_X_zero] at this
      have hx2 : (Polynomial.X ^ 2 : Polynomial ℂ).coeff 0 = 0 := by simp
      rw [hx2] at this
      linear_combination -this
    have hprod_eq : w₁ * w₂ = -z := by
      apply mul_left_cancel₀ hD
      rw [← mul_assoc, hconst, hA, mul_neg, neg_mul]
    have hnorm_prod : ‖w₁‖ * ‖w₂‖ < 1 := by
      rw [← norm_mul, hprod_eq, norm_neg]
      exact hz
    have hlt : ‖w₁‖ < 1 ∨ ‖w₂‖ < 1 := by
      by_contra hge
      push Not at hge
      have h1 : 1 ≤ ‖w₁‖ * ‖w₂‖ := one_le_mul_of_one_le_of_one_le hge.1 hge.2
      linarith
    have heval_zero : ∀ w ∈ q.roots, A + B * w + C * w + D * w * w = 0 := by
      intro w hw
      have hne0 : q ≠ 0 := by
        intro hq0
        rw [hq0, Polynomial.natDegree_zero] at hdeg
        norm_num at hdeg
      have hroot : q.IsRoot w := (Polynomial.mem_roots hne0).mp hw
      simp only [Polynomial.IsRoot, q, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hroot
      linear_combination hroot
    rcases hlt with hw₁ | hw₂
    · exact h w₁ w₁ hw₁ hw₁ (heval_zero w₁ (by simp [hlist]))
    · exact h w₂ w₂ hw₂ hw₂ (heval_zero w₂ (by simp [hlist]))

private def pairCoeff (a : ℝ) : Finset (Fin 2) → ℂ :=
  fun S => if S = ∅ ∨ S = Finset.univ then 1 else (a : ℂ)

private lemma pairCoeff_nonVanishing {a : ℝ} (ha : |a| ≤ 1) :
    NonVanishingOnOpenPolydisk (pairCoeff a) := by
  intro z hz
  have hz0 : ‖z 0‖ < 1 := hz 0
  have hz1 : ‖z 1‖ < 1 := hz 1
  have heval : evalMultilinear (pairCoeff a) z =
      1 + (a : ℂ) * z 0 + (a : ℂ) * z 1 + z 0 * z 1 := by
    unfold evalMultilinear pairCoeff
    have huniv : (Finset.univ : Finset (Finset (Fin 2))) =
        {∅, {0}, {1}, {0, 1}} := by decide
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have h01 : ({0, 1} : Finset (Fin 2)) = Finset.univ := by decide
    have h0ne1 : ({0} : Finset (Fin 2)) ≠ ∅ ∧ ({0} : Finset (Fin 2)) ≠ Finset.univ := by decide
    have h1ne0 : ({1} : Finset (Fin 2)) ≠ ∅ ∧ ({1} : Finset (Fin 2)) ≠ Finset.univ := by decide
    simp [h01, h0ne1.1, h0ne1.2, h1ne0.1, h1ne0.2]
    ring
  rw [heval]
  intro hzero
  have hmul : z 0 * (z 1 + (a : ℂ)) = -(1 + (a : ℂ) * z 1) := by
    linear_combination hzero
  by_cases hden : z 1 + (a : ℂ) = 0
  · have hnum : 1 + (a : ℂ) * z 1 = 0 := by
      have := hmul
      rw [hden, mul_zero] at this
      linear_combination this
    have hz1_eq : z 1 = -(a : ℂ) := eq_neg_of_add_eq_zero_left hden
    rw [hz1_eq, mul_neg, ← Complex.ofReal_mul] at hnum
    have ha2 : 1 - a ^ 2 = 0 := by
      have hre := congrArg Complex.re hnum
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re,
        Complex.zero_re] at hre
      nlinarith
    have ha_abs : |a| = 1 := by nlinarith [abs_nonneg a, sq_abs a]
    have hnorm : ‖z 1‖ = 1 := by
      rw [hz1_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, ha_abs]
    linarith
  · have hnorm_diff : ‖z 1 + (a : ℂ)‖ ^ 2 ≤ ‖1 + (a : ℂ) * z 1‖ ^ 2 := by
      have h1 : ‖z 1 + (a : ℂ)‖ ^ 2 = Complex.normSq (z 1 + (a : ℂ)) :=
        (Complex.normSq_eq_norm_sq _).symm
      have h2 : ‖1 + (a : ℂ) * z 1‖ ^ 2 = Complex.normSq (1 + (a : ℂ) * z 1) :=
        (Complex.normSq_eq_norm_sq _).symm
      rw [h1, h2]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
      have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
      have hz1_sq : (z 1).re * (z 1).re + (z 1).im * (z 1).im < 1 := by
        have hns : Complex.normSq (z 1) = ‖z 1‖ ^ 2 := Complex.normSq_eq_norm_sq _
        rw [Complex.normSq_apply] at hns
        nlinarith [norm_nonneg (z 1)]
      nlinarith
    have hle : ‖z 1 + (a : ℂ)‖ ≤ ‖1 + (a : ℂ) * z 1‖ := by
      nlinarith [norm_nonneg (z 1 + (a : ℂ)), norm_nonneg (1 + (a : ℂ) * z 1)]
    have hnorm_eq : ‖z 0‖ * ‖z 1 + (a : ℂ)‖ = ‖1 + (a : ℂ) * z 1‖ := by
      rw [← norm_mul, hmul, norm_neg]
    have hge1 : 1 ≤ ‖z 0‖ := by
      have hpos : 0 < ‖z 1 + (a : ℂ)‖ := norm_pos_iff.mpr hden
      nlinarith
    linarith

private lemma evalMultilinear_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (c : ∀ i, Finset (α i) → ℂ) (z : (Σ i, α i) → ℂ) :
    evalMultilinear (fun S : Finset (Σ i, α i) =>
      ∏ i : ι, c i (S.preimage (Sigma.mk i) sigma_mk_injective.injOn)) z =
      ∏ i : ι, evalMultilinear (c i) (fun a => z ⟨i, a⟩) := by
  unfold evalMultilinear
  rw [Fintype.prod_sum]
  let e : (∀ i : ι, Finset (α i)) ≃ Finset (Σ i, α i) :=
    { toFun := fun f => Finset.univ.sigma f
      invFun := fun S i => S.preimage (Sigma.mk i) sigma_mk_injective.injOn
      left_inv := fun f => by
        ext i a
        simp
      right_inv := fun S => by
        ext ⟨i, a⟩
        simp }
  refine (Finset.sum_bij (fun f _ => e f)
    (fun f _ => Finset.mem_univ _)
    (fun f₁ _ f₂ _ h => e.injective h)
    (fun S _ => ⟨e.symm S, Finset.mem_univ _, e.apply_symm_apply S⟩)
    ?_).symm
  intro f _
  have hpre : ∀ i : ι,
      (e f).preimage (Sigma.mk i) sigma_mk_injective.injOn = f i :=
    fun i => congrFun (e.left_inv f) i
  have hprod_z : (∏ x ∈ e f, z x) = ∏ i : ι, ∏ a ∈ f i, z ⟨i, a⟩ := by
    simp [e, Finset.prod_sigma']
  rw [hprod_z, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hpre i]

private lemma pi_prod_nonVanishing {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (c : ∀ i, Finset (α i) → ℂ) (hc : ∀ i, NonVanishingOnOpenPolydisk (c i)) :
    NonVanishingOnOpenPolydisk (fun S : Finset (Σ i, α i) =>
      ∏ i : ι, c i (S.preimage (Sigma.mk i) sigma_mk_injective.injOn)) := by
  intro z hz
  rw [evalMultilinear_pi_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hc i _ (fun a => hz ⟨i, a⟩)

private def contract {α : Type*} [DecidableEq α] (u v : α) (c : Finset α → ℂ) :
    Finset {x : α // x ≠ v} → ℂ :=
  fun S =>
    if ∃ h : u ≠ v, (⟨u, h⟩ : {x : α // x ≠ v}) ∈ S then
      c (insert v (S.map ⟨Subtype.val, Subtype.val_injective⟩))
    else
      c (S.map ⟨Subtype.val, Subtype.val_injective⟩)

private lemma contract_nonVanishing {α : Type*} [Fintype α] [DecidableEq α]
    {u v : α} (huv : u ≠ v) (c : Finset α → ℂ)
    (hc : NonVanishingOnOpenPolydisk c) :
    NonVanishingOnOpenPolydisk (contract u v c) := by
  intro z hz
  let α' := {x : α // x ≠ v}
  let z_ext : ℂ → ℂ → α → ℂ := fun z₁ z₂ x =>
    if hx_u : x = u then z₁ else if hx_v : x = v then z₂ else
      z ⟨x, hx_v⟩
  -- Split `evalMultilinear c (z_ext z₁ z₂)` as `A + B * z₁ + C * z₂ + D * z₁ * z₂`
  let α'' := {x : α // x ≠ u ∧ x ≠ v}
  let S_map : Finset α'' → Finset α := fun S => S.map ⟨Subtype.val, Subtype.val_injective⟩
  let baseProd : Finset α'' → ℂ := fun S => ∏ x ∈ S, z ⟨x.1, x.2.2⟩
  let A : ℂ := ∑ S : Finset α'', c (S_map S) * baseProd S
  let B : ℂ := ∑ S : Finset α'', c (insert u (S_map S)) * baseProd S
  let C : ℂ := ∑ S : Finset α'', c (insert v (S_map S)) * baseProd S
  let D : ℂ := ∑ S : Finset α'', c (insert u (insert v (S_map S))) * baseProd S
  have hsplit_c : ∀ z₁ z₂ : ℂ,
      evalMultilinear c (z_ext z₁ z₂) = A + B * z₁ + C * z₂ + D * z₁ * z₂ := by
    intro z₁ z₂
    unfold evalMultilinear
    let e : (Bool × Bool × Finset α'') ≃ Finset α :=
      { toFun := fun ⟨b₁, b₂, S⟩ =>
          let S₁ := if b₁ then insert u (S_map S) else S_map S
          if b₂ then insert v S₁ else S₁
        invFun := fun T =>
          (u ∈ T, v ∈ T, Finset.univ.filter fun x : α'' => x.1 ∈ T)
        left_inv := fun ⟨b₁, b₂, S⟩ => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · cases b₁ <;> cases b₂ <;> simp [huv, S_map]
          · cases b₁ <;> cases b₂ <;> simp [huv.symm, S_map]
          · ext a
            cases b₁ <;> cases b₂ <;> simp [S_map, a.2.1, a.2.2]
        right_inv := fun T => by
          ext x
          by_cases hxu : x = u
          · subst hxu
            by_cases h1 : x ∈ T <;> by_cases h2 : v ∈ T <;> simp [h1, h2, huv, S_map]
          · by_cases hxv : x = v
            · subst hxv
              by_cases h1 : u ∈ T <;> by_cases h2 : x ∈ T <;> simp [h1, h2, huv.symm, S_map]
            · by_cases h1 : u ∈ T <;> by_cases h2 : v ∈ T <;> simp [h1, h2, hxu, hxv, S_map] }
    rw [← Equiv.sum_comp e]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk,
      ↓reduceIte, Bool.false_eq_true]
    have hprod_eq : ∀ (b₁ b₂ : Bool) (S : Finset α''),
        (∏ x ∈ (let S₁ := if b₁ then insert u (S_map S) else S_map S
          if b₂ then insert v S₁ else S₁), z_ext z₁ z₂ x) =
          (if b₁ then z₁ else 1) * (if b₂ then z₂ else 1) * baseProd S := by
      intro b₁ b₂ S
      have hu_nmem : u ∉ S_map S := by
        simp only [S_map, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx
        exact x.2.1 hx
      have hv_nmem : v ∉ S_map S := by
        simp only [S_map, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro x _ hx
        exact x.2.2 hx
      have hbase : (∏ x ∈ S_map S, z_ext z₁ z₂ x) = baseProd S := by
        simp only [S_map, baseProd, Finset.prod_map, Function.Embedding.coeFn_mk]
        refine Finset.prod_congr rfl fun x _ => ?_
        simp [z_ext, x.2.1, x.2.2]
      cases b₁ <;> cases b₂
      · dsimp; simp [hbase]
      · dsimp; rw [Finset.prod_insert hv_nmem, hbase]; simp [z_ext, huv.symm]
      · dsimp; rw [Finset.prod_insert hu_nmem, hbase]; simp [z_ext]
      · dsimp
        have hv_nmem2 : v ∉ insert u (S_map S) := by
          simp [huv.symm, hv_nmem]
        have hzv : z_ext z₁ z₂ v = z₂ := by simp [z_ext, huv.symm]
        have hzu : z_ext z₁ z₂ u = z₁ := by simp [z_ext]
        rw [Finset.prod_insert hv_nmem2, Finset.prod_insert hu_nmem, hbase, hzv, hzu]
        ring
    have h11 : ∀ S, (∏ i ∈ insert v (insert u (S_map S)), z_ext z₁ z₂ i) = z₁ * z₂ * baseProd S :=
      fun S => by simpa using hprod_eq true true S
    have h10 : ∀ S, (∏ i ∈ insert u (S_map S), z_ext z₁ z₂ i) = z₁ * baseProd S :=
      fun S => by simpa using hprod_eq true false S
    have h01 : ∀ S, (∏ i ∈ insert v (S_map S), z_ext z₁ z₂ i) = z₂ * baseProd S :=
      fun S => by simpa using hprod_eq false true S
    have h00 : ∀ S, (∏ i ∈ S_map S, z_ext z₁ z₂ i) = baseProd S :=
      fun S => by simpa using hprod_eq false false S
    simp_rw [h11, h10, h01, h00]
    simp only [A, B, C, D, Finset.sum_mul]
    have hcomm : ∀ S : Finset α'',
        insert v (insert u (S_map S)) = insert u (insert v (S_map S)) :=
      fun S => Finset.insert_comm v u (S_map S)
    simp_rw [hcomm]
    have hs1 : (∑ x : Finset α'', c (insert u (insert v (S_map x))) * (z₁ * z₂ * baseProd x)) =
        ∑ x : Finset α'', c (insert u (insert v (S_map x))) * baseProd x * z₁ * z₂ :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hs2 : (∑ x : Finset α'', c (insert u (S_map x)) * (z₁ * baseProd x)) =
        ∑ x : Finset α'', c (insert u (S_map x)) * baseProd x * z₁ :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hs3 : (∑ x : Finset α'', c (insert v (S_map x)) * (z₂ * baseProd x)) =
        ∑ x : Finset α'', c (insert v (S_map x)) * baseProd x * z₂ :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hs1, hs2, hs3]
    ring
  have hasano : ∀ z' : ℂ, ‖z'‖ < 1 → A + D * z' ≠ 0 := by
    apply asano_contraction
    intro z₁ z₂ hz₁ hz₂
    rw [← hsplit_c z₁ z₂]
    refine hc (z_ext z₁ z₂) fun x => ?_
    simp only [z_ext]
    split_ifs with h1 h2
    · exact hz₁
    · exact hz₂
    · exact hz ⟨x, h2⟩
  have hcontract_eq : evalMultilinear (contract u v c) z = A + D * z ⟨u, huv⟩ := by
    unfold evalMultilinear
    let emb : α'' ↪ α' :=
      ⟨fun x => ⟨x.1, x.2.2⟩, fun _ _ h => Subtype.ext (congrArg (fun w : α' => w.1) h)⟩
    let e' : (Bool × Finset α'') ≃ Finset α' :=
      { toFun := fun ⟨b, S⟩ =>
          if b then insert ⟨u, huv⟩ (S.map emb) else S.map emb
        invFun := fun T =>
          (⟨u, huv⟩ ∈ T, Finset.univ.filter fun x : α'' => emb x ∈ T)
        left_inv := fun ⟨b, S⟩ => by
          refine Prod.ext ?_ ?_
          · cases b <;> simp [emb]
            intro y _ hy
            exact y.2.1 (congrArg (fun w : α' => w.1) hy)
          · ext a
            cases b <;> simp [emb]
            intro hy
            exact absurd (congrArg (fun w : α' => w.1) hy) a.2.1
        right_inv := fun T => by
          ext ⟨x, hx⟩
          by_cases hxu : x = u
          · subst hxu
            by_cases h1 : (⟨x, huv⟩ : α') ∈ T <;> simp [h1, emb]
            intro a _ hax
            exact a.2.1 (congrArg (fun w : α' => w.1) hax)
          · have hne : (⟨x, hx⟩ : α') ≠ ⟨u, huv⟩ := fun h => hxu (congrArg (fun w : α' => w.1) h)
            by_cases h1 : (⟨u, huv⟩ : α') ∈ T <;> simp [h1, hne, emb] <;>
              exact ⟨fun ⟨a, ha, hax⟩ => hax ▸ ha, fun hxT => ⟨⟨x, hxu, hx⟩, hxT, rfl⟩⟩ }
    rw [← Equiv.sum_comp e']
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, e', Equiv.coe_fn_mk,
      ↓reduceIte, Bool.false_eq_true]
    have htrue : ∀ S : Finset α'',
        contract u v c (insert ⟨u, huv⟩ (S.map emb)) *
          (∏ x ∈ insert ⟨u, huv⟩ (S.map emb), z x) =
        c (insert u (insert v (S_map S))) * baseProd S * z ⟨u, huv⟩ := by
      intro S
      have hu_nmem : (⟨u, huv⟩ : α') ∉ S.map emb := by
        simp only [Finset.mem_map, emb, not_exists, not_and]
        intro x _ h
        exact x.2.1 (congrArg Subtype.val h)
      have hc_eq : contract u v c (insert ⟨u, huv⟩ (S.map emb)) =
          c (insert u (insert v (S_map S))) := by
        unfold contract
        have hmem : ∃ h : u ≠ v, (⟨u, h⟩ : α') ∈ insert ⟨u, huv⟩ (S.map emb) :=
          ⟨huv, Finset.mem_insert_self _ _⟩
        simp only [hmem, ↓reduceIte]
        congr 1
        rw [Finset.map_insert, Finset.insert_comm]
        congr 2
        rw [Finset.map_map]
        rfl
      have hp_eq : (∏ x ∈ insert ⟨u, huv⟩ (S.map emb), z x) =
          z ⟨u, huv⟩ * baseProd S := by
        rw [Finset.prod_insert hu_nmem, Finset.prod_map]
        rfl
      rw [hc_eq, hp_eq]
      ring
    have hfalse : ∀ S : Finset α'',
        contract u v c (S.map emb) * (∏ x ∈ S.map emb, z x) = c (S_map S) * baseProd S := by
      intro S
      have hu_nmem : ¬ ∃ h : u ≠ v, (⟨u, h⟩ : α') ∈ S.map emb := by
        rintro ⟨h, hm⟩
        simp only [Finset.mem_map, emb] at hm
        obtain ⟨x, _, hx⟩ := hm
        exact x.2.1 (congrArg Subtype.val hx)
      have hc_eq : contract u v c (S.map emb) = c (S_map S) := by
        unfold contract
        simp only [hu_nmem, ↓reduceIte]
        congr 1
        rw [Finset.map_map]
        rfl
      have hp_eq : (∏ x ∈ S.map emb, z x) = baseProd S := by
        rw [Finset.prod_map]
        rfl
      rw [hc_eq, hp_eq]
    have hsum_t :
        (∑ S : Finset α'', contract u v c (insert ⟨u, huv⟩ (S.map emb)) *
          ∏ x ∈ insert ⟨u, huv⟩ (S.map emb), z x) =
        ∑ S : Finset α'', c (insert u (insert v (S_map S))) * baseProd S * z ⟨u, huv⟩ :=
      Finset.sum_congr rfl fun S _ => htrue S
    have hsum_f :
        (∑ S : Finset α'', contract u v c (S.map emb) * ∏ x ∈ S.map emb, z x) =
        ∑ S : Finset α'', c (S_map S) * baseProd S :=
      Finset.sum_congr rfl fun S _ => hfalse S
    rw [hsum_t, hsum_f, ← Finset.sum_mul, add_comm]
  rw [hcontract_eq]
  exact hasano (z ⟨u, huv⟩) (hz ⟨u, huv⟩)

private def pushforward {α β : Type*} [Fintype α] [DecidableEq β]
    (f : α → β) (c : Finset α → ℂ) : Finset β → ℂ :=
  fun S => c (Finset.univ.filter fun a => f a ∈ S)

private lemma pushforward_nonVanishing_aux :
    ∀ (m : ℕ) {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (_hm : Fintype.card α = m) (f : α → β) (_hf : Function.Surjective f)
      (c : Finset α → ℂ) (_hc : NonVanishingOnOpenPolydisk c),
      NonVanishingOnOpenPolydisk (pushforward f c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro α β _ _ _ _ hm f hf c hc
    by_cases hinj : Function.Injective f
    · let e : α ≃ β := Equiv.ofBijective f ⟨hinj, hf⟩
      intro z hz
      have heval : evalMultilinear (pushforward f c) z = evalMultilinear c (z ∘ e) := by
        unfold evalMultilinear pushforward
        let eS : Finset α ≃ Finset β :=
          { toFun := fun T => T.map e.toEmbedding
            invFun := fun S => Finset.univ.filter fun a => f a ∈ S
            left_inv := fun T => by
              ext a
              have hfa : f a = e a := rfl
              simp [hfa]
            right_inv := fun S => by
              ext b
              simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
                Equiv.coe_toEmbedding]
              constructor
              · rintro ⟨a, ha, rfl⟩; exact ha
              · intro hb
                refine ⟨e.symm b, ?_, Equiv.apply_symm_apply e b⟩
                have hf_eq : f (e.symm b) = e (e.symm b) := rfl
                rw [hf_eq, Equiv.apply_symm_apply]
                exact hb }
        rw [← Equiv.sum_comp eS]
        refine Finset.sum_congr rfl fun T _ => ?_
        have hT : Finset.univ.filter (fun a => f a ∈ T.map e.toEmbedding) = T := eS.left_inv T
        change pushforward f c (T.map e.toEmbedding) * ∏ b ∈ T.map e.toEmbedding, z b =
          c T * ∏ a ∈ T, (z ∘ e) a
        unfold pushforward
        rw [hT, Finset.prod_map]
        rfl
      rw [heval]
      exact hc (z ∘ e) (fun a => hz (e a))
    · simp only [Function.Injective, not_forall] at hinj
      obtain ⟨u, v, heq, huv⟩ := hinj
      let α' := {x : α // x ≠ v}
      let f' : α' → β := fun x => f x.1
      have hf' : Function.Surjective f' := by
        intro b
        obtain ⟨a, rfl⟩ := hf b
        by_cases hav : a = v
        · subst hav; exact ⟨⟨u, huv⟩, by simp [f', heq]⟩
        · exact ⟨⟨a, hav⟩, rfl⟩
      have hcard : Fintype.card α' < m := by
        rw [← hm, Fintype.card_subtype_compl]
        have hpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr ⟨v⟩
        have h1 : Fintype.card {x : α // x = v} = 1 := Fintype.card_unique
        omega
      have hc' : NonVanishingOnOpenPolydisk (contract u v c) :=
        contract_nonVanishing huv c hc
      have hpush_eq : pushforward f' (contract u v c) = pushforward f c := by
        ext S
        unfold pushforward contract
        by_cases hu : ∃ h : u ≠ v, (⟨u, h⟩ : α') ∈ Finset.univ.filter fun a : α' => f' a ∈ S
        · simp only [hu, ↓reduceIte]
          congr 1
          ext x
          simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk]
          by_cases hxv : x = v
          · subst hxv
            obtain ⟨h, hx⟩ := hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            simpa [f', heq] using hx
          · simp [hxv, f']
        · simp only [hu, ↓reduceIte]
          congr 1
          ext x
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          by_cases hxv : x = v
          · subst hxv
            constructor
            · rintro ⟨y, _, hy⟩; exact absurd hy y.2
            · intro hvS
              exfalso
              apply hu
              refine ⟨huv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              simpa [f', heq] using hvS
          · simp [hxv, f']
      rw [← hpush_eq]
      exact ih (Fintype.card α') hcard rfl f' hf' (contract u v c) hc'

public section

/-- The multivariate **Ising partition polynomial** for a coupling matrix `a : Fin n → Fin n → ℝ`:
`P(z) = ∑ S : Finset (Fin n), (∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)) * ∏ i ∈ S, z i`. -/
noncomputable def isingPoly {n : ℕ} (a : Fin n → Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ S : Finset (Fin n), (∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)) * ∏ i ∈ S, z i

/-- **Lee–Yang theorem (multivariate form)**:
for any finite symmetric matrix `a : Fin n → Fin n → ℝ` with `|a i j| ≤ 1`,
`isingPoly a z ≠ 0` whenever `‖z i‖ < 1` for all `i`. -/
theorem lee_yang_multivariate {n : ℕ} (a : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, a i j = a j i) (hbound : ∀ i j, |a i j| ≤ 1)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    isingPoly a z ≠ 0 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn
    unfold isingPoly
    have huniv : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by decide
    rw [huniv]
    simp
  · unfold isingPoly
    have huniv : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
    rw [huniv, Finset.sum_pair (by decide)]
    have hcompl0 : (∅ : Finset (Fin 1))ᶜ = {0} := by decide
    have hcompl1 : ({0} : Finset (Fin 1))ᶜ = ∅ := by decide
    simp [hcompl0, hcompl1]
    intro hzero
    have hnorm : ‖z 0‖ = 1 := by
      have hz0 : z 0 = -1 := eq_neg_of_add_eq_zero_right hzero
      rw [hz0, norm_neg, norm_one]
    linarith [hz 0]
  · let E := {p : Fin n × Fin n // p.1.1 < p.2.1}
    let α := Σ _e : E, Fin 2
    let c₀ : Finset α → ℂ := fun S =>
      ∏ e : E, pairCoeff (a e.1.1 e.1.2)
        (S.preimage (@Sigma.mk E (fun _ => Fin 2) e)
          (fun _ _ _ _ h => heq_iff_eq.mp ((Sigma.mk.injEq e _ e _).mp h).2))
    have hc₀ : NonVanishingOnOpenPolydisk c₀ :=
      pi_prod_nonVanishing (fun e : E => pairCoeff (a e.1.1 e.1.2))
        (fun e => pairCoeff_nonVanishing (hbound e.1.1 e.1.2))
    let f : α → Fin n := fun ⟨e, b⟩ => if b = 0 then e.1.1 else e.1.2
    have hf : Function.Surjective f := by
      intro i
      by_cases hi0 : i.1 = 0
      · let j : Fin n := ⟨1, by omega⟩
        have hij : i.1 < j.1 := by simp [hi0, j]
        exact ⟨⟨⟨(i, j), hij⟩, 0⟩, by simp [f]⟩
      · let j : Fin n := ⟨0, by omega⟩
        have hji : j.1 < i.1 := Nat.pos_of_ne_zero hi0
        exact ⟨⟨⟨(j, i), hji⟩, 1⟩, by simp [f]⟩
    have hpush : NonVanishingOnOpenPolydisk (pushforward f c₀) :=
      pushforward_nonVanishing_aux (Fintype.card α) rfl f hf c₀ hc₀
    have heq : evalMultilinear (pushforward f c₀) z = isingPoly a z := by
      unfold evalMultilinear isingPoly pushforward c₀
      refine Finset.sum_congr rfl fun S _ => ?_
      congr 1
      have hpre : ∀ e : E,
          ((Finset.univ.filter fun m : α => f m ∈ S).preimage (@Sigma.mk E (fun _ => Fin 2) e)
            (fun _ _ _ _ h => heq_iff_eq.mp ((Sigma.mk.injEq e _ e _).mp h).2)) =
            Finset.univ.filter fun b : Fin 2 => (if b = 0 then e.1.1 else e.1.2) ∈ S := by
        intro e
        ext b
        simp [f]
      simp_rw [hpre]
      have hpair : ∀ e : E,
          pairCoeff (a e.1.1 e.1.2)
            (Finset.univ.filter fun b : Fin 2 => (if b = 0 then e.1.1 else e.1.2) ∈ S) =
            if e.1.1 ∈ S ↔ e.1.2 ∈ S then 1 else (a e.1.1 e.1.2 : ℂ) := by
        intro e
        unfold pairCoeff
        by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S
        · have huniv : (Finset.univ.filter fun b : Fin 2 =>
              (if b = 0 then e.1.1 else e.1.2) ∈ S) = Finset.univ := by
            ext b; fin_cases b <;> simp [h1, h2]
          simp [huniv, h1, h2]
        · have hne_empty : (Finset.univ.filter fun b : Fin 2 =>
              (if b = 0 then e.1.1 else e.1.2) ∈ S) ≠ ∅ := by
            rw [Finset.ne_empty_iff_nonempty]
            exact ⟨0, by simp [h1]⟩
          have hne_univ : (Finset.univ.filter fun b : Fin 2 =>
              (if b = 0 then e.1.1 else e.1.2) ∈ S) ≠ Finset.univ := by
            intro h
            have : (1 : Fin 2) ∈ Finset.univ.filter (fun b : Fin 2 =>
                (if b = 0 then e.1.1 else e.1.2) ∈ S) := by rw [h]; exact Finset.mem_univ _
            simp [h2] at this
          simp [hne_empty, hne_univ, h1, h2]
        · have hne_empty : (Finset.univ.filter fun b : Fin 2 =>
              (if b = 0 then e.1.1 else e.1.2) ∈ S) ≠ ∅ := by
            rw [Finset.ne_empty_iff_nonempty]
            exact ⟨1, by simp [h2]⟩
          have hne_univ : (Finset.univ.filter fun b : Fin 2 =>
              (if b = 0 then e.1.1 else e.1.2) ∈ S) ≠ Finset.univ := by
            intro h
            have : (0 : Fin 2) ∈ Finset.univ.filter (fun b : Fin 2 =>
                (if b = 0 then e.1.1 else e.1.2) ∈ S) := by rw [h]; exact Finset.mem_univ _
            simp [h1] at this
          simp [hne_empty, hne_univ, h1, h2]
        · have hempty : (Finset.univ.filter fun b : Fin 2 =>
              (if b = 0 then e.1.1 else e.1.2) ∈ S) = ∅ := by
            ext b; fin_cases b <;> simp [h1, h2]
          simp [hempty, h1, h2]
      simp_rw [hpair]
      -- Now match `∏ e : E, ...` with `∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)`
      have hrhs : (∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)) =
          ∏ p : Fin n × Fin n,
            if p.1.1 < p.2.1 then
              (if p.1 ∈ S ↔ p.2 ∈ S then 1 else (a p.1 p.2 : ℂ))
            else 1 := by
        rw [← Finset.prod_filter (p := fun p : Fin n × Fin n => p.1.1 < p.2.1)]
        have hS_prod : (∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)) =
            ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S),
              (a p.1 p.2 : ℂ) := by
          rw [← Finset.prod_product']
          refine Finset.prod_congr ?_ (fun _ _ => rfl)
          ext ⟨i, j⟩
          simp
        rw [hS_prod]
        let f_bij : (Fin n × Fin n) → (Fin n × Fin n) :=
          fun p => if p.1.1 < p.2.1 then p else (p.2, p.1)
        -- Split `filter (p.1.1 < p.2.1)` by `p.1 ∈ S ↔ p.2 ∈ S`
        have hsplit_E :
            (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1),
              if p.1 ∈ S ↔ p.2 ∈ S then (1 : ℂ) else (a p.1 p.2 : ℂ)) =
            (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∈ S ∧ p.2 ∉ S),
              (a p.1 p.2 : ℂ)) *
            (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∉ S ∧ p.2 ∈ S),
              (a p.1 p.2 : ℂ)) := by
          let U := Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1)
          have h1 : (∏ p ∈ U, if p.1 ∈ S ↔ p.2 ∈ S then (1 : ℂ) else (a p.1 p.2 : ℂ)) =
              ∏ p ∈ U.filter (fun p => ¬ (p.1 ∈ S ↔ p.2 ∈ S)), (a p.1 p.2 : ℂ) := by
            rw [← Finset.prod_filter_mul_prod_filter_not U (fun p => p.1 ∈ S ↔ p.2 ∈ S)]
            rw [Finset.prod_eq_one (fun p hp => by simp [(Finset.mem_filter.mp hp).2]), one_mul]
            refine Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
          rw [h1]
          have hpart : U.filter (fun p => ¬ (p.1 ∈ S ↔ p.2 ∈ S)) =
              (Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∈ S ∧ p.2 ∉ S)) ∪
              (Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∉ S ∧ p.2 ∈ S)) := by
            ext p
            simp only [U, Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
            tauto
          have hdisj : Disjoint
              (Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∈ S ∧ p.2 ∉ S))
              (Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∉ S ∧ p.2 ∈ S)) := by
            rw [Finset.disjoint_left]
            intro p hp1 hp2
            simp only [Finset.mem_filter] at hp1 hp2
            exact hp2.2.2.1 hp1.2.2.1
          rw [hpart, Finset.prod_union hdisj]
        rw [hsplit_E]
        have hswap :
            (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1 ∧ p.1 ∉ S ∧ p.2 ∈ S),
              (a p.1 p.2 : ℂ)) =
            (∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.2.1 < p.1.1 ∧ p.1 ∈ S ∧ p.2 ∉ S),
              (a p.1 p.2 : ℂ)) := by
          refine Finset.prod_bij (fun p _ => (p.2, p.1))
            (fun p hp => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              exact ⟨hp.1, hp.2.2, hp.2.1⟩)
            (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun q hq => ⟨(q.2, q.1), by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
              exact ⟨hq.1, hq.2.2, hq.2.1⟩, rfl⟩)
            (fun p _ => by rw [hsym p.1 p.2])
        rw [hswap, ← Finset.prod_union]
        · refine Finset.prod_congr ?_ (fun _ _ => rfl)
          ext p
          simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp1, hp2⟩
            by_cases hlt : p.1.1 < p.2.1
            · left; exact ⟨hlt, hp1, hp2⟩
            · right
              have hne : p.1.1 ≠ p.2.1 := fun h => hp2 (Fin.ext h ▸ hp1)
              exact ⟨lt_of_le_of_ne (not_lt.mp hlt) hne.symm, hp1, hp2⟩
          · rintro (⟨_, hp1, hp2⟩ | ⟨_, hp1, hp2⟩) <;> exact ⟨hp1, hp2⟩
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_filter] at hp1 hp2
          omega
      have h_univ : (∏ p : Fin n × Fin n,
          if p.1.1 < p.2.1 then (if p.1 ∈ S ↔ p.2 ∈ S then (1 : ℂ) else (a p.1 p.2 : ℂ)) else 1) =
          ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1),
            (if p.1 ∈ S ↔ p.2 ∈ S then (1 : ℂ) else (a p.1 p.2 : ℂ)) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin n × Fin n => p.1.1 < p.2.1),
          mul_comm, Finset.prod_eq_one (fun p hp => by simp [(Finset.mem_filter.mp hp).2]), one_mul]
        refine Finset.prod_congr rfl fun p hp => by simp [(Finset.mem_filter.mp hp).2]
      rw [hrhs, h_univ]
      rw [← Finset.prod_coe_sort (Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 < p.2.1))]
      refine Finset.prod_bij (fun e _ => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩)
        (fun e _ => Finset.mem_univ _)
        (fun e₁ _ e₂ _ h => Subtype.ext (congrArg (fun x : ↥(Finset.univ.filter fun p : Fin n × Fin n => p.1.1 < p.2.1) => x.1) h))
        (fun p _ => ⟨⟨p.1, (Finset.mem_filter.mp p.2).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [← heq]
    exact hpush z hz

/-- **Lee–Yang circle theorem (univariate form)**:
for any finite symmetric matrix `a : Fin n → Fin n → ℝ` with `|a i j| ≤ 1`,
every complex root `z : ℂ` of `isingPoly a (fun _ => z) = 0` lies on the unit circle `‖z‖ = 1`. -/
theorem lee_yang_circle {n : ℕ} (a : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, a i j = a j i) (hbound : ∀ i j, |a i j| ≤ 1)
    (z : ℂ) (hz : isingPoly a (fun _ => z) = 0) :
    ‖z‖ = 1 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact lee_yang_multivariate a hsym hbound (fun _ => z) (fun _ => hlt) hz
  · have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hgt
      linarith
    have hinv_lt : ‖z⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hgt
    have hinv_ne : isingPoly a (fun _ => z⁻¹) ≠ 0 :=
      lee_yang_multivariate a hsym hbound (fun _ => z⁻¹) (fun _ => hinv_lt)
    have hsym_eval : z ^ n * isingPoly a (fun _ => z⁻¹) = isingPoly a (fun _ => z) := by
      unfold isingPoly
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => Sᶜ)
        (fun S _ => Finset.mem_univ _)
        (fun S₁ _ S₂ _ h => compl_inj_iff.mp h)
        (fun S _ => ⟨Sᶜ, Finset.mem_univ _, compl_compl S⟩) ?_
      intro S _
      have hcoeff : (∏ i ∈ S, ∏ j ∈ Sᶜ, (a i j : ℂ)) = ∏ i ∈ Sᶜ, ∏ j ∈ Sᶜᶜ, (a i j : ℂ) := by
        rw [compl_compl, Finset.prod_comm]
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        rw [hsym i j]
      have hpow : z ^ n * (∏ _i ∈ S, z⁻¹) = ∏ _i ∈ Sᶜ, z := by
        simp only [Finset.prod_const, inv_pow]
        have hcard : S.card + Sᶜ.card = n := by simp
        have hzn : z ^ n = z ^ Sᶜ.card * z ^ S.card := by
          rw [← pow_add, add_comm, hcard]
        rw [hzn, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz0), mul_one]
      rw [hcoeff]
      calc z ^ n * ((∏ i ∈ Sᶜ, ∏ j ∈ Sᶜᶜ, (a i j : ℂ)) * ∏ _i ∈ S, z⁻¹)
          = (∏ i ∈ Sᶜ, ∏ j ∈ Sᶜᶜ, (a i j : ℂ)) * (z ^ n * ∏ _i ∈ S, z⁻¹) := by ring
        _ = (∏ i ∈ Sᶜ, ∏ j ∈ Sᶜᶜ, (a i j : ℂ)) * ∏ _i ∈ Sᶜ, z := by rw [hpow]
    rw [hz] at hsym_eval
    rcases mul_eq_zero.mp hsym_eval with hzn | hinv0
    · exact pow_ne_zero n hz0 hzn
    · exact hinv_ne hinv0

/-- **Lee–Yang theorem (ferromagnetic Ising couplings, multivariate)**:
for any symmetric ferromagnetic coupling matrix `J : Fin n → Fin n → ℝ` (`J i j ≥ 0`)
and `a i j = Real.exp (-2 * J i j)`, `isingPoly a z ≠ 0` whenever `∀ i, ‖z i‖ < 1`. -/
theorem lee_yang_ising_multivariate {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, J i j = J j i) (hnonneg : ∀ i j, 0 ≤ J i j)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ < 1) :
    isingPoly (fun i j => Real.exp (-2 * J i j)) z ≠ 0 := by
  refine lee_yang_multivariate (fun i j => Real.exp (-2 * J i j))
    (fun i j => by rw [hsym i j]) (fun i j => ?_) z hz
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [hnonneg i j]

/-- **Lee–Yang circle theorem (ferromagnetic Ising couplings, univariate)**:
for any symmetric ferromagnetic coupling matrix `J : Fin n → Fin n → ℝ` (`J i j ≥ 0`),
every complex root `z` of `isingPoly (fun i j => Real.exp (-2 * J i j)) (fun _ => z) = 0`
lies on the unit circle `‖z‖ = 1`. -/
theorem lee_yang_ising_circle {n : ℕ} (J : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, J i j = J j i) (hnonneg : ∀ i j, 0 ≤ J i j)
    (z : ℂ) (hz : isingPoly (fun i j => Real.exp (-2 * J i j)) (fun _ => z) = 0) :
    ‖z‖ = 1 := by
  refine lee_yang_circle (fun i j => Real.exp (-2 * J i j))
    (fun i j => by rw [hsym i j]) (fun i j => ?_) z hz
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  linarith [hnonneg i j]

end

end LeeYang
