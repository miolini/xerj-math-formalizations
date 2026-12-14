module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.LinearAlgebra.Projection

/-!
# Gamas's Theorem

This module formalizes Gamas's theorem (1988) characterizing when a Young-symmetrized
decomposable tensor `c_T (v₁ ⊗ ⋯ ⊗ vₘ)` is nonzero over a field of characteristic `0`.

## Main results

- `GamasTheorem.rowStab`, `GamasTheorem.colStab`: row and column stabilizers of a Young tableau
  `T : μ.cells ≃ Fin m` of shape `μ : YoungDiagram`.
- `GamasTheorem.youngSymm`: the Young symmetrizer `rowSymm T ∘ colAlt T` acting on
  `⨂[K] (_ : Fin m), V`.
- `GamasTheorem.gamas_theorem`: over a field `K` of characteristic `0`, there exists a tableau
  `T : μ.cells ≃ Fin m` with `youngSymm T (PiTensorProduct.tprod K v) ≠ 0` if and only if
  `Fin m` can be partitioned into subsets of sizes `μ.colLen j` on each of which `v` is
  linearly independent.
-/

@[expose] public section

namespace GamasTheorem

open scoped TensorProduct
open Classical

section Definitions

/-- The row stabilizer of a Young tableau `T : μ.cells ≃ Fin m`: permutations of `Fin m`
preserving the row coordinate of every cell. -/
def rowStab {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {p | ∀ c : μ.cells, (T.symm (p (T c))).1.1 = c.1.1}
  mul_mem' {p q} hp hq c := by
    have h1 := hp (T.symm (q (T c)))
    simp only [Equiv.apply_symm_apply] at h1
    rw [Equiv.Perm.mul_apply, h1, hq c]
  one_mem' c := by simp
  inv_mem' {p} hp c := by
    have h1 := hp (T.symm (p⁻¹ (T c)))
    simp only [Equiv.apply_symm_apply] at h1
    have hp_inv : p (p⁻¹ (T c)) = T c := p.apply_symm_apply (T c)
    rw [hp_inv, Equiv.symm_apply_apply] at h1
    exact h1.symm

/-- The column stabilizer of a Young tableau `T : μ.cells ≃ Fin m`: permutations of `Fin m`
preserving the column coordinate of every cell. -/
def colStab {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m) : Subgroup (Equiv.Perm (Fin m)) where
  carrier := {q | ∀ c : μ.cells, (T.symm (q (T c))).1.2 = c.1.2}
  mul_mem' {p q} hp hq c := by
    have h1 := hp (T.symm (q (T c)))
    simp only [Equiv.apply_symm_apply] at h1
    rw [Equiv.Perm.mul_apply, h1, hq c]
  one_mem' c := by simp
  inv_mem' {p} hp c := by
    have h1 := hp (T.symm (p⁻¹ (T c)))
    simp only [Equiv.apply_symm_apply] at h1
    have hp_inv : p (p⁻¹ (T c)) = T c := p.apply_symm_apply (T c)
    rw [hp_inv, Equiv.symm_apply_apply] at h1
    exact h1.symm

/-- The linear action of `σ : Equiv.Perm (Fin m)` on `⨂[K] (_ : Fin m), V`, sending
`⨂ᵢ vᵢ` to `⨂ᵢ v_{σ⁻¹ i}`. -/
noncomputable def permAction (K : Type*) [CommRing K] (V : Type*) [AddCommGroup V] [Module K V]
    {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    (⨂[K] (_ : Fin m), V) →ₗ[K] (⨂[K] (_ : Fin m), V) :=
  (PiTensorProduct.reindex K (fun _ : Fin m => V) σ).toLinearMap

@[simp]
lemma permAction_tprod {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (σ : Equiv.Perm (Fin m)) (v : Fin m → V) :
    permAction K V σ (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (fun i => v (σ.symm i)) := by
  simp [permAction, PiTensorProduct.reindex_tprod]

/-- The row symmetrizer `∑ p ∈ rowStab T, p` acting on `⨂[K] (_ : Fin m), V`. -/
noncomputable def rowSymm {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m) :
    (⨂[K] (_ : Fin m), V) →ₗ[K] (⨂[K] (_ : Fin m), V) :=
  ∑ p : rowStab T, permAction K V (p : Equiv.Perm (Fin m))

/-- The column antisymmetrizer `∑ q ∈ colStab T, sgn(q) • q` acting on `⨂[K] (_ : Fin m), V`. -/
noncomputable def colAlt {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m) :
    (⨂[K] (_ : Fin m), V) →ₗ[K] (⨂[K] (_ : Fin m), V) :=
  ∑ q : colStab T, (Equiv.Perm.sign (q : Equiv.Perm (Fin m)) : K) •
    permAction K V (q : Equiv.Perm (Fin m))

/-- The Young symmetrizer `rowSymm T ∘ colAlt T` associated to a tableau `T : μ.cells ≃ Fin m`. -/
noncomputable def youngSymm {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m) :
    (⨂[K] (_ : Fin m), V) →ₗ[K] (⨂[K] (_ : Fin m), V) :=
  (rowSymm T).comp (colAlt T)

end Definitions

section Necessity

private lemma colAlt_tprod_eq_zero_of_eq {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ} {μ : YoungDiagram}
    (T : μ.cells ≃ Fin m) (w : Fin m → V) {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂)
    (hcol : (T.symm i₁).1.2 = (T.symm i₂).1.2) (hw : w i₁ = w i₂) :
    colAlt (K := K) T (PiTensorProduct.tprod K w) = 0 := by
  let s : Equiv.Perm (Fin m) := Equiv.swap i₁ i₂
  have hs_mem : s ∈ colStab T := by
    intro c
    by_cases h1 : T c = i₁
    · rw [h1, Equiv.swap_apply_left, ← hcol, ← h1, Equiv.symm_apply_apply]
    · by_cases h2 : T c = i₂
      · rw [h2, Equiv.swap_apply_right, hcol, ← h2, Equiv.symm_apply_apply]
      · simp [s, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hs_sign : (Equiv.Perm.sign s : K) = -1 := by
    simp [s, Equiv.Perm.sign_swap hne]
  have hw_swap : (fun i => w (s i)) = w := by
    ext i
    by_cases h1 : i = i₁
    · subst h1; simp [s, hw]
    · by_cases h2 : i = i₂
      · subst h2; rw [Equiv.swap_apply_right, hw]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hperm_swap : ∀ q : colStab T,
      permAction K V ((q : Equiv.Perm (Fin m)) * s) (PiTensorProduct.tprod K w) =
        permAction K V (q : Equiv.Perm (Fin m)) (PiTensorProduct.tprod K w) := by
    intro q
    simp only [permAction_tprod]
    congr 1
    ext i
    have hsi : (s⁻¹ : Equiv.Perm (Fin m)) = s :=
      inv_eq_iff_mul_eq_one.mpr (Equiv.swap_mul_self i₁ i₂)
    change w (((q : Equiv.Perm (Fin m)) * s)⁻¹ i) = w ((q : Equiv.Perm (Fin m))⁻¹ i)
    rw [mul_inv_rev, Equiv.Perm.coe_mul, Function.comp_apply, hsi]
    exact congrFun hw_swap ((q : Equiv.Perm (Fin m))⁻¹ i)
  let σ : colStab T ≃ colStab T :=
    { toFun := fun q => ⟨(q : Equiv.Perm (Fin m)) * s, mul_mem q.2 hs_mem⟩
      invFun := fun q => ⟨(q : Equiv.Perm (Fin m)) * s, mul_mem q.2 hs_mem⟩
      left_inv := fun q => by ext i; simp [s]
      right_inv := fun q => by ext i; simp [s] }
  have hsum_neg : colAlt (K := K) T (PiTensorProduct.tprod K w) =
      -colAlt (K := K) T (PiTensorProduct.tprod K w) := by
    conv_lhs =>
      unfold colAlt
      rw [LinearMap.sum_apply]
      rw [← Equiv.sum_comp σ]
    conv_rhs =>
      unfold colAlt
      rw [LinearMap.sum_apply]
    have hsign_mul : ∀ q : colStab T,
        (Equiv.Perm.sign ((q : Equiv.Perm (Fin m)) * s) : K) =
          -(Equiv.Perm.sign (q : Equiv.Perm (Fin m)) : K) := fun q => by
      rw [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, hs_sign, mul_neg_one]
    simp only [LinearMap.smul_apply, σ, Equiv.coe_fn_mk, hsign_mul, neg_smul,
      Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    exact congrArg ((Equiv.Perm.sign (q : Equiv.Perm (Fin m)) : K) • ·) (hperm_swap q)
  have h2 : (2 : K) • colAlt (K := K) T (PiTensorProduct.tprod K w) = 0 := by
    rw [two_smul]
    nth_rw 1 [hsum_neg]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma col_linearIndependent_of_colAlt_ne_zero {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ} {μ : YoungDiagram}
    (T : μ.cells ≃ Fin m) (v : Fin m → V)
    (hcolAlt : colAlt (K := K) T (PiTensorProduct.tprod K v) ≠ 0) (j : ℕ) :
    LinearIndependent K (fun c : {c : μ.cells // c.1.2 = j} => v (T c.1)) := by
  by_contra hdep
  rw [linearIndependent_iff'] at hdep
  push Not at hdep
  obtain ⟨s, c, hsum, x₀, hx₀s, hcx₀⟩ := hdep
  have hvx₀ : v (T x₀.1) =
      ∑ x ∈ s.erase x₀, (-(c x₀)⁻¹ * c x) • v (T x.1) := by
    have h0 : c x₀ • v (T x₀.1) + ∑ x ∈ s.erase x₀, c x • v (T x.1) = 0 := by
      rw [Finset.add_sum_erase s (fun x => c x • v (T x.1)) hx₀s]
      exact hsum
    have h1 : c x₀ • v (T x₀.1) = -∑ x ∈ s.erase x₀, c x • v (T x.1) :=
      eq_neg_of_add_eq_zero_left h0
    calc v (T x₀.1) = ((c x₀)⁻¹ * c x₀) • v (T x₀.1) := by
          rw [inv_mul_cancel₀ hcx₀, one_smul]
      _ = (c x₀)⁻¹ • (c x₀ • v (T x₀.1)) := by rw [mul_smul]
      _ = (c x₀)⁻¹ • (-∑ x ∈ s.erase x₀, c x • v (T x.1)) := by rw [h1]
      _ = ∑ x ∈ s.erase x₀, (-(c x₀)⁻¹ * c x) • v (T x.1) := by
          rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [smul_smul, ← neg_smul, neg_mul]
  have hupdate_sum : ∀ (t : Finset {c : μ.cells // c.1.2 = j})
      (g : {c : μ.cells // c.1.2 = j} → V),
      PiTensorProduct.tprod K (Function.update v (T x₀.1) (∑ x ∈ t, g x)) =
        ∑ x ∈ t, PiTensorProduct.tprod K (Function.update v (T x₀.1) (g x)) := by
    intro t g
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [MultilinearMap.map_update_zero]
    | @insert a t' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        MultilinearMap.map_update_add, ih]
  have htprod_eq : PiTensorProduct.tprod K v =
      ∑ x ∈ s.erase x₀, (-(c x₀)⁻¹ * c x) •
        PiTensorProduct.tprod K (Function.update v (T x₀.1) (v (T x.1))) := by
    conv_lhs =>
      rw [← Function.update_eq_self (T x₀.1) v, hvx₀]
    rw [hupdate_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    exact (PiTensorProduct.tprod K).map_update_smul v (T x₀.1) (-(c x₀)⁻¹ * c x) (v (T x.1))
  have hkill : colAlt (K := K) T (PiTensorProduct.tprod K v) = 0 := by
    rw [htprod_eq, map_sum]
    apply Finset.sum_eq_zero
    intro x hx
    rw [map_smul]
    have hx_ne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
    have hT_ne : T x₀.1 ≠ T x.1 := fun h => hx_ne (Subtype.ext (T.injective h)).symm
    have hcol_eq : (T.symm (T x₀.1)).1.2 = (T.symm (T x.1)).1.2 := by
      simp [x₀.2, x.2]
    have hw_eq : Function.update v (T x₀.1) (v (T x.1)) (T x₀.1) =
        Function.update v (T x₀.1) (v (T x.1)) (T x.1) := by
      simp [hT_ne.symm]
    rw [colAlt_tprod_eq_zero_of_eq T _ hT_ne hcol_eq hw_eq, smul_zero]
  exact hcolAlt hkill

end Necessity

section Sufficiency

private lemma mem_col_iff {μ : YoungDiagram} {a j : ℕ} :
    (a, j) ∈ μ.cells ↔ a < μ.colLen j := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_colLen]

private lemma card_col_eq_colLen {μ : YoungDiagram} (j : ℕ) :
    (Finset.univ.filter (fun c : μ.cells => c.1.2 = j)).card = μ.colLen j := by
  have h : Finset.univ.filter (fun c : μ.cells => c.1.2 = j) =
      (Finset.range (μ.colLen j)).attach.map
        ⟨fun a => ⟨(a.1, j), mem_col_iff.mpr (Finset.mem_range.mp a.2)⟩,
          fun a b hab => Subtype.ext (Prod.ext_iff.mp (Subtype.ext_iff.mp hab)).1⟩ := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_attach,
      Subtype.exists, Finset.mem_range]
    constructor
    · intro hc
      have hlt : c.1.1 < μ.colLen j := mem_col_iff.mp (hc ▸ c.2)
      exact ⟨c.1.1, hlt, Subtype.ext (Prod.ext rfl hc.symm)⟩
    · rintro ⟨a, _, ha⟩
      exact (congrArg (fun x : μ.cells => x.1.2) ha).symm
  rw [h, Finset.card_map, Finset.card_attach, Finset.card_range]

private lemma exists_tableau_of_partition {m : ℕ} (μ : YoungDiagram)
    (f : Fin m → ℕ) (hf : ∀ j, (Finset.univ.filter (fun i => f i = j)).card = μ.colLen j) :
    ∃ T : μ.cells ≃ Fin m, ∀ i : Fin m, (T.symm i).1.2 = f i := by
  have hfib : ∀ j : ℕ, {c : μ.cells // c.1.2 = j} ≃ {i : Fin m // f i = j} := fun j =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, card_col_eq_colLen j, hf j])
  let e1 : μ.cells ≃ Σ j : ℕ, {c : μ.cells // c.1.2 = j} :=
    (Equiv.sigmaFiberEquiv (fun c : μ.cells => c.1.2)).symm
  let e2 : (Σ j : ℕ, {c : μ.cells // c.1.2 = j}) ≃ (Σ j : ℕ, {i : Fin m // f i = j}) :=
    Equiv.sigmaCongrRight hfib
  let e3 : (Σ j : ℕ, {i : Fin m // f i = j}) ≃ Fin m :=
    Equiv.sigmaFiberEquiv f
  refine ⟨e1.trans (e2.trans e3), fun i => ?_⟩
  have h1 : (e1.trans (e2.trans e3)).symm i = e1.symm (e2.symm (e3.symm i)) := rfl
  rw [h1]
  change (e2.symm ⟨f i, i, rfl⟩).2.1.1.2 = f i
  exact (e2.symm ⟨f i, i, rfl⟩).2.2

/-- Linear functional evaluating a tensor in `⨂[K] (_ : Fin m), V` against row-indexed
dual vectors `g : ℕ → Module.Dual K V`. -/
private noncomputable def evalRows {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (g : ℕ → Module.Dual K V) : (⨂[K] (_ : Fin m), V) →ₗ[K] K :=
  PiTensorProduct.lift
    { toFun := fun w => ∏ c : μ.cells, g c.1.1 (w (T c))
      map_update_add' := fun w i x y => by
        classical
        have hsplit : ∀ u : Fin m → V,
            (∏ c : μ.cells, g c.1.1 (u (T c))) =
              g (T.symm i).1.1 (u i) *
                ∏ c ∈ Finset.univ.erase (T.symm i), g c.1.1 (u (T c)) := fun u => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (T.symm i)), Equiv.apply_symm_apply]
        rw [hsplit (Function.update w i (x + y)), hsplit (Function.update w i x),
          hsplit (Function.update w i y)]
        have hrest : ∀ u : V,
            (∏ c ∈ Finset.univ.erase (T.symm i), g c.1.1 (Function.update w i u (T c))) =
              ∏ c ∈ Finset.univ.erase (T.symm i), g c.1.1 (w (T c)) := fun u =>
          Finset.prod_congr rfl fun c hc => by
            have hne : T c ≠ i := fun h => (Finset.mem_erase.mp hc).1 (by rw [← h, Equiv.symm_apply_apply])
            rw [Function.update_of_ne hne]
        rw [hrest (x + y), hrest x, hrest y, Function.update_self, Function.update_self,
          Function.update_self, map_add, add_mul]
      map_update_smul' := fun w i r x => by
        classical
        have hsplit : ∀ u : Fin m → V,
            (∏ c : μ.cells, g c.1.1 (u (T c))) =
              g (T.symm i).1.1 (u i) *
                ∏ c ∈ Finset.univ.erase (T.symm i), g c.1.1 (u (T c)) := fun u => by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (T.symm i)), Equiv.apply_symm_apply]
        rw [hsplit (Function.update w i (r • x)), hsplit (Function.update w i x)]
        have hrest : ∀ u : V,
            (∏ c ∈ Finset.univ.erase (T.symm i), g c.1.1 (Function.update w i u (T c))) =
              ∏ c ∈ Finset.univ.erase (T.symm i), g c.1.1 (w (T c)) := fun u =>
          Finset.prod_congr rfl fun c hc => by
            have hne : T c ≠ i := fun h => (Finset.mem_erase.mp hc).1 (by rw [← h, Equiv.symm_apply_apply])
            rw [Function.update_of_ne hne]
        rw [hrest (r • x), hrest x, Function.update_self, Function.update_self, map_smul]
        simp [smul_eq_mul, mul_assoc] }

@[simp]
private lemma evalRows_tprod {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (g : ℕ → Module.Dual K V) (w : Fin m → V) :
    evalRows T g (PiTensorProduct.tprod K w) = ∏ c : μ.cells, g c.1.1 (w (T c)) := by
  simp [evalRows]

private lemma evalRows_permAction_rowStab {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (g : ℕ → Module.Dual K V) (p : rowStab T) (x : ⨂[K] (_ : Fin m), V) :
    evalRows T g (permAction K V (p : Equiv.Perm (Fin m)) x) = evalRows T g x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r w =>
    simp only [map_smul, permAction_tprod, evalRows_tprod]
    congr 1
    let σ : μ.cells ≃ μ.cells := T.trans ((p : Equiv.Perm (Fin m)).trans T.symm)
    rw [← Equiv.prod_comp σ]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp only [σ, Equiv.trans_apply, p.2 c]
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma evalRows_rowSymm {K : Type*} [CommRing K] {V : Type*} [AddCommGroup V]
    [Module K V] {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (g : ℕ → Module.Dual K V) (x : ⨂[K] (_ : Fin m), V) :
    evalRows T g (rowSymm T x) = (Fintype.card (rowStab T) : K) * evalRows T g x := by
  simp only [rowSymm, LinearMap.sum_apply, map_sum, evalRows_permAction_rowStab,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma cell_fst_lt {μ : YoungDiagram} {c : μ.cells} {j : ℕ} (hc : c.1.2 = j) :
    c.1.1 < μ.colLen j :=
  mem_col_iff.mp (by rw [← hc, Prod.mk.eta]; exact c.2)

private def colCellEquiv {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m) (j : ℕ) :
    Fin (μ.colLen j) ≃ {i : Fin m // (T.symm i).1.2 = j} where
  toFun a := ⟨T ⟨(a.1, j), mem_col_iff.mpr a.2⟩, by simp⟩
  invFun i := ⟨(T.symm i.1).1.1, cell_fst_lt i.2⟩
  left_inv a := by ext; simp
  right_inv i := by
    apply Subtype.ext
    have heq : (⟨((T.symm i.1).1.1, j), mem_col_iff.mpr (cell_fst_lt i.2)⟩ : μ.cells) =
        T.symm i.1 := by
      apply Subtype.ext; exact Prod.ext rfl i.2.symm
    simp [heq]

private noncomputable def ofColPerms {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (cols : Finset ℕ) (hcols : ∀ c : μ.cells, c.1.2 ∈ cols) :
    (∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1))) →* colStab T where
  toFun σ :=
    ⟨{ toFun := fun i =>
        let c := T.symm i
        let j : cols := ⟨c.1.2, hcols c⟩
        let a : Fin (μ.colLen j.1) := ⟨c.1.1, mem_col_iff.mp c.2⟩
        T ⟨((σ j a).1, j.1), mem_col_iff.mpr (σ j a).2⟩
       invFun := fun i =>
        let c := T.symm i
        let j : cols := ⟨c.1.2, hcols c⟩
        let a : Fin (μ.colLen j.1) := ⟨c.1.1, mem_col_iff.mp c.2⟩
        T ⟨(((σ j).symm a).1, j.1), mem_col_iff.mpr ((σ j).symm a).2⟩
       left_inv := fun i => by
        dsimp only
        have hσ_eq : ∀ {j₁ j₂ : cols} (hj : j₁ = j₂) (a₁ : Fin (μ.colLen j₁.1))
            (a₂ : Fin (μ.colLen j₂.1)), a₁.1 = a₂.1 → ((σ j₁).symm a₁).1 = ((σ j₂).symm a₂).1 := by
          rintro j _ rfl a₁ a₂ ha; rw [Fin.ext ha]
        conv_rhs => rw [← Equiv.apply_symm_apply T i]
        congr 1; apply Subtype.ext; apply Prod.ext _ (by simp)
        calc ((σ ⟨(T.symm (T _)).1.2, _⟩).symm ⟨(T.symm (T _)).1.1, _⟩).1
            = ((σ ⟨(T.symm i).1.2, hcols (T.symm i)⟩).symm
                (σ ⟨(T.symm i).1.2, hcols (T.symm i)⟩ ⟨(T.symm i).1.1, mem_col_iff.mp (T.symm i).2⟩)).1 :=
              hσ_eq (Subtype.ext (by simp)) _ _ (by simp)
          _ = (T.symm i).1.1 := by simp
       right_inv := fun i => by
        dsimp only
        have hσ_eq : ∀ {j₁ j₂ : cols} (hj : j₁ = j₂) (a₁ : Fin (μ.colLen j₁.1))
            (a₂ : Fin (μ.colLen j₂.1)), a₁.1 = a₂.1 → (σ j₁ a₁).1 = (σ j₂ a₂).1 := by
          rintro j _ rfl a₁ a₂ ha; rw [Fin.ext ha]
        conv_rhs => rw [← Equiv.apply_symm_apply T i]
        congr 1; apply Subtype.ext; apply Prod.ext _ (by simp)
        calc (σ ⟨(T.symm (T _)).1.2, _⟩ ⟨(T.symm (T _)).1.1, _⟩).1
            = (σ ⟨(T.symm i).1.2, hcols (T.symm i)⟩
                ((σ ⟨(T.symm i).1.2, hcols (T.symm i)⟩).symm ⟨(T.symm i).1.1, mem_col_iff.mp (T.symm i).2⟩)).1 :=
              hσ_eq (Subtype.ext (by simp)) _ _ (by simp)
          _ = (T.symm i).1.1 := by simp },
     fun c => by
      dsimp only [Equiv.coe_fn_mk]
      simp⟩
  map_one' := by
    apply Subtype.ext; apply Equiv.ext; intro i
    change T ⟨((((1 : (j : cols) → Equiv.Perm (Fin (μ.colLen j.1))) ⟨(T.symm i).1.2, hcols (T.symm i)⟩)
      ⟨(T.symm i).1.1, mem_col_iff.mp (T.symm i).2⟩).1, (T.symm i).1.2), _⟩ = i
    simp
  map_mul' σ τ := by
    apply Subtype.ext; apply Equiv.ext; intro i
    let f (ρ : (j : cols) → Equiv.Perm (Fin (μ.colLen j.1))) (x : Fin m) : Fin m :=
      T ⟨(((ρ ⟨(T.symm x).1.2, hcols (T.symm x)⟩) ⟨(T.symm x).1.1, mem_col_iff.mp (T.symm x).2⟩).1,
        (T.symm x).1.2), mem_col_iff.mpr ((ρ ⟨(T.symm x).1.2, hcols (T.symm x)⟩) ⟨(T.symm x).1.1, mem_col_iff.mp (T.symm x).2⟩).2⟩
    change f (σ * τ) i = f σ (f τ i)
    dsimp only [f, Pi.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
    have hσ_eq : ∀ {j₁ j₂ : cols} (hj : j₁ = j₂) (a₁ : Fin (μ.colLen j₁.1))
        (a₂ : Fin (μ.colLen j₂.1)), a₁.1 = a₂.1 → (σ j₁ a₁).1 = (σ j₂ a₂).1 := by
      rintro j _ rfl a₁ a₂ ha; rw [Fin.ext ha]
    congr 1; apply Subtype.ext; apply Prod.ext _ (by simp)
    exact (hσ_eq (Subtype.ext (by simp)) _ _ (by simp)).symm

private lemma ofColPerms_bijective {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (cols : Finset ℕ) (hcols : ∀ c : μ.cells, c.1.2 ∈ cols) :
    Function.Bijective (ofColPerms T cols hcols) := by
  constructor
  · intro σ τ h
    ext j a
    have hi := congrArg (fun q : colStab T =>
      (T.symm ((q : Equiv.Perm (Fin m)) (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩))).1.1) h
    have hσ_eq : ∀ (f : ∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1))) {j₁ j₂ : cols} (hj : j₁ = j₂)
        (a₁ : Fin (μ.colLen j₁.1)) (a₂ : Fin (μ.colLen j₂.1)),
        a₁.1 = a₂.1 → (f j₁ a₁).1 = (f j₂ a₂).1 := by
      rintro f j _ rfl a₁ a₂ ha; rw [Fin.ext ha]
    dsimp only [ofColPerms, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk] at hi
    simp only [Equiv.symm_apply_apply] at hi
    rw [hσ_eq σ (Subtype.ext (by simp)) _ a (by simp),
      hσ_eq τ (Subtype.ext (by simp)) _ a (by simp)] at hi
    exact hi
  · intro q
    refine ⟨fun j =>
      { toFun := fun a =>
          ⟨(T.symm ((q : Equiv.Perm (Fin m)) (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩))).1.1,
            cell_fst_lt (q.2 ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩)⟩
        invFun := fun a =>
          ⟨(T.symm ((q : Equiv.Perm (Fin m))⁻¹ (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩))).1.1,
            cell_fst_lt ((colStab T).inv_mem q.2 ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩)⟩
        left_inv := fun a => by
          ext
          have hc := q.2 ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩
          have heq : (⟨((T.symm ((q : Equiv.Perm (Fin m)) (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩))).1.1,
              j.1), mem_col_iff.mpr (cell_fst_lt hc)⟩ : μ.cells) =
              T.symm ((q : Equiv.Perm (Fin m)) (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩)) := by
            apply Subtype.ext; exact Prod.ext rfl hc.symm
          dsimp only
          rw [heq]; simp
        right_inv := fun a => by
          ext
          have hc := (colStab T).inv_mem q.2 ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩
          have heq : (⟨((T.symm ((q : Equiv.Perm (Fin m))⁻¹ (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩))).1.1,
              j.1), mem_col_iff.mpr (cell_fst_lt hc)⟩ : μ.cells) =
              T.symm ((q : Equiv.Perm (Fin m))⁻¹ (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩)) := by
            apply Subtype.ext; exact Prod.ext rfl hc.symm
          dsimp only
          rw [heq]; simp }, ?_⟩
    apply Subtype.ext
    ext i
    dsimp only [ofColPerms, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
    have hc' := q.2 (T.symm i)
    have hc : (T.symm ((q : Equiv.Perm (Fin m)) i)).1.2 = (T.symm i).1.2 := by simpa using hc'
    have heq : (⟨((T.symm ((q : Equiv.Perm (Fin m)) (T (T.symm i)))).1.1, (T.symm i).1.2),
        mem_col_iff.mpr (cell_fst_lt hc')⟩ : μ.cells) =
        T.symm ((q : Equiv.Perm (Fin m)) i) := by
      simp only [T.apply_symm_apply]
      apply Subtype.ext; exact Prod.ext rfl hc.symm
    rw [heq]; simp

private lemma sign_ofColPerms_support {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (cols : Finset ℕ) (hcols : ∀ c : μ.cells, c.1.2 ∈ cols)
    (s : Finset cols) (σ : ∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1)))
    (hsupp : ∀ j, j ∉ s → σ j = 1) :
    Equiv.Perm.sign ((ofColPerms T cols hcols σ : colStab T) : Equiv.Perm (Fin m)) =
      ∏ j ∈ s, Equiv.Perm.sign (σ j) := by
  induction s using Finset.induction_on generalizing σ with
  | empty =>
    have h1 : σ = 1 := funext fun j => hsupp j (Finset.notMem_empty j)
    subst h1
    simp
  | @insert j₀ s' hj₀ ih =>
    let σ' : ∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1)) :=
      fun j => if j = j₀ then 1 else σ j
    have hσ : σ = Pi.mulSingle j₀ (σ j₀) * σ' := by
      ext j a
      by_cases hj : j = j₀
      · subst hj; simp [σ', Pi.mulSingle_eq_same]
      · simp [σ', hj]
    have hsupp' : ∀ j, j ∉ s' → σ' j = 1 := by
      intro j hj
      by_cases hjj₀ : j = j₀
      · simp [σ', hjj₀]
      · simp [σ', hjj₀, hsupp j (by simp [hj, hjj₀])]
    have hext : ((ofColPerms T cols hcols (Pi.mulSingle j₀ (σ j₀)) : colStab T) : Equiv.Perm (Fin m)) =
        (σ j₀).extendDomain (colCellEquiv T j₀.1) := by
      ext i
      dsimp only [ofColPerms, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
      symm
      by_cases hi : (T.symm i).1.2 = j₀.1
      · rw [Equiv.Perm.extendDomain_apply_subtype (σ j₀) (colCellEquiv T j₀.1) hi]
        have hj : (⟨(T.symm i).1.2, hcols (T.symm i)⟩ : cols) = j₀ := Subtype.ext hi
        dsimp only [colCellEquiv, Equiv.coe_fn_mk]
        congr 2; apply Subtype.ext; apply Prod.ext _ hi.symm
        have hσ_eq : ∀ {j₁ : cols} (hj : j₁ = j₀) (a₁ : Fin (μ.colLen j₁.1))
            (a₂ : Fin (μ.colLen j₀.1)), a₁.1 = a₂.1 →
            ((Pi.mulSingle (M := fun j : cols => Equiv.Perm (Fin (μ.colLen j.1)))
              j₀ (σ j₀) j₁) a₁).1 = (σ j₀ a₂).1 := by
          rintro j₁ rfl a₁ a₂ ha; rw [Fin.ext ha, Pi.mulSingle_eq_same]
        exact (hσ_eq hj _ _ rfl).symm
      · rw [Equiv.Perm.extendDomain_apply_not_subtype (σ j₀) (colCellEquiv T j₀.1) hi]
        have hj : (⟨(T.symm i).1.2, hcols (T.symm i)⟩ : cols) ≠ j₀ :=
          fun h => hi (congrArg Subtype.val h)
        simp only [Pi.mulSingle_eq_of_ne hj, Equiv.Perm.coe_one, id_eq]
        exact congrArg Fin.val (by
          conv_lhs => rw [← Equiv.apply_symm_apply T i])
    conv_lhs => rw [hσ]
    rw [map_mul, Subgroup.coe_mul, map_mul, hext, Equiv.Perm.sign_extendDomain,
      ih σ' hsupp', Finset.prod_insert hj₀]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    have hne : j ≠ j₀ := fun h => hj₀ (h ▸ hj)
    simp [σ', hne]

private lemma sign_ofColPerms {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (cols : Finset ℕ) (hcols : ∀ c : μ.cells, c.1.2 ∈ cols)
    (σ : ∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1))) :
    Equiv.Perm.sign ((ofColPerms T cols hcols σ : colStab T) : Equiv.Perm (Fin m)) =
      ∏ j : cols, Equiv.Perm.sign (σ j) :=
  sign_ofColPerms_support T cols hcols Finset.univ σ (fun _ h => absurd (Finset.mem_univ _) h)

private lemma evalRows_colAlt {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} {μ : YoungDiagram} (T : μ.cells ≃ Fin m)
    (cols : Finset ℕ) (hcols : ∀ c : μ.cells, c.1.2 ∈ cols)
    (g : ℕ → Module.Dual K V) (v : Fin m → V) :
    evalRows T g (colAlt (K := K) T (PiTensorProduct.tprod K v)) =
      ∏ j : cols, Matrix.det (Matrix.of (fun a b : Fin (μ.colLen j.1) =>
        g a.1 (v (T ⟨(b.1, j.1), mem_col_iff.mpr b.2⟩)))) := by
  let e : (∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1))) ≃ colStab T :=
    Equiv.ofBijective (ofColPerms T cols hcols) (ofColPerms_bijective T cols hcols)
  unfold colAlt
  rw [LinearMap.sum_apply, map_sum, ← Equiv.sum_comp e]
  simp only [LinearMap.smul_apply, map_smul, permAction_tprod, evalRows_tprod, smul_eq_mul]
  have hterm : ∀ σ : ∀ j : cols, Equiv.Perm (Fin (μ.colLen j.1)),
      (Equiv.Perm.sign ((e σ : colStab T) : Equiv.Perm (Fin m)) : K) *
        ∏ c : μ.cells, g c.1.1 (v (((e σ : colStab T) : Equiv.Perm (Fin m))⁻¹ (T c))) =
      ∏ j : cols, (Equiv.Perm.sign (σ j) : K) *
        ∏ a : Fin (μ.colLen j.1),
          g a.1 (v (T ⟨(((σ j)⁻¹ a).1, j.1), mem_col_iff.mpr ((σ j)⁻¹ a).2⟩)) := by
    intro σ
    have hsign : (Equiv.Perm.sign ((e σ : colStab T) : Equiv.Perm (Fin m)) : K) =
        ∏ j : cols, (Equiv.Perm.sign (σ j) : K) := by
      change (Equiv.Perm.sign ((ofColPerms T cols hcols σ : colStab T) : Equiv.Perm (Fin m)) : K) = _
      rw [sign_ofColPerms, Units.coe_prod, Int.cast_prod]
    let cellEquiv : (Σ j : cols, Fin (μ.colLen j.1)) ≃ μ.cells :=
      { toFun := fun ⟨j, a⟩ => ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩
        invFun := fun c => ⟨⟨c.1.2, hcols c⟩, ⟨c.1.1, mem_col_iff.mp c.2⟩⟩
        left_inv := fun ⟨j, a⟩ => by ext <;> rfl
        right_inv := fun c => by ext <;> rfl }
    rw [hsign, ← Equiv.prod_comp cellEquiv, Fintype.prod_sigma, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    change g a.1 (v (((ofColPerms T cols hcols σ : colStab T) : Equiv.Perm (Fin m))⁻¹
        (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩))) = _
    congr 2
    dsimp only [ofColPerms, MonoidHom.coe_mk, OneHom.coe_mk]
    change T ⟨(((σ ⟨(T.symm (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩)).1.2, _⟩).symm
        ⟨(T.symm (T ⟨(a.1, j.1), mem_col_iff.mpr a.2⟩)).1.1, _⟩).1, _), _⟩ =
      T ⟨(((σ j).symm a).1, j.1), mem_col_iff.mpr ((σ j).symm a).2⟩
    congr 1; apply Subtype.ext; apply Prod.ext _ (by simp)
    have hσ_eq : ∀ {j₁ j₂ : cols} (hj : j₁ = j₂) (a₁ : Fin (μ.colLen j₁.1))
        (a₂ : Fin (μ.colLen j₂.1)), a₁.1 = a₂.1 → ((σ j₁).symm a₁).1 = ((σ j₂).symm a₂).1 := by
      rintro j _ rfl a₁ a₂ ha; rw [Fin.ext ha]
    exact hσ_eq (Subtype.ext (by simp)) _ a (by simp)
  rw [Finset.sum_congr rfl fun σ _ => by
    change (Equiv.Perm.sign ((e σ : colStab T) : Equiv.Perm (Fin m)) : K) *
        ∏ c : μ.cells, g c.1.1 (v (((e σ : colStab T) : Equiv.Perm (Fin m))⁻¹ (T c))) = _
    exact hterm σ]
  have hprod :
      (∏ j : cols, ∑ τ : Equiv.Perm (Fin (μ.colLen j.1)), (Equiv.Perm.sign τ : K) *
        ∏ a : Fin (μ.colLen j.1), g a.1 (v (T ⟨((τ⁻¹ a).1, j.1), mem_col_iff.mpr (τ⁻¹ a).2⟩))) =
      ∑ σ : (j : cols) → Equiv.Perm (Fin (μ.colLen j.1)),
        ∏ j : cols, (Equiv.Perm.sign (σ j) : K) *
          ∏ a : Fin (μ.colLen j.1), g a.1 (v (T ⟨(((σ j)⁻¹ a).1, j.1), mem_col_iff.mpr ((σ j)⁻¹ a).2⟩)) :=
    Fintype.prod_sum _
  rw [← hprod]
  refine Finset.prod_congr rfl fun j _ => ?_
  erw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
  congr 1
  conv_rhs =>
    rw [← Equiv.prod_comp τ⁻¹]
    simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply]
  rfl

private lemma exists_dual_det_ne_zero {K : Type*} [Field K] {V : Type*} [AddCommGroup V]
    [Module K V] {n : ℕ} (w : Fin n → V) (hw : LinearIndependent K w) :
    ∃ g : ℕ → Module.Dual K V,
      Matrix.det (fun a b : Fin n => g a.1 (w b)) ≠ 0 := by
  let W := Submodule.span K (Set.range w)
  let bW : Module.Basis (Fin n) K W := Module.Basis.span hw
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl W
  have hcompl : IsCompl W.subtype.range W' := by rwa [Submodule.range_subtype]
  let proj : V →ₗ[K] W :=
    LinearMap.linearProjOfIsCompl W' W.subtype W.injective_subtype hcompl
  refine ⟨fun a => if ha : a < n then (bW.coord ⟨a, ha⟩).comp proj else 0, ?_⟩
  have hmat : Matrix.of (fun a b : Fin n =>
      (if ha : a.1 < n then (bW.coord ⟨a.1, ha⟩).comp proj else 0) (w b)) =
      (1 : Matrix (Fin n) (Fin n) K) := by
    ext a b
    simp only [Matrix.of_apply, a.2, ↓reduceDIte, LinearMap.coe_comp, Function.comp_apply]
    have hwb : w b ∈ W := Submodule.subset_span (Set.mem_range_self b)
    have hproj : proj (w b) = ⟨w b, hwb⟩ :=
      LinearMap.linearProjOfIsCompl_apply_left W' W.subtype W.injective_subtype hcompl ⟨w b, hwb⟩
    rw [hproj]
    have hbw : (⟨w b, hwb⟩ : W) = bW b := (Module.Basis.span_apply hw b).symm
    rw [hbw, bW.coord_apply, bW.repr_self, Finsupp.single_apply, Matrix.one_apply]
    simp [Fin.ext_iff, eq_comm]
  change Matrix.det (Matrix.of (fun a b : Fin n =>
      (if ha : a.1 < n then (bW.coord ⟨a.1, ha⟩).comp proj else 0) (w b))) ≠ 0
  rw [hmat, Matrix.det_one]
  exact one_ne_zero

private lemma exists_eval_cols_ne_zero {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] {m : ℕ} {μ : YoungDiagram}
    (T : μ.cells ≃ Fin m) (cols : Finset ℕ) (v : Fin m → V)
    (hv : ∀ j ∈ cols, LinearIndependent K
      (fun a : Fin (μ.colLen j) => v (T ⟨(a.1, j), mem_col_iff.mpr a.2⟩))) :
    ∃ g : ℕ → Module.Dual K V, ∀ j ∈ cols,
      Matrix.det (fun a b : Fin (μ.colLen j) =>
        g a.1 (v (T ⟨(b.1, j), mem_col_iff.mpr b.2⟩))) ≠ 0 := by
  classical
  induction cols using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert j₀ S hj₀ ih =>
    obtain ⟨g, hg⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    obtain ⟨h, hh⟩ := exists_dual_det_ne_zero _ (hv j₀ (Finset.mem_insert_self j₀ S))
    let polyOf (j : ℕ) : Polynomial K :=
      ∑ σ : Equiv.Perm (Fin (μ.colLen j)),
        Polynomial.C (Equiv.Perm.sign σ : K) * ∏ a : Fin (μ.colLen j),
          (Polynomial.C (g (σ a).1 (v (T ⟨(a.1, j), mem_col_iff.mpr a.2⟩))) *
            (1 - Polynomial.X) +
           Polynomial.C (h (σ a).1 (v (T ⟨(a.1, j), mem_col_iff.mpr a.2⟩))) *
            Polynomial.X)
    have heval : ∀ (j : ℕ) (t : K),
        (polyOf j).eval t = Matrix.det (Matrix.of (fun a b : Fin (μ.colLen j) =>
          ((1 - t) • g a.1 + t • h a.1) (v (T ⟨(b.1, j), mem_col_iff.mpr b.2⟩)))) := by
      intro j t
      rw [Matrix.det_apply, ← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [map_mul, map_prod]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, map_add, map_mul, map_sub,
        map_one, Polynomial.eval_X, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Units.smul_def, zsmul_eq_mul, Matrix.of_apply]
      congr 1
      refine Finset.prod_congr rfl fun a _ => ?_
      ring
    have hpoly_ne : ∀ j ∈ insert j₀ S, polyOf j ≠ 0 := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · intro h0
        have := heval j 1
        rw [h0, Polynomial.eval_zero] at this
        simp only [sub_self, zero_smul, one_smul, zero_add] at this
        exact hh this.symm
      · intro h0
        have := heval j 0
        rw [h0, Polynomial.eval_zero] at this
        simp only [sub_zero, one_smul, zero_smul, add_zero] at this
        exact hg j hjS this.symm
    let P : Polynomial K := ∏ j ∈ insert j₀ S, polyOf j
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr hpoly_ne
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset P.roots.toFinset
    have hPt : P.eval t ≠ 0 := by
      intro h0
      exact ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr h0))
    refine ⟨fun a => (1 - t) • g a + t • h a, fun j hj => ?_⟩
    change Matrix.det (Matrix.of (fun a b : Fin (μ.colLen j) =>
        ((1 - t) • g a.1 + t • h a.1) (v (T ⟨(b.1, j), mem_col_iff.mpr b.2⟩)))) ≠ 0
    rw [← heval j t]
    intro h0
    apply hPt
    dsimp only [P]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero hj h0

end Sufficiency

/-- **Gamas's theorem**: over a field `K` of characteristic `0`, for a Young diagram `μ` of
cardinality `m` and vectors `v : Fin m → V`, there exists a Young tableau `T : μ.cells ≃ Fin m`
whose Young symmetrizer `youngSymm T = rowSymm T ∘ colAlt T` does not annihilate
`⨂ᵢ vᵢ` if and only if `Fin m` can be partitioned into subsets of sizes `μ.colLen j` on each
of which `v` is linearly independent. -/
theorem gamas_theorem {K : Type*} [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {m : ℕ} (μ : YoungDiagram) (_hμ : μ.card = m) (v : Fin m → V) :
    (∃ T : μ.cells ≃ Fin m,
        youngSymm T (PiTensorProduct.tprod K v) ≠ 0) ↔
      ∃ f : Fin m → ℕ,
        (∀ j, (Finset.univ.filter (fun i => f i = j)).card = μ.colLen j) ∧
        (∀ j, LinearIndependent K (fun i : {i : Fin m // f i = j} => v i.1)) := by
  constructor
  · rintro ⟨T, hT⟩
    have hcolAlt : colAlt (K := K) T (PiTensorProduct.tprod K v) ≠ 0 := by
      intro h0
      apply hT
      simp [youngSymm, h0]
    refine ⟨fun i => (T.symm i).1.2, fun j => ?_, fun j => ?_⟩
    · rw [← card_col_eq_colLen j]
      refine Finset.card_bij (fun i _ => T.symm i) (fun i hi => by simpa using hi)
        (fun i₁ _ i₂ _ h => T.symm.injective h) (fun c hc => ⟨T c, by simpa using hc, by simp⟩)
    · have hli := col_linearIndependent_of_colAlt_ne_zero T v hcolAlt j
      let e : {i : Fin m // (T.symm i).1.2 = j} ≃ {c : μ.cells // c.1.2 = j} :=
        { toFun := fun i => ⟨T.symm i.1, i.2⟩
          invFun := fun c => ⟨T c.1, by simp [c.2]⟩
          left_inv := fun i => by ext; simp
          right_inv := fun c => by ext <;> simp }
      have hcomp : (fun i : {i : Fin m // (T.symm i).1.2 = j} => v i.1) =
          (fun c : {c : μ.cells // c.1.2 = j} => v (T c.1)) ∘ e := by
        ext i; simp [e]
      rw [hcomp]
      exact hli.comp e e.injective
  · rintro ⟨f, hcard, hli⟩
    obtain ⟨T, hT⟩ := exists_tableau_of_partition μ f hcard
    refine ⟨T, ?_⟩
    let cols : Finset ℕ := Finset.univ.image (fun c : μ.cells => c.1.2)
    have hcols : ∀ c : μ.cells, c.1.2 ∈ cols := fun c =>
      Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩
    have hli_cols : ∀ j ∈ cols, LinearIndependent K
        (fun a : Fin (μ.colLen j) => v (T ⟨(a.1, j), mem_col_iff.mpr a.2⟩)) := by
      intro j _
      let e : Fin (μ.colLen j) ≃ {i : Fin m // f i = j} :=
        (colCellEquiv T j).trans
          { toFun := fun i => ⟨i.1, (hT i.1).symm.trans i.2⟩
            invFun := fun i => ⟨i.1, (hT i.1).trans i.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hcomp : (fun a : Fin (μ.colLen j) => v (T ⟨(a.1, j), mem_col_iff.mpr a.2⟩)) =
          (fun i : {i : Fin m // f i = j} => v i.1) ∘ e := by
        ext a; simp [e, colCellEquiv]
      rw [hcomp]
      exact (hli j).comp e e.injective
    obtain ⟨g, hg⟩ := exists_eval_cols_ne_zero T cols v hli_cols
    intro hzero
    have hev : evalRows T g (youngSymm T (PiTensorProduct.tprod K v)) = 0 := by
      rw [hzero, map_zero]
    rw [youngSymm, LinearMap.comp_apply, evalRows_rowSymm, evalRows_colAlt T cols hcols] at hev
    have hcard_ne : (Fintype.card (rowStab T) : K) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hprod_ne : (∏ j : cols, Matrix.det (Matrix.of (fun a b : Fin (μ.colLen j.1) =>
        g a.1 (v (T ⟨(b.1, j.1), mem_col_iff.mpr b.2⟩))))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _
      exact hg j.1 j.2
    exact mul_ne_zero hcard_ne hprod_ne hev

end GamasTheorem

