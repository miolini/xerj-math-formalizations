/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Künneth Theorem for Chain Complexes over a Field

This file formalizes the Künneth theorem for `ℕ`-graded chain complexes of
vector spaces over a field `K`.

## Main declarations

- `KunnethField.ChainComplex`: An `ℕ`-graded chain complex of `K`-vector spaces
  with `d_n ∘ d_{n+1} = 0`.
- `KunnethField.cycles`, `KunnethField.boundaries`, `KunnethField.Homology`:
  Cycles `Z_n(C)`, boundaries `B_n(C)`, and homology `H_n(C) = Z_n(C) / B_n(C)`.
- `KunnethField.tensor`: The tensor product chain complex
  `(C ⊗ D)_n = ∏_{p : Fin (n+1)} (C_p ⊗_K D_{n-p})` with Koszul-sign differential
  `d(c ⊗ d') = (d_C c) ⊗ d' + (-1)^p • (c ⊗ d_D d')`.
- `KunnethField.kunnethMap`: The natural Künneth map
  `∏_{p : Fin (n+1)} (H_p(C) ⊗_K H_{n-p}(D)) →ₗ[K] H_n(C ⊗ D)`.
- `KunnethField.kunneth_iso`: The Künneth theorem over a field:
  `H_n(C ⊗ D) ≃ₗ[K] ∏_{p : Fin (n+1)} (H_p(C) ⊗_K H_{n-p}(D))`.
-/

public section

open scoped TensorProduct

namespace KunnethField

/-- An `ℕ`-graded chain complex of vector spaces over a field `K`. -/
structure ChainComplex (K : Type*) [Field K] where
  X : ℕ → Type*
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module K (X n)]
  d : ∀ n, X (n + 1) →ₗ[K] X n
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] ChainComplex.addCommGroup ChainComplex.module

section Homology

variable {K : Type*} [Field K] (C : ChainComplex K)

/-- The `n`-cycles `Z_n(C) ⊆ C_n`: all of `C_0` for `n = 0`, and `ker (d_k)` for `n = k + 1`. -/
def cycles : (n : ℕ) → Submodule K (C.X n)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (C.d k)

/-- The `n`-boundaries `B_n(C) ⊆ C_n`: `range (d_n)`. -/
def boundaries (n : ℕ) : Submodule K (C.X n) :=
  LinearMap.range (C.d n)

lemma boundaries_le_cycles (n : ℕ) : boundaries C n ≤ cycles C n := by
  cases n with
  | zero => exact le_top
  | succ k =>
    intro x hx
    rcases hx with ⟨y, rfl⟩
    have h := LinearMap.congr_fun (C.d_comp_d k) y
    simpa [cycles] using h

/-- The `n`-th homology `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology (n : ℕ) : Type _ :=
  (cycles C n) ⧸ (boundaries C n).comap (cycles C n).subtype

/-- Homology class `[z] ∈ H_n(C)` of a cycle `z ∈ Z_n(C)`. -/
def homologyMk (n : ℕ) : cycles C n →ₗ[K] Homology C n :=
  ((boundaries C n).comap (cycles C n).subtype).mkQ

lemma homologyMk_surjective (n : ℕ) : Function.Surjective (homologyMk C n) :=
  Submodule.Quotient.mk_surjective _

lemma homologyMk_eq_zero_iff (n : ℕ) (z : cycles C n) :
    homologyMk C n z = 0 ↔ (z : C.X n) ∈ boundaries C n := by
  simp [homologyMk, Submodule.Quotient.mk_eq_zero]

end Homology

section TensorComplex

variable {K : Type*} [Field K] (C D : ChainComplex K)

/-- Underlying graded vector space `(C ⊗ D)_n = ∏_{p : Fin (n+1)} (C_p ⊗_K D_{n-p})`. -/
abbrev tensorObj (n : ℕ) : Type _ :=
  (p : Fin (n + 1)) → (C.X p ⊗[K] D.X (n - p))

private noncomputable def reindex {m n : ℕ} (h : m = n) (E : ChainComplex K) :
    E.X m ≃ₗ[K] E.X n :=
  h ▸ LinearEquiv.refl K (E.X m)

@[simp]
private lemma reindex_rfl {m : ℕ} (h : m = m) (E : ChainComplex K) (x : E.X m) :
    reindex h E x = x := rfl

@[simp]
private lemma reindex_trans {m n k : ℕ} (h1 : m = n) (h2 : n = k) (E : ChainComplex K)
    (x : E.X m) :
    reindex h2 E (reindex h1 E x) = reindex (h1.trans h2) E x := by
  subst h1 h2; rfl

private lemma reindex_d {m1 m2 : ℕ} (hm : m1 + 1 = m2 + 1) (h : m1 = m2)
    (E : ChainComplex K) (x : E.X (m1 + 1)) :
    E.d m2 (reindex hm E x) = reindex h E (E.d m1 x) := by
  subst h; rfl

private lemma reindex_natural {m1 m2 : ℕ} (h : m1 = m2)
    (E : ChainComplex K) (f : ∀ n, E.X n →ₗ[K] E.X n) (x : E.X m1) :
    reindex h E (f m1 x) = f m2 (reindex h E x) := by
  subst h; rfl

/-- Inclusion of the `(p, q)`-summand (`p + q = n`) into `(C ⊗ D)_n`. -/
noncomputable def tensorSingle (n p q : ℕ) (hpq : p + q = n) :
    (C.X p ⊗[K] D.X q) →ₗ[K] tensorObj C D n :=
  (LinearMap.single K (fun r : Fin (n + 1) => C.X r ⊗[K] D.X (n - r)) ⟨p, by omega⟩).comp
    (TensorProduct.congr (LinearEquiv.refl K (C.X p))
      (reindex (by dsimp; omega : q = n - (⟨p, by omega⟩ : Fin (n + 1)).1) D)).toLinearMap

/-- Left differential contribution `d_C ⊗ 1` from `(p + 1, n - p)` to `(p, n - p)`. -/
noncomputable def tensorLeft (n : ℕ) (p : Fin (n + 1)) :
    (C.X (p + 1) ⊗[K] D.X (n - p)) →ₗ[K] (C.X p ⊗[K] D.X (n - p)) :=
  TensorProduct.map (C.d p) LinearMap.id

/-- Right differential contribution `(-1)^p (1 ⊗ d_D)` from `(p, n - p + 1)` to `(p, n - p)`. -/
noncomputable def tensorRight (n : ℕ) (p : Fin (n + 1)) :
    (C.X p ⊗[K] D.X (n - p + 1)) →ₗ[K] (C.X p ⊗[K] D.X (n - p)) :=
  ((-1 : K) ^ (p : ℕ)) • TensorProduct.map LinearMap.id (D.d (n - p))

/-- The Koszul-sign differential `d_n : (C ⊗ D)_{n+1} →ₗ[K] (C ⊗ D)_n`. -/
noncomputable def tensorDiff (n : ℕ) : tensorObj C D (n + 1) →ₗ[K] tensorObj C D n :=
  LinearMap.pi fun p =>
    (tensorLeft C D n p).comp
      ((TensorProduct.congr (LinearEquiv.refl K (C.X (p + 1)))
        (reindex (by omega : n + 1 - (p : ℕ).succ = n - p) D)).toLinearMap.comp
        (LinearMap.proj p.succ)) +
    (tensorRight C D n p).comp
      ((TensorProduct.congr (LinearEquiv.refl K (C.X p))
        (reindex (by omega : n + 1 - (p : ℕ) = n - p + 1) D)).toLinearMap.comp
        (LinearMap.proj p.castSucc))

private lemma tensorObj_ext_single {M : Type*} [AddCommGroup M] [Module K M]
    {n : ℕ} {f g : tensorObj C D n →ₗ[K] M}
    (h : ∀ (p q : ℕ) (hpq : p + q = n) (c : C.X p) (d' : D.X q),
      f (tensorSingle C D n p q hpq (c ⊗ₜ[K] d')) =
        g (tensorSingle C D n p q hpq (c ⊗ₜ[K] d'))) :
    f = g := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ p : Fin (n + 1), tensorSingle C D n p (n - p) (by omega) (x p) := by
    ext r
    simp only [Finset.sum_apply, tensorSingle, LinearMap.comp_apply, LinearMap.single_apply,
      LinearEquiv.coe_toLinearMap]
    rw [Finset.sum_eq_single r]
    · simp [reindex]
    · intro b _ hb
      have : (⟨(b : ℕ), by omega⟩ : Fin (n + 1)) ≠ r := fun heq => hb (Fin.ext (congrArg Fin.val heq))
      simp [Pi.single_eq_of_ne this.symm]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction x p using TensorProduct.inductionOn with
  | tmul c d' => exact h p (n - p) (by omega) c d'
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]

private lemma tensorSingle_proj_eq (n p q : ℕ) (hpq : p + q = n) (c : C.X p) (d' : D.X q)
    (r : Fin (n + 1)) :
    tensorSingle C D n p q hpq (c ⊗ₜ[K] d') r =
      if hr : (r : ℕ) = p then
        (reindex (by omega) C c) ⊗ₜ[K] (reindex (by omega) D d')
      else 0 := by
  simp only [tensorSingle, LinearMap.comp_apply, LinearMap.single_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.congr_tmul, LinearEquiv.refl_apply]
  rcases r with ⟨rv, hrv⟩
  dsimp only
  by_cases hr : rv = p
  · subst hr
    simp [reindex]
  · have hne : (⟨rv, hrv⟩ : Fin (n + 1)) ≠ ⟨p, by omega⟩ := fun h => hr (congrArg Fin.val h)
    simp [hr]

private lemma tensorDiff_single_succ_left (n p : ℕ) (hpq : (p + 1) + 0 = n + 1)
    (c : C.X (p + 1)) (d' : D.X 0) :
    tensorDiff C D n (tensorSingle C D (n + 1) (p + 1) 0 hpq (c ⊗ₜ[K] d')) =
      tensorSingle C D n p 0 (by omega) ((C.d p c) ⊗ₜ[K] d') := by
  ext ⟨rv, hrv⟩
  simp only [tensorDiff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, tensorSingle_proj_eq,
    Fin.val_succ, Fin.val_castSucc]
  by_cases hr : rv = p
  · subst rv
    have hn : n = p := by omega
    subst hn
    simp [tensorLeft]
  · have h1 : ¬(rv + 1 = p + 1) := by omega
    by_cases hr2 : rv = p + 1
    · omega
    · simp [hr, hr2]

private lemma tensorDiff_single_zero_succ (n q : ℕ) (hpq : 0 + (q + 1) = n + 1)
    (c : C.X 0) (d' : D.X (q + 1)) :
    tensorDiff C D n (tensorSingle C D (n + 1) 0 (q + 1) hpq (c ⊗ₜ[K] d')) =
      tensorSingle C D n 0 q (by omega) (c ⊗ₜ[K] (D.d q d')) := by
  ext ⟨rv, hrv⟩
  simp only [tensorDiff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, tensorSingle_proj_eq,
    Fin.val_succ, Fin.val_castSucc]
  have h1 : ¬(rv + 1 = 0) := by omega
  by_cases hr : rv = 0
  · subst hr
    have hqn : q = n := by omega
    subst hqn
    simp [tensorLeft, tensorRight]
  · simp [hr]

private lemma tensorDiff_single_succ_succ (n p q : ℕ) (hpq : (p + 1) + (q + 1) = n + 1)
    (c : C.X (p + 1)) (d' : D.X (q + 1)) :
    tensorDiff C D n (tensorSingle C D (n + 1) (p + 1) (q + 1) hpq (c ⊗ₜ[K] d')) =
      tensorSingle C D n p (q + 1) (by omega) ((C.d p c) ⊗ₜ[K] d') +
      ((-1 : K) ^ (p + 1)) •
        tensorSingle C D n (p + 1) q (by omega) (c ⊗ₜ[K] (D.d q d')) := by
  ext ⟨rv, hrv⟩
  simp only [Pi.add_apply, Pi.smul_apply, tensorDiff, LinearMap.pi_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_toLinearMap, tensorSingle_proj_eq,
    Fin.val_succ, Fin.val_castSucc]
  by_cases hr1 : rv = p
  · subst rv
    have hn : n = p + q + 1 := by omega
    subst hn
    simp [tensorLeft]
  · have h1 : ¬(rv + 1 = p + 1) := by omega
    by_cases hr2 : rv = p + 1
    · subst rv
      have hn : n = p + q + 1 := by omega
      subst hn
      simp [tensorRight]
      rw [reindex_d (by omega) (by omega) D]
    · simp [hr1, hr2]

lemma tensorDiff_comp_tensorDiff (n : ℕ) :
    (tensorDiff C D n).comp (tensorDiff C D (n + 1)) = 0 := by
  refine tensorObj_ext_single C D fun p q hpq c d' => ?_
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [tensorDiff_single_zero_succ]
      cases q with
      | zero => omega
      | succ q =>
        rw [tensorDiff_single_zero_succ]
        have hd := LinearMap.congr_fun (D.d_comp_d q) d'
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
        rw [hd, TensorProduct.tmul_zero, map_zero]
  | succ p =>
    cases q with
    | zero =>
      rw [tensorDiff_single_succ_left]
      cases p with
      | zero => omega
      | succ p =>
        rw [tensorDiff_single_succ_left]
        have hd := LinearMap.congr_fun (C.d_comp_d p) c
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
        rw [hd, TensorProduct.zero_tmul, map_zero]
    | succ q =>
      rw [tensorDiff_single_succ_succ, map_add, map_smul]
      cases p with
      | zero =>
        cases q with
        | zero =>
          rw [tensorDiff_single_zero_succ, tensorDiff_single_succ_left]
          simp [pow_one]
        | succ q =>
          rw [tensorDiff_single_zero_succ, tensorDiff_single_succ_succ]
          have hd := LinearMap.congr_fun (D.d_comp_d q) d'
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
          rw [hd, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
          simp [pow_one]
      | succ p =>
        cases q with
        | zero =>
          rw [tensorDiff_single_succ_succ, tensorDiff_single_succ_left]
          have hd := LinearMap.congr_fun (C.d_comp_d p) c
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hd
          rw [hd, TensorProduct.zero_tmul, map_zero, zero_add]
          rw [← add_smul]
          have hsign : (-1 : K) ^ (p + 1) + (-1 : K) ^ (p + 1 + 1) = 0 := by
            rw [pow_succ]; ring
          rw [hsign, zero_smul]
        | succ q =>
          rw [tensorDiff_single_succ_succ, tensorDiff_single_succ_succ]
          have hdC := LinearMap.congr_fun (C.d_comp_d p) c
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdC
          have hdD := LinearMap.congr_fun (D.d_comp_d q) d'
          simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hdD
          rw [hdC, TensorProduct.zero_tmul, map_zero, zero_add]
          rw [hdD, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]
          rw [← add_smul]
          have hsign : (-1 : K) ^ (p + 1) + (-1 : K) ^ (p + 1 + 1) = 0 := by
            rw [pow_succ]; ring
          rw [hsign, zero_smul]

/-- The tensor product chain complex `C ⊗ D` over `K`. -/
noncomputable def tensor : ChainComplex K where
  X := tensorObj C D
  d := tensorDiff C D
  d_comp_d := tensorDiff_comp_tensorDiff C D

private lemma tensorDiff_single_cycle (n p q : ℕ) (hpq : p + q = n + 1)
    (c : cycles C p) (d' : cycles D q) :
    tensorDiff C D n (tensorSingle C D (n + 1) p q hpq ((c : C.X p) ⊗ₜ[K] (d' : D.X q))) = 0 := by
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [tensorDiff_single_zero_succ]
      have hd : D.d q d' = 0 := d'.2
      rw [hd, TensorProduct.tmul_zero, map_zero]
  | succ p =>
    cases q with
    | zero =>
      rw [tensorDiff_single_succ_left]
      have hc : C.d p c = 0 := c.2
      rw [hc, TensorProduct.zero_tmul, map_zero]
    | succ q =>
      rw [tensorDiff_single_succ_succ]
      have hc : C.d p c = 0 := c.2
      have hd : D.d q d' = 0 := d'.2
      rw [hc, hd, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, map_zero,
        smul_zero, add_zero]

private lemma tensorSingle_mem_cycles (n p q : ℕ) (hpq : p + q = n)
    (c : cycles C p) (d' : cycles D q) :
    tensorSingle C D n p q hpq ((c : C.X p) ⊗ₜ[K] (d' : D.X q)) ∈ cycles (tensor C D) n := by
  cases n with
  | zero => trivial
  | succ k => exact tensorDiff_single_cycle C D k p q hpq c d'

private lemma tensorSingle_mem_boundaries_left (n p q : ℕ) (hpq : p + q = n)
    (c : cycles C p) (hc : (c : C.X p) ∈ boundaries C p) (d' : cycles D q) :
    tensorSingle C D n p q hpq ((c : C.X p) ⊗ₜ[K] (d' : D.X q)) ∈ boundaries (tensor C D) n := by
  rcases hc with ⟨c₁, hc₁⟩
  refine ⟨tensorSingle C D (n + 1) (p + 1) q (by omega) (c₁ ⊗ₜ[K] (d' : D.X q)), ?_⟩
  cases q with
  | zero =>
    change tensorDiff C D n _ = _
    rw [tensorDiff_single_succ_left, hc₁]
  | succ q =>
    change tensorDiff C D n _ = _
    rw [tensorDiff_single_succ_succ, hc₁]
    have hd : D.d q d' = 0 := d'.2
    rw [hd, TensorProduct.tmul_zero, map_zero, smul_zero, add_zero]

private lemma tensorSingle_mem_boundaries_right (n p q : ℕ) (hpq : p + q = n)
    (c : cycles C p) (d' : cycles D q) (hd : (d' : D.X q) ∈ boundaries D q) :
    tensorSingle C D n p q hpq ((c : C.X p) ⊗ₜ[K] (d' : D.X q)) ∈ boundaries (tensor C D) n := by
  rcases hd with ⟨d₁, hd₁⟩
  refine ⟨((-1 : K) ^ p) • tensorSingle C D (n + 1) p (q + 1) (by omega) ((c : C.X p) ⊗ₜ[K] d₁), ?_⟩
  change tensorDiff C D n _ = _
  rw [map_smul]
  cases p with
  | zero =>
    rw [tensorDiff_single_zero_succ, hd₁, pow_zero, one_smul]
  | succ p =>
    rw [tensorDiff_single_succ_succ, hd₁]
    have hc : C.d p c = 0 := c.2
    rw [hc, TensorProduct.zero_tmul, map_zero, zero_add, smul_smul, ← pow_add]
    have hpow : (-1 : K) ^ ((p + 1) + (p + 1)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_smul]

/-- The natural Künneth map on a single `(p, n - p)` summand:
`H_p(C) ⊗_K H_{n-p}(D) →ₗ[K] H_n(C ⊗ D)`. -/
noncomputable def kunnethMapComponent (n : ℕ) (p : Fin (n + 1)) :
    (Homology C p ⊗[K] Homology D (n - p)) →ₗ[K] Homology (tensor C D) n :=
  let raw : cycles C p →ₗ[K] cycles D (n - p) →ₗ[K] Homology (tensor C D) n :=
    { toFun := fun c =>
        { toFun := fun d' =>
            homologyMk (tensor C D) n
              ⟨tensorSingle C D n p (n - p) (by omega) ((c : C.X p) ⊗ₜ[K] (d' : D.X (n - p))),
                tensorSingle_mem_cycles C D n p (n - p) (by omega) c d'⟩
          map_add' := fun d₁ d₂ => by
            simp only [Submodule.coe_add, TensorProduct.tmul_add, map_add]
            rfl
          map_smul' := fun r d₁ => by
            simp only [SetLike.val_smul, TensorProduct.tmul_smul, map_smul, RingHom.id_apply]
            rfl }
      map_add' := fun c₁ c₂ => by
        ext d'
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, TensorProduct.add_tmul,
          map_add, LinearMap.add_apply]
        rfl
      map_smul' := fun r c₁ => by
        ext d'
        simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, TensorProduct.smul_tmul,
          LinearMap.smul_apply, RingHom.id_apply]
        rw [← (homologyMk (tensor C D) n).map_smul]
        congr 1
        refine Subtype.ext ?_
        simp [TensorProduct.tmul_smul]
        rfl }
  let liftLeft : cycles D (n - p) →ₗ[K] (Homology C p →ₗ[K] Homology (tensor C D) n) :=
    { toFun := fun d' =>
        ((boundaries C p).comap (cycles C p).subtype).liftQ
          (raw.flip d')
          (fun c hc => by
            simp only [LinearMap.mem_ker, LinearMap.flip_apply, raw]
            exact (homologyMk_eq_zero_iff (tensor C D) n _).mpr
              (tensorSingle_mem_boundaries_left C D n p (n - p) (by omega) c hc d'))
      map_add' := fun d₁ d₂ => by
        apply LinearMap.ext
        intro x
        obtain ⟨c, rfl⟩ := homologyMk_surjective C p x
        simp [homologyMk]
      map_smul' := fun r d₁ => by
        apply LinearMap.ext
        intro x
        obtain ⟨c, rfl⟩ := homologyMk_surjective C p x
        simp only [LinearMap.smul_apply, RingHom.id_apply]
        simp [homologyMk] }
  let liftBoth : Homology D (n - p) →ₗ[K] (Homology C p →ₗ[K] Homology (tensor C D) n) :=
    ((boundaries D (n - p)).comap (cycles D (n - p)).subtype).liftQ
      liftLeft
      (fun d' hd => by
        apply LinearMap.ext
        intro x
        obtain ⟨c, rfl⟩ := homologyMk_surjective C p x
        simp only [LinearMap.zero_apply, liftLeft, homologyMk,
          LinearMap.coe_mk, AddHom.coe_mk, raw]
        exact (homologyMk_eq_zero_iff (tensor C D) n _).mpr
          (tensorSingle_mem_boundaries_right C D n p (n - p) (by omega) c d' hd))
  TensorProduct.lift liftBoth.flip

/-- The natural Künneth map `∏_{p : Fin (n+1)} (H_p(C) ⊗_K H_{n-p}(D)) →ₗ[K] H_n(C ⊗ D)`. -/
noncomputable def kunnethMap (n : ℕ) :
    ((p : Fin (n + 1)) → (Homology C p ⊗[K] Homology D (n - p))) →ₗ[K] Homology (tensor C D) n :=
  ∑ p : Fin (n + 1), (kunnethMapComponent C D n p).comp (LinearMap.proj p)

end TensorComplex

section HodgeSplitting

variable {K : Type*} [Field K]

/-- A Hodge-style splitting `C_n = B_n ⊕ H'_n ⊕ L_n` of a chain complex over a field `K`,
together with a contracting homotopy `h_n : C_n → C_{n+1}`. -/
structure HodgeSplitting (C : ChainComplex K) where
  pB : ∀ n, C.X n →ₗ[K] C.X n
  pH : ∀ n, C.X n →ₗ[K] C.X n
  pL : ∀ n, C.X n →ₗ[K] C.X n
  h : ∀ n, C.X n →ₗ[K] C.X (n + 1)
  π : ∀ n, C.X n →ₗ[K] Homology C n
  s : ∀ n, Homology C n →ₗ[K] C.X n
  decomp : ∀ n, pB n + pH n + pL n = LinearMap.id
  pL_zero : pL 0 = 0
  d_comp_h : ∀ n, (C.d n).comp (h n) = pB n
  h_comp_d : ∀ n, (h n).comp (C.d n) = pL (n + 1)
  pB_comp_d : ∀ n, (pB n).comp (C.d n) = C.d n
  d_comp_pB : ∀ n, (C.d n).comp (pB (n + 1)) = 0
  d_comp_pH : ∀ n, (C.d n).comp (pH (n + 1)) = 0
  pB_comp_pH : ∀ n, (pB n).comp (pH n) = 0
  pB_comp_pL : ∀ n, (pB n).comp (pL n) = 0
  pH_comp_pB : ∀ n, (pH n).comp (pB n) = 0
  pH_comp_pL : ∀ n, (pH n).comp (pL n) = 0
  pB_comp_h : ∀ n, (pB (n + 1)).comp (h n) = 0
  pH_comp_h : ∀ n, (pH (n + 1)).comp (h n) = 0
  π_comp_d : ∀ n, (π n).comp (C.d n) = 0
  s_comp_π : ∀ n, (s n).comp (π n) = pH n
  π_comp_s : ∀ n, (π n).comp (s n) = LinearMap.id
  s_mem_cycles : ∀ n y, s n y ∈ cycles C n
  homologyMk_s : ∀ n y, homologyMk C n ⟨s n y, s_mem_cycles n y⟩ = y
  π_cycle : ∀ n (z : cycles C n), π n z = homologyMk C n z

private lemma isCompl_proj_add {V : Type*} [AddCommGroup V] [Module K V]
    {S T : Submodule K V} (hST : IsCompl S T) (x : V) :
    (S.projectionOnto T hST x : V) + (T.projectionOnto S hST.symm x : V) = x := by
  have h := LinearMap.congr_fun (Submodule.subtype_comp_projectionOnto_add_eq_id hST) x
  simpa using h

/-- Every chain complex over a field admits a Hodge-style splitting `C_n = B_n ⊕ H'_n ⊕ L_n`. -/
noncomputable def exists_hodgeSplitting (C : ChainComplex K) : HodgeSplitting C := by
  classical
  let L : ∀ n, Submodule K (C.X n) := fun n => Classical.choose (Submodule.exists_isCompl (cycles C n))
  have hZL : ∀ n, IsCompl (cycles C n) (L n) :=
    fun n => Classical.choose_spec (Submodule.exists_isCompl (cycles C n))
  let Bsub : ∀ n, Submodule K (cycles C n) := fun n => (boundaries C n).comap (cycles C n).subtype
  let Hsub : ∀ n, Submodule K (cycles C n) :=
    fun n => Classical.choose (Submodule.exists_isCompl (Bsub n))
  have hBH : ∀ n, IsCompl (Bsub n) (Hsub n) :=
    fun n => Classical.choose_spec (Submodule.exists_isCompl (Bsub n))
  let qZ : ∀ n, C.X n →ₗ[K] cycles C n := fun n => (cycles C n).projectionOnto (L n) (hZL n)
  let qL : ∀ n, C.X n →ₗ[K] L n := fun n => (L n).projectionOnto (cycles C n) (hZL n).symm
  let qB : ∀ n, cycles C n →ₗ[K] Bsub n := fun n => (Bsub n).projectionOnto (Hsub n) (hBH n)
  let qH : ∀ n, cycles C n →ₗ[K] Hsub n := fun n => (Hsub n).projectionOnto (Bsub n) (hBH n).symm
  let pB : ∀ n, C.X n →ₗ[K] C.X n :=
    fun n => (cycles C n).subtype.comp ((Bsub n).subtype.comp ((qB n).comp (qZ n)))
  let pH : ∀ n, C.X n →ₗ[K] C.X n :=
    fun n => (cycles C n).subtype.comp ((Hsub n).subtype.comp ((qH n).comp (qZ n)))
  let pL : ∀ n, C.X n →ₗ[K] C.X n := fun n => (L n).subtype.comp (qL n)
  -- Equivalence L (n + 1) ≃ₗ[K] boundaries C n via C.d n
  let dL : ∀ n, L (n + 1) →ₗ[K] boundaries C n := fun n =>
    LinearMap.codRestrict (boundaries C n) ((C.d n).comp (L (n + 1)).subtype)
      (fun x => ⟨(x : C.X (n + 1)), rfl⟩)
  have hdL_bij : ∀ n, Function.Bijective (dL n) := fun n => by
    constructor
    · intro x y hxy
      have hsub : C.d n ((x : C.X (n + 1)) - y) = 0 := by
        have := congrArg Subtype.val hxy
        change C.d n ↑x = C.d n ↑y at this
        rw [map_sub, this, sub_self]
      have hmemZ : (x : C.X (n + 1)) - y ∈ cycles C (n + 1) := hsub
      have hmemL : (x : C.X (n + 1)) - y ∈ L (n + 1) := Submodule.sub_mem _ x.2 y.2
      have hbot : (x : C.X (n + 1)) - y ∈ (⊥ : Submodule K (C.X (n + 1))) :=
        (hZL (n + 1)).inf_eq_bot ▸ ⟨hmemZ, hmemL⟩
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · rintro ⟨b, ⟨y, rfl⟩⟩
      have hy : y ∈ cycles C (n + 1) ⊔ L (n + 1) := (hZL (n + 1)).sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hy with ⟨z, hz, l, hl, rfl⟩
      refine ⟨⟨l, hl⟩, Subtype.ext ?_⟩
      have hdz : C.d n z = 0 := hz
      change C.d n l = C.d n (z + l)
      rw [map_add, hdz, zero_add]
  let eL : ∀ n, L (n + 1) ≃ₗ[K] boundaries C n := fun n => LinearEquiv.ofBijective (dL n) (hdL_bij n)
  let BsubToB : ∀ n, Bsub n →ₗ[K] boundaries C n := fun n =>
    { toFun := fun x => ⟨(x : C.X n), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let h : ∀ n, C.X n →ₗ[K] C.X (n + 1) := fun n =>
    (L (n + 1)).subtype.comp ((eL n).symm.toLinearMap.comp ((BsubToB n).comp ((qB n).comp (qZ n))))
  -- Equivalence Hsub n ≃ₗ[K] Homology C n
  let eH_fun : ∀ n, Hsub n →ₗ[K] Homology C n := fun n =>
    (homologyMk C n).comp (Hsub n).subtype
  have heH_bij : ∀ n, Function.Bijective (eH_fun n) := fun n => by
    constructor
    · intro x y hxy
      have hsub : homologyMk C n ((x : cycles C n) - y) = 0 := by
        simp only [eH_fun, LinearMap.comp_apply, Submodule.coe_subtype] at hxy
        rw [map_sub, hxy, sub_self]
      have hmemB : (x : cycles C n) - y ∈ Bsub n :=
        (homologyMk_eq_zero_iff C n _).mp hsub
      have hmemH : (x : cycles C n) - y ∈ Hsub n := Submodule.sub_mem _ x.2 y.2
      have hbot : (x : cycles C n) - y ∈ (⊥ : Submodule K (cycles C n)) :=
        (hBH n).inf_eq_bot ▸ ⟨hmemB, hmemH⟩
      exact Subtype.ext (sub_eq_zero.mp hbot)
    · intro u
      obtain ⟨z, rfl⟩ := homologyMk_surjective C n u
      have hz : z ∈ Bsub n ⊔ Hsub n := (hBH n).sup_eq_top ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp hz with ⟨b, hb, h', hh', rfl⟩
      refine ⟨⟨h', hh'⟩, ?_⟩
      simp only [eH_fun, LinearMap.comp_apply, Submodule.coe_subtype, map_add]
      have hb0 : homologyMk C n b = 0 := (homologyMk_eq_zero_iff C n b).mpr hb
      rw [hb0, zero_add]
  let eH : ∀ n, Hsub n ≃ₗ[K] Homology C n := fun n => LinearEquiv.ofBijective (eH_fun n) (heH_bij n)
  let π : ∀ n, C.X n →ₗ[K] Homology C n := fun n => (homologyMk C n).comp (qZ n)
  let s : ∀ n, Homology C n →ₗ[K] C.X n := fun n =>
    (cycles C n).subtype.comp ((Hsub n).subtype.comp (eH n).symm.toLinearMap)
  refine
    { pB := pB
      pH := pH
      pL := pL
      h := h
      π := π
      s := s
      decomp := fun n => by
        ext x
        simp only [LinearMap.add_apply, LinearMap.id_apply, pB, pH, pL, LinearMap.comp_apply,
          Submodule.coe_subtype]
        have h1 := isCompl_proj_add (hBH n) (qZ n x)
        have h2 := isCompl_proj_add (hZL n) x
        have h1' : ((qB n (qZ n x) : cycles C n) : C.X n) + ((qH n (qZ n x) : cycles C n) : C.X n) =
            (qZ n x : C.X n) := congrArg Subtype.val h1
        rw [h1', h2]
      pL_zero := by
        ext x
        simp only [pL, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.zero_apply]
        have hx : (qL 0 x : C.X 0) ∈ cycles C 0 := trivial
        exact (Submodule.mem_bot K).mp ((hZL 0).inf_eq_bot ▸ ⟨hx, (qL 0 x).2⟩)
      d_comp_h := fun n => by
        ext x
        simp only [LinearMap.comp_apply, h, pB, Submodule.coe_subtype]
        have he := (eL n).apply_symm_apply ((BsubToB n) ((qB n) ((qZ n) x)))
        exact congrArg Subtype.val he
      h_comp_d := fun n => by
        ext y
        simp only [LinearMap.comp_apply, h, pL, Submodule.coe_subtype]
        have hy := isCompl_proj_add (hZL (n + 1)) y
        have hdy : C.d n y = C.d n (qL (n + 1) y : C.X (n + 1)) := by
          conv_lhs => rw [← hy]
          rw [map_add]
          have hdz : C.d n (qZ (n + 1) y : C.X (n + 1)) = 0 := (qZ (n + 1) y).2
          rw [hdz, zero_add]
        have hmemZ : C.d n y ∈ cycles C n :=
          boundaries_le_cycles C n ⟨y, rfl⟩
        have hqZ : qZ n (C.d n y) = ⟨C.d n y, hmemZ⟩ :=
          Submodule.projectionOnto_apply_left (hZL n) ⟨C.d n y, hmemZ⟩
        have hmemB : (⟨C.d n y, hmemZ⟩ : cycles C n) ∈ Bsub n := ⟨y, rfl⟩
        have hqB : qB n ⟨C.d n y, hmemZ⟩ = ⟨⟨C.d n y, hmemZ⟩, hmemB⟩ :=
          Submodule.projectionOnto_apply_left (hBH n) ⟨⟨C.d n y, hmemZ⟩, hmemB⟩
        rw [hqZ, hqB]
        have h_eq : (BsubToB n) ⟨⟨C.d n y, hmemZ⟩, hmemB⟩ = dL n (qL (n + 1) y) := by
          ext
          exact hdy
        rw [h_eq]
        change ((eL n).symm (eL n (qL (n + 1) y)) : C.X (n + 1)) = _
        rw [(eL n).symm_apply_apply]
      pB_comp_d := fun n => by
        ext y
        simp only [LinearMap.comp_apply, pB, Submodule.coe_subtype]
        have hmemZ : C.d n y ∈ cycles C n := boundaries_le_cycles C n ⟨y, rfl⟩
        have hqZ : qZ n (C.d n y) = ⟨C.d n y, hmemZ⟩ :=
          Submodule.projectionOnto_apply_left (hZL n) ⟨C.d n y, hmemZ⟩
        have hmemB : (⟨C.d n y, hmemZ⟩ : cycles C n) ∈ Bsub n := ⟨y, rfl⟩
        have hqB : qB n ⟨C.d n y, hmemZ⟩ = ⟨⟨C.d n y, hmemZ⟩, hmemB⟩ :=
          Submodule.projectionOnto_apply_left (hBH n) ⟨⟨C.d n y, hmemZ⟩, hmemB⟩
        rw [hqZ, hqB]
      d_comp_pB := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pB, Submodule.coe_subtype, LinearMap.zero_apply]
        exact ((qB (n + 1) (qZ (n + 1) x) : cycles C (n + 1))).2
      d_comp_pH := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pH, Submodule.coe_subtype, LinearMap.zero_apply]
        exact ((qH (n + 1) (qZ (n + 1) x) : cycles C (n + 1))).2
      pB_comp_pH := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pB, pH, Submodule.coe_subtype, LinearMap.zero_apply]
        have hqZ : qZ n ((qH n (qZ n x) : cycles C n) : C.X n) =
            (qH n (qZ n x) : cycles C n) :=
          Submodule.projectionOnto_apply_left (hZL n) _
        rw [hqZ]
        have hqB : qB n (qH n (qZ n x) : cycles C n) = 0 :=
          Submodule.projectionOnto_apply_right (hBH n) (qH n (qZ n x))
        simp [hqB]
      pB_comp_pL := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pB, pL, Submodule.coe_subtype, LinearMap.zero_apply]
        have hqZ : qZ n (qL n x : C.X n) = 0 :=
          Submodule.projectionOnto_apply_right (hZL n) (qL n x)
        simp [hqZ]
      pH_comp_pB := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pH, pB, Submodule.coe_subtype, LinearMap.zero_apply]
        have hqZ : qZ n ((qB n (qZ n x) : cycles C n) : C.X n) =
            (qB n (qZ n x) : cycles C n) :=
          Submodule.projectionOnto_apply_left (hZL n) _
        rw [hqZ]
        have hqH : qH n (qB n (qZ n x) : cycles C n) = 0 :=
          Submodule.projectionOnto_apply_right (hBH n).symm (qB n (qZ n x))
        simp [hqH]
      pH_comp_pL := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pH, pL, Submodule.coe_subtype, LinearMap.zero_apply]
        have hqZ : qZ n (qL n x : C.X n) = 0 :=
          Submodule.projectionOnto_apply_right (hZL n) (qL n x)
        simp [hqZ]
      pB_comp_h := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pB, h, Submodule.coe_subtype, LinearMap.zero_apply]
        have hqZ : qZ (n + 1) ((eL n).symm (BsubToB n (qB n (qZ n x))) : L (n + 1)) = 0 :=
          Submodule.projectionOnto_apply_right (hZL (n + 1)) _
        simp [hqZ]
      pH_comp_h := fun n => by
        ext x
        simp only [LinearMap.comp_apply, pH, h, Submodule.coe_subtype, LinearMap.zero_apply]
        have hqZ : qZ (n + 1) ((eL n).symm (BsubToB n (qB n (qZ n x))) : L (n + 1)) = 0 :=
          Submodule.projectionOnto_apply_right (hZL (n + 1)) _
        simp [hqZ]
      π_comp_d := fun n => by
        ext y
        simp only [LinearMap.comp_apply, π, LinearMap.zero_apply]
        have hmemZ : C.d n y ∈ cycles C n := boundaries_le_cycles C n ⟨y, rfl⟩
        have hqZ : qZ n (C.d n y) = ⟨C.d n y, hmemZ⟩ :=
          Submodule.projectionOnto_apply_left (hZL n) ⟨C.d n y, hmemZ⟩
        rw [hqZ]
        exact (homologyMk_eq_zero_iff C n _).mpr ⟨y, rfl⟩
      s_comp_π := fun n => by
        ext x
        simp only [LinearMap.comp_apply, s, π, pH, Submodule.coe_subtype]
        have hq : homologyMk C n (qZ n x) =
            eH n (qH n (qZ n x)) := by
          have hz := isCompl_proj_add (hBH n) (qZ n x)
          conv_lhs => rw [← hz]
          rw [map_add]
          have hb0 : homologyMk C n (qB n (qZ n x) : cycles C n) = 0 :=
            (homologyMk_eq_zero_iff C n _).mpr (qB n (qZ n x)).2
          rw [hb0, zero_add]
          rfl
        rw [hq]
        change (((eH n).symm (eH n (qH n (qZ n x))) : Hsub n) : C.X n) = _
        rw [LinearEquiv.symm_apply_apply]
      π_comp_s := fun n => by
        apply LinearMap.ext
        intro y
        simp only [LinearMap.comp_apply, π, s, LinearMap.id_apply, Submodule.coe_subtype,
          LinearEquiv.coe_toLinearMap]
        have hqZ : qZ n (((eH n).symm y : Hsub n) : cycles C n) = (eH n).symm y :=
          Submodule.projectionOnto_apply_left (hZL n) _
        rw [hqZ]
        exact (eH n).apply_symm_apply y
      s_mem_cycles := fun n y => (((eH n).symm y : Hsub n) : cycles C n).2
      homologyMk_s := fun n y => (eH n).apply_symm_apply y
      π_cycle := fun n z => by
        simp only [π, LinearMap.comp_apply]
        have hqZ : qZ n (z : C.X n) = z :=
          Submodule.projectionOnto_apply_left (hZL n) z
        rw [hqZ] }

end HodgeSplitting

section KunnethTheorem

variable {K : Type*} [Field K]

/-- Projection from `(C ⊗ D)_n` to `∏_{p : Fin (n+1)} H_p(C) ⊗_K H_{n-p}(D)` using
a Hodge splitting of `C` and `D`. -/
noncomputable def kunnethProj (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    tensorObj C D n →ₗ[K] ((p : Fin (n + 1)) → (Homology C p ⊗[K] Homology D (n - p))) where
  toFun x p := TensorProduct.map (SC.π p) (SD.π (n - p)) (x p)
  map_add' x y := by
    ext p
    simp [map_add]
  map_smul' r x := by
    ext p
    simp [map_smul]

private lemma kunnethProj_apply (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ)
    (x : tensorObj C D n) (p : Fin (n + 1)) :
    kunnethProj C D SC SD n x p = TensorProduct.map (SC.π p) (SD.π (n - p)) (x p) := rfl

private lemma kunnethProj_comp_tensorDiff (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    (kunnethProj C D SC SD n).comp (tensorDiff C D n) = 0 := by
  refine tensorObj_ext_single (M := (p : Fin (n + 1)) → (Homology C p ⊗[K] Homology D (n - p)))
    C D fun p q hpq c d' => ?_
  ext r
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Pi.zero_apply]
  cases p with
  | zero =>
    cases q with
    | zero => omega
    | succ q =>
      rw [tensorDiff_single_zero_succ]
      simp only [kunnethProj_apply, tensorSingle_proj_eq]
      split_ifs with hr
      · rcases r with ⟨rv, hrv⟩
        dsimp at hr
        subst rv
        have hqn : q = n := by omega
        subst q
        simp only [Nat.sub_zero, reindex_rfl, TensorProduct.map_tmul]
        have h0 : SD.π n (D.d n d') = 0 := LinearMap.congr_fun (SD.π_comp_d n) d'
        rw [h0, TensorProduct.tmul_zero]
      · simp
  | succ p =>
    cases q with
    | zero =>
      rw [tensorDiff_single_succ_left]
      simp only [kunnethProj_apply, tensorSingle_proj_eq]
      split_ifs with hr
      · rcases r with ⟨rv, hrv⟩
        dsimp at hr
        subst rv
        have hpn : n = p := by omega
        subst n
        simp only [reindex_rfl, TensorProduct.map_tmul]
        have h0 : SC.π p (C.d p c) = 0 := LinearMap.congr_fun (SC.π_comp_d p) c
        rw [h0, TensorProduct.zero_tmul]
      · simp
    | succ q =>
      rw [tensorDiff_single_succ_succ, map_add, map_smul]
      simp only [Pi.add_apply, Pi.smul_apply, kunnethProj_apply, tensorSingle_proj_eq]
      have h0C : SC.π p (C.d p c) = 0 := LinearMap.congr_fun (SC.π_comp_d p) c
      have h0D : SD.π q (D.d q d') = 0 := LinearMap.congr_fun (SD.π_comp_d q) d'
      by_cases hr1 : (r : ℕ) = p
      · have hr2 : (r : ℕ) ≠ p + 1 := by omega
        rcases r with ⟨rv, hrv⟩
        dsimp at hr1 hr2
        subst rv
        simp only [hr2, ↓reduceDIte, reindex_rfl, TensorProduct.map_tmul, map_zero, smul_zero,
          add_zero]
        rw [h0C, TensorProduct.zero_tmul]
      · by_cases hr2 : (r : ℕ) = p + 1
        · rcases r with ⟨rv, hrv⟩
          dsimp at hr1 hr2
          subst rv
          have hq' : n - (p + 1) = q := by omega
          simp only [hr1, ↓reduceDIte, reindex_rfl, TensorProduct.map_tmul, map_zero, zero_add]
          have h0D' : SD.π (n - (p + 1)) (reindex (by omega) D (D.d q d')) = 0 := by
            subst hq'
            exact h0D
          rw [h0D', TensorProduct.tmul_zero, smul_zero]
        · simp [hr1, hr2]

private noncomputable def kunnethProjCycles (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    cycles (tensor C D) n →ₗ[K] ((p : Fin (n + 1)) → (Homology C p ⊗[K] Homology D (n - p))) :=
  (kunnethProj C D SC SD n).comp (cycles (tensor C D) n).subtype

private lemma kunnethProjCycles_ker (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    (boundaries (tensor C D) n).comap (cycles (tensor C D) n).subtype ≤
      LinearMap.ker (kunnethProjCycles C D SC SD n) := by
  rintro z ⟨w, hw⟩
  simp only [LinearMap.mem_ker, kunnethProjCycles]
  change kunnethProj C D SC SD n z.1 = 0
  have h0 : kunnethProj C D SC SD n (tensorDiff C D n w) = 0 := by
    change ((kunnethProj C D SC SD n).comp (tensorDiff C D n)) w = 0
    rw [kunnethProj_comp_tensorDiff C D SC SD n]
    rfl
  have hw' : tensorDiff C D n w = z.1 := hw
  rw [← hw']
  exact h0

/-- The inverse Künneth map `H_n(C ⊗ D) →ₗ[K] ∏_{p : Fin (n+1)} H_p(C) ⊗_K H_{n-p}(D)`
induced by `kunnethProj`. -/
noncomputable def kunnethInv (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    Homology (tensor C D) n →ₗ[K] ((p : Fin (n + 1)) → (Homology C p ⊗[K] Homology D (n - p))) :=
  let g := ((boundaries (tensor C D) n).comap (cycles (tensor C D) n).subtype).liftQ
    (kunnethProjCycles C D SC SD n) (kunnethProjCycles_ker C D SC SD n)
  { toFun := g
    map_add' := g.map_add
    map_smul' := g.map_smul }

private lemma kunnethInv_homologyMk (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ)
    (z : cycles (tensor C D) n) :
    kunnethInv C D SC SD n (homologyMk (tensor C D) n z) = kunnethProj C D SC SD n z.1 := by
  rfl

private lemma kunnethInv_comp_kunnethMap (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    (kunnethInv C D SC SD n).comp (kunnethMap C D n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  have hx : x = ∑ p : Fin (n + 1), Pi.single p (x p) := by
    ext q
    simp [Finset.sum_apply]
  rw [hx, LinearMap.comp_apply, map_sum, map_sum, LinearMap.id_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  induction x p using TensorProduct.inductionOn with
  | tmul u v =>
    obtain ⟨c, rfl⟩ := homologyMk_surjective C p u
    obtain ⟨d', rfl⟩ := homologyMk_surjective D (n - p) v
    have hk : kunnethMap C D n (Pi.single p (homologyMk C p c ⊗ₜ[K] homologyMk D (n - p) d')) =
        homologyMk (tensor C D) n
          ⟨tensorSingle C D n p (n - p) (by omega) ((c : C.X p) ⊗ₜ[K] (d' : D.X (n - p))),
            tensorSingle_mem_cycles C D n p (n - p) (by omega) c d'⟩ := by
      simp only [kunnethMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [Finset.sum_eq_single p]
      · simp [kunnethMapComponent, homologyMk, Pi.single_eq_same]
      · intro q _ hqp
        simp [Pi.single_eq_of_ne hqp]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [hk, kunnethInv_homologyMk]
    ext r
    simp only [kunnethProj_apply, tensorSingle_proj_eq]
    by_cases hr : (r : ℕ) = p
    · have hrp : r = p := Fin.ext hr
      subst hrp
      simp [SC.π_cycle, SD.π_cycle, Pi.single_eq_same]
    · have hrp : r ≠ p := fun h => hr (congrArg Fin.val h)
      simp [hr, Pi.single_eq_of_ne hrp]
  | add a b ha hb =>
    rw [Pi.single_add, map_add, map_add, ha, hb]

private noncomputable def liftH_C (C D : ChainComplex K) (SC : HodgeSplitting C) (n : ℕ) :
    tensorObj C D n →ₗ[K] tensorObj C D (n + 1) :=
  ∑ p : Fin (n + 1),
    (tensorSingle C D (n + 1) (p + 1) (n - p) (by omega)).comp
      ((TensorProduct.map (SC.h p) LinearMap.id).comp (LinearMap.proj p))

private noncomputable def liftH_D (C D : ChainComplex K) (SC : HodgeSplitting C)
    (SD : HodgeSplitting D) (n : ℕ) :
    tensorObj C D n →ₗ[K] tensorObj C D (n + 1) :=
  ∑ p : Fin (n + 1),
    ((-1 : K) ^ (p : ℕ)) •
      ((tensorSingle C D (n + 1) p (n - p + 1) (by omega)).comp
        ((TensorProduct.map (SC.pH p) (SD.h (n - p))).comp (LinearMap.proj p)))

private lemma liftH_C_single (C D : ChainComplex K) (SC : HodgeSplitting C) (n : ℕ)
    (p q : ℕ) (hpq : p + q = n) (c : C.X p) (d' : D.X q) :
    liftH_C C D SC n (tensorSingle C D n p q hpq (c ⊗ₜ[K] d')) =
      tensorSingle C D (n + 1) (p + 1) q (by omega) ((SC.h p c) ⊗ₜ[K] d') := by
  simp only [liftH_C, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · have hq : n - p = q := by omega
    subst hq
    simp [tensorSingle_proj_eq]
  · intro r _ hr
    have hrp : (r : ℕ) ≠ p := fun h => hr (Fin.ext h)
    simp [tensorSingle_proj_eq, hrp]
  · intro hp; exact absurd (Finset.mem_univ _) hp

private lemma liftH_D_single (C D : ChainComplex K) (SC : HodgeSplitting C)
    (SD : HodgeSplitting D) (n p q : ℕ) (hpq : p + q = n) (c : C.X p) (d' : D.X q) :
    liftH_D C D SC SD n (tensorSingle C D n p q hpq (c ⊗ₜ[K] d')) =
      ((-1 : K) ^ p) • tensorSingle C D (n + 1) p (q + 1) (by omega)
        ((SC.pH p c) ⊗ₜ[K] (SD.h q d')) := by
  simp only [liftH_D, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single (⟨p, by omega⟩ : Fin (n + 1))]
  · have hq : n - p = q := by omega
    subst hq
    simp [tensorSingle_proj_eq]
  · intro r _ hr
    have hrp : (r : ℕ) ≠ p := fun h => hr (Fin.ext h)
    simp [tensorSingle_proj_eq, hrp]
  · intro hp; exact absurd (Finset.mem_univ _) hp

private lemma pB_left_tensorDiff_liftH_C (C D : ChainComplex K) (SC : HodgeSplitting C) (n : ℕ) :
    (LinearMap.pi fun (p : Fin (n + 1)) =>
        (TensorProduct.map (SC.pB p) LinearMap.id).comp (LinearMap.proj p)).comp
      ((tensorDiff C D n).comp (liftH_C C D SC n)) =
    LinearMap.pi fun (p : Fin (n + 1)) =>
      (TensorProduct.map (SC.pB p) LinearMap.id).comp (LinearMap.proj p) := by
  refine tensorObj_ext_single C D fun p q hpq c d' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, liftH_C_single]
  ext r
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  have hd_h : C.d p (SC.h p c) = SC.pB p c := LinearMap.congr_fun (SC.d_comp_h p) c
  have hpB_h : SC.pB (p + 1) (SC.h p c) = 0 := LinearMap.congr_fun (SC.pB_comp_h p) c
  have hpB_idem : SC.pB p (SC.pB p c) = SC.pB p c := by
    have hdec := congrArg (SC.pB p) (LinearMap.congr_fun (SC.decomp p) c)
    have h1 : SC.pB p (SC.pH p c) = 0 := LinearMap.congr_fun (SC.pB_comp_pH p) c
    have h2 : SC.pB p (SC.pL p c) = 0 := LinearMap.congr_fun (SC.pB_comp_pL p) c
    simp only [LinearMap.add_apply, LinearMap.id_apply, map_add] at hdec
    rw [h1, h2, add_zero, add_zero] at hdec
    exact hdec
  cases q with
  | zero =>
    rw [tensorDiff_single_succ_left, hd_h]
    simp only [tensorSingle_proj_eq]
    by_cases hr : (r : ℕ) = p
    · rcases r with ⟨rv, hrv⟩
      dsimp at hr
      subst hr
      simp [hpB_idem]
    · simp [hr]
  | succ q =>
    rw [tensorDiff_single_succ_succ, hd_h]
    dsimp only [Pi.add_apply, Pi.smul_apply]
    rw [map_add, map_smul]
    simp only [tensorSingle_proj_eq]
    by_cases h1 : (r : ℕ) = p
    · have h2 : (r : ℕ) ≠ p + 1 := by omega
      simp [h1]
      rcases r with ⟨rv, hrv⟩
      dsimp at h1
      subst h1
      simp [hpB_idem]
    · by_cases h2 : (r : ℕ) = p + 1
      · simp [h2]
        rcases r with ⟨rv, hrv⟩
        dsimp at h2
        subst h2
        simp [hpB_h]
      · simp [h1, h2]

private lemma pH_left_tensorDiff_liftH_C (C D : ChainComplex K) (SC : HodgeSplitting C) (n : ℕ) :
    (LinearMap.pi fun (p : Fin (n + 1)) =>
        (TensorProduct.map (SC.pH p) LinearMap.id).comp (LinearMap.proj p)).comp
      ((tensorDiff C D n).comp (liftH_C C D SC n)) = 0 := by
  refine tensorObj_ext_single C D fun p q hpq c d' => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, liftH_C_single]
  ext r
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.zero_apply,
    Pi.zero_apply]
  have hd_h : C.d p (SC.h p c) = SC.pB p c := LinearMap.congr_fun (SC.d_comp_h p) c
  have hpH_B : SC.pH p (SC.pB p c) = 0 := LinearMap.congr_fun (SC.pH_comp_pB p) c
  have hpH_h : SC.pH (p + 1) (SC.h p c) = 0 := LinearMap.congr_fun (SC.pH_comp_h p) c
  cases q with
  | zero =>
    rw [tensorDiff_single_succ_left, hd_h]
    simp only [tensorSingle_proj_eq]
    split_ifs with hr
    · rcases r with ⟨rv, hrv⟩
      dsimp at hr
      subst hr
      simp [hpH_B]
    · simp
  | succ q =>
    rw [tensorDiff_single_succ_succ, hd_h]
    dsimp only [Pi.add_apply, Pi.smul_apply]
    rw [map_add, map_smul]
    simp only [tensorSingle_proj_eq]
    by_cases h1 : (r : ℕ) = p
    · have h2 : (r : ℕ) ≠ p + 1 := by omega
      simp [h1]
      rcases r with ⟨rv, hrv⟩
      dsimp at h1
      subst h1
      simp [hpH_B]
    · by_cases h2 : (r : ℕ) = p + 1
      · simp [h2]
        rcases r with ⟨rv, hrv⟩
        dsimp at h2
        subst h2
        simp [hpH_h]
      · simp [h1, h2]

private lemma tensorDiff_liftH_D (C D : ChainComplex K) (SC : HodgeSplitting C)
    (SD : HodgeSplitting D) (n : ℕ) :
    (tensorDiff C D n).comp (liftH_D C D SC SD n) =
      LinearMap.pi fun (p : Fin (n + 1)) =>
        (TensorProduct.map (SC.pH p) (SD.pB (n - p))).comp (LinearMap.proj p) := by
  refine tensorObj_ext_single C D fun p q hpq c d' => ?_
  rw [LinearMap.comp_apply, liftH_D_single, map_smul]
  have hd_h : D.d q (SD.h q d') = SD.pB q d' := LinearMap.congr_fun (SD.d_comp_h q) d'
  ext r
  simp only [Pi.smul_apply, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  cases p with
  | zero =>
    rw [tensorDiff_single_zero_succ, hd_h, pow_zero, one_smul]
    simp only [tensorSingle_proj_eq]
    split_ifs with hr
    · rcases r with ⟨rv, hrv⟩
      dsimp at hr
      subst hr
      have hqn : q = n := by omega
      subst hqn
      simp
    · simp
  | succ p =>
    rw [tensorDiff_single_succ_succ, hd_h]
    have hcH : C.d p (SC.pH (p + 1) c) = 0 := LinearMap.congr_fun (SC.d_comp_pH p) c
    rw [hcH, TensorProduct.zero_tmul, map_zero, zero_add]
    dsimp only [Pi.smul_apply]
    rw [smul_smul, ← pow_add]
    have hpow : (-1 : K) ^ ((p + 1) + (p + 1)) = 1 := by
      rw [← two_mul, pow_mul]
      norm_num
    rw [hpow, one_smul]
    simp only [tensorSingle_proj_eq]
    split_ifs with hr
    · rcases r with ⟨rv, hrv⟩
      dsimp at hr
      subst hr
      have hq' : n - (p + 1) = q := by omega
      subst hq'
      simp
    · simp

private lemma cycle_mem_boundaries_of_pH_eq_zero (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ)
    (w : tensorObj C D n) (hw : w ∈ cycles (tensor C D) n)
    (hwH : ∀ p : Fin (n + 1), TensorProduct.map (SC.pH p) (SD.pH (n - p)) (w p) = 0) :
    w ∈ boundaries (tensor C D) n := by
  let w₁ : tensorObj C D n := w - tensorDiff C D n (liftH_C C D SC n w)
  have hw₁_cyc : w₁ ∈ cycles (tensor C D) n :=
    Submodule.sub_mem _ hw (boundaries_le_cycles (tensor C D) n ⟨liftH_C C D SC n w, rfl⟩)
  have hw₁_pB : ∀ p : Fin (n + 1),
      TensorProduct.map (SC.pB p) LinearMap.id (w₁ p) = 0 := by
    intro p
    have h := LinearMap.congr_fun (pB_left_tensorDiff_liftH_C C D SC n) w
    have hp := congrFun h p
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply] at hp
    simp only [w₁, Pi.sub_apply, map_sub, hp, sub_self]
  have hw₁_pH : ∀ p : Fin (n + 1),
      TensorProduct.map (SC.pH p) (SD.pH (n - p)) (w₁ p) = 0 := by
    intro p
    have h := LinearMap.congr_fun (pH_left_tensorDiff_liftH_C C D SC n) w
    have hp := congrFun h p
    simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply,
      LinearMap.zero_apply, Pi.zero_apply] at hp
    have hp' : TensorProduct.map (SC.pH p) LinearMap.id (tensorDiff C D n (liftH_C C D SC n w) p) = 0 := hp
    have hcomp : TensorProduct.map (SC.pH p) (SD.pH (n - p)) =
        (TensorProduct.map LinearMap.id (SD.pH (n - p))).comp
          (TensorProduct.map (SC.pH p) LinearMap.id) := by
      ext c d'
      simp
    dsimp only [w₁]
    rw [Pi.sub_apply, map_sub, hwH p, hcomp, LinearMap.comp_apply, hp', map_zero, sub_zero]
  let w₂ : tensorObj C D n := w₁ - tensorDiff C D n (liftH_D C D SC SD n w₁)
  have hw₂_cyc : w₂ ∈ cycles (tensor C D) n :=
    Submodule.sub_mem _ hw₁_cyc (boundaries_le_cycles (tensor C D) n ⟨liftH_D C D SC SD n w₁, rfl⟩)
  have hdiff_D : ∀ p : Fin (n + 1),
      tensorDiff C D n (liftH_D C D SC SD n w₁) p =
        TensorProduct.map (SC.pH p) (SD.pB (n - p)) (w₁ p) := by
    intro p
    have h := LinearMap.congr_fun (tensorDiff_liftH_D C D SC SD n) w₁
    have hp := congrFun h p
    simpa [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply] using hp
  have hw₂_pB : ∀ p : Fin (n + 1),
      TensorProduct.map (SC.pB p) LinearMap.id (w₂ p) = 0 := by
    intro p
    simp only [w₂, Pi.sub_apply, map_sub, hw₁_pB p, hdiff_D p]
    have hcomp : (TensorProduct.map (SC.pB p) LinearMap.id).comp
        (TensorProduct.map (SC.pH p) (SD.pB (n - p))) = 0 := by
      ext c d'
      have h0 : SC.pB p (SC.pH p c) = 0 := LinearMap.congr_fun (SC.pB_comp_pH p) c
      simp [h0]
    have h0 := LinearMap.congr_fun hcomp (w₁ p)
    simpa [LinearMap.comp_apply] using h0
  have hw₂_pHB : ∀ p : Fin (n + 1),
      TensorProduct.map (SC.pH p) (SD.pB (n - p)) (w₂ p) = 0 := by
    intro p
    simp only [w₂, Pi.sub_apply, map_sub, hdiff_D p]
    have hcomp : (TensorProduct.map (SC.pH p) (SD.pB (n - p))).comp
        (TensorProduct.map (SC.pH p) (SD.pB (n - p))) =
        TensorProduct.map (SC.pH p) (SD.pB (n - p)) := by
      ext c d'
      have hc : SC.pH p (SC.pH p c) = SC.pH p c := by
        have h1 := LinearMap.congr_fun (SC.s_comp_π p) c
        have h1' := LinearMap.congr_fun (SC.s_comp_π p) (SC.pH p c)
        have h2 := LinearMap.congr_fun (SC.π_comp_s p) (SC.π p c)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1 h1' h2
        rw [← h1', ← h1, h2, h1]
      have hd : SD.pB (n - p) (SD.pB (n - p) d') = SD.pB (n - p) d' := by
        have h1 := LinearMap.congr_fun (SD.d_comp_h (n - p)) d'
        have h2 := LinearMap.congr_fun (SD.pB_comp_d (n - p)) (SD.h (n - p) d')
        simp only [LinearMap.comp_apply] at h1 h2
        calc SD.pB (n - p) (SD.pB (n - p) d') = SD.pB (n - p) (D.d (n - p) (SD.h (n - p) d')) := by
              rw [← h1]
            _ = D.d (n - p) (SD.h (n - p) d') := h2
            _ = SD.pB (n - p) d' := h1
      simp [hc, hd]
    have h0 := LinearMap.congr_fun hcomp (w₁ p)
    simp only [LinearMap.comp_apply] at h0
    rw [h0, sub_self]
  have hw₂_pHH : ∀ p : Fin (n + 1),
      TensorProduct.map (SC.pH p) (SD.pH (n - p)) (w₂ p) = 0 := by
    intro p
    simp only [w₂, Pi.sub_apply, map_sub, hw₁_pH p, hdiff_D p]
    have hcomp : (TensorProduct.map (SC.pH p) (SD.pH (n - p))).comp
        (TensorProduct.map (SC.pH p) (SD.pB (n - p))) = 0 := by
      ext c d'
      have h0 : SD.pH (n - p) (SD.pB (n - p) d') = 0 :=
        LinearMap.congr_fun (SD.pH_comp_pB (n - p)) d'
      simp [h0]
    have h0 := LinearMap.congr_fun hcomp (w₁ p)
    simpa [LinearMap.comp_apply] using h0
  have hw₂_zero : w₂ = 0 := by
    cases n with
    | zero =>
      ext p
      fin_cases p
      change w₂ 0 = 0
      have hC : SC.pB 0 + SC.pH 0 = LinearMap.id := by
        have h := SC.decomp 0
        rw [SC.pL_zero, add_zero] at h
        exact h
      have hD : SD.pB 0 + SD.pH 0 = LinearMap.id := by
        have h := SD.decomp 0
        rw [SD.pL_zero, add_zero] at h
        exact h
      have hidC : TensorProduct.map (SC.pB 0) LinearMap.id (w₂ 0) +
          TensorProduct.map (SC.pH 0) LinearMap.id (w₂ 0) = w₂ 0 := by
        have hmap : TensorProduct.map (SC.pB 0) (LinearMap.id : D.X 0 →ₗ[K] D.X 0) +
            TensorProduct.map (SC.pH 0) (LinearMap.id : D.X 0 →ₗ[K] D.X 0) =
            (LinearMap.id : (C.X 0 ⊗[K] D.X 0) →ₗ[K] (C.X 0 ⊗[K] D.X 0)) := by
          ext c d'
          have := LinearMap.congr_fun hC c
          simp only [LinearMap.add_apply, LinearMap.id_apply] at this
          simp [← TensorProduct.add_tmul, this]
        exact LinearMap.congr_fun hmap (w₂ 0)
      have hidD : TensorProduct.map (SC.pH 0) (SD.pB 0) (w₂ 0) +
          TensorProduct.map (SC.pH 0) (SD.pH 0) (w₂ 0) =
          TensorProduct.map (SC.pH 0) LinearMap.id (w₂ 0) := by
        have hmap : TensorProduct.map (SC.pH 0) (SD.pB 0) +
            TensorProduct.map (SC.pH 0) (SD.pH 0) =
            TensorProduct.map (SC.pH 0) (LinearMap.id : D.X 0 →ₗ[K] D.X 0) := by
          ext c d'
          have := LinearMap.congr_fun hD d'
          simp only [LinearMap.add_apply, LinearMap.id_apply] at this
          simp [← TensorProduct.tmul_add, this]
        exact LinearMap.congr_fun hmap (w₂ 0)
      have h0B := hw₂_pB 0
      have h0HB := hw₂_pHB 0
      have h0HH := hw₂_pHH 0
      dsimp only [Nat.sub_zero, Fin.coe_ofNat_eq_mod, Nat.zero_mod] at h0B h0HB h0HH
      rw [← hidC, h0B, ← hidD, h0HB, h0HH]
      simp
    | succ k =>
      have hw₂_diff : tensorDiff C D k w₂ = 0 := hw₂_cyc
      have hw₂_pL : ∀ p : Fin (k + 2),
          TensorProduct.map (SC.pL p) LinearMap.id (w₂ p) = 0 := by
        intro p
        rcases p with ⟨pv, hpv⟩
        cases pv with
        | zero =>
          have h0 : TensorProduct.map (SC.pL 0) (LinearMap.id : D.X (k + 1) →ₗ[K] D.X (k + 1)) = 0 := by
            ext c d'
            simp [SC.pL_zero]
          exact LinearMap.congr_fun h0 (w₂ ⟨0, hpv⟩)
        | succ pv =>
          let p' : Fin (k + 1) := ⟨pv, by omega⟩
          have hdiff_p' := congrFun hw₂_diff p'
          simp only [tensorDiff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
            LinearMap.proj_apply, Pi.zero_apply] at hdiff_p'
          have h_app := congrArg (TensorProduct.map (SC.pB p') LinearMap.id) hdiff_p'
          rw [map_add, map_zero] at h_app
          have h_right0 : TensorProduct.map (SC.pB p') LinearMap.id
              ((tensorRight C D k p') ((TensorProduct.congr (LinearEquiv.refl K (C.X p'))
                (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)) (w₂ p'.castSucc))) = 0 := by
            have hcomm : (TensorProduct.map (SC.pB p') LinearMap.id).comp
                ((tensorRight C D k p').comp
                  (TensorProduct.congr (LinearEquiv.refl K (C.X p'))
                    (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).toLinearMap) =
                ((tensorRight C D k p').comp
                  (TensorProduct.congr (LinearEquiv.refl K (C.X p'))
                    (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).toLinearMap).comp
                  (TensorProduct.map (SC.pB p') LinearMap.id) := by
              ext c d'
              simp [tensorRight]
            have h_eq := LinearMap.congr_fun hcomm (w₂ p'.castSucc)
            simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h_eq
            have h0 := hw₂_pB p'.castSucc
            simp only [Fin.val_castSucc] at h0
            rw [h_eq, h0, map_zero, map_zero]
          simp only [LinearEquiv.coe_toLinearMap] at h_app
          rw [h_right0, add_zero] at h_app
          have h_left : TensorProduct.map (SC.pB p') LinearMap.id
              ((tensorLeft C D k p') ((TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
                (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)) (w₂ p'.succ))) =
              (tensorLeft C D k p') ((TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
                (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)) (w₂ p'.succ)) := by
            have hcomm : (TensorProduct.map (SC.pB p') LinearMap.id).comp (tensorLeft C D k p') =
                tensorLeft C D k p' := by
              apply TensorProduct.ext'
              intro c d'
              have := LinearMap.congr_fun (SC.pB_comp_d p') c
              simp only [LinearMap.comp_apply, LinearMap.id_apply, tensorLeft,
                TensorProduct.map_tmul] at this ⊢
              rw [this]
            exact LinearMap.congr_fun hcomm _
          rw [h_left] at h_app
          have h_h := congrArg (TensorProduct.map (SC.h p') LinearMap.id) h_app
          rw [map_zero] at h_h
          have hcomp : (TensorProduct.map (SC.h p') LinearMap.id).comp
              ((tensorLeft C D k p').comp
                (TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
                  (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)).toLinearMap) =
              (TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
                (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)).toLinearMap.comp
                (TensorProduct.map (SC.pL (p' + 1)) LinearMap.id) := by
            apply TensorProduct.ext'
            intro c d'
            have := LinearMap.congr_fun (SC.h_comp_d p') c
            simp only [LinearMap.comp_apply, LinearMap.id_apply, tensorLeft,
              TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap,
              TensorProduct.congr_tmul, LinearEquiv.refl_apply] at this ⊢
            rw [this]
          have h_eq := LinearMap.congr_fun hcomp (w₂ p'.succ)
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h_eq
          rw [h_eq] at h_h
          have hinj := (TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
            (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)).injective
          have h_res : TensorProduct.map (SC.pL (p' + 1)) LinearMap.id (w₂ p'.succ) = 0 :=
            hinj (by simpa using h_h)
          simpa [p'] using h_res
      have hw₂_pH_left : ∀ p : Fin (k + 2),
          TensorProduct.map (SC.pH p) LinearMap.id (w₂ p) = w₂ p := by
        intro p
        have hsum : TensorProduct.map (SC.pB p) LinearMap.id (w₂ p) +
            TensorProduct.map (SC.pH p) LinearMap.id (w₂ p) +
            TensorProduct.map (SC.pL p) LinearMap.id (w₂ p) = w₂ p := by
          have hmap : TensorProduct.map (SC.pB p) (LinearMap.id (R := K) (M := D.X (k + 1 - p))) +
              TensorProduct.map (SC.pH p) (LinearMap.id (R := K) (M := D.X (k + 1 - p))) +
              TensorProduct.map (SC.pL p) (LinearMap.id (R := K) (M := D.X (k + 1 - p))) =
              LinearMap.id := by
            ext c d'
            have := LinearMap.congr_fun (SC.decomp p) c
            simp only [LinearMap.add_apply, LinearMap.id_apply] at this
            simp [← TensorProduct.add_tmul, this]
          exact LinearMap.congr_fun hmap (w₂ p)
        rw [hw₂_pB p, zero_add, hw₂_pL p, add_zero] at hsum
        exact hsum
      ext p
      have hw₂_pL_right : TensorProduct.map LinearMap.id (SD.pL (k + 1 - p)) (w₂ p) = w₂ p := by
        have hsum : TensorProduct.map (SC.pH p) (SD.pB (k + 1 - p)) (w₂ p) +
            TensorProduct.map (SC.pH p) (SD.pH (k + 1 - p)) (w₂ p) +
            TensorProduct.map (SC.pH p) (SD.pL (k + 1 - p)) (w₂ p) =
            TensorProduct.map (SC.pH p) LinearMap.id (w₂ p) := by
          have hmap : TensorProduct.map (SC.pH p) (SD.pB (k + 1 - p)) +
              TensorProduct.map (SC.pH p) (SD.pH (k + 1 - p)) +
              TensorProduct.map (SC.pH p) (SD.pL (k + 1 - p)) =
              TensorProduct.map (SC.pH p) LinearMap.id := by
            ext c d'
            have := LinearMap.congr_fun (SD.decomp (k + 1 - p)) d'
            simp only [LinearMap.add_apply, LinearMap.id_apply] at this
            simp [← TensorProduct.tmul_add, this]
          exact LinearMap.congr_fun hmap (w₂ p)
        rw [hw₂_pHB p, hw₂_pHH p, zero_add, zero_add, hw₂_pH_left p] at hsum
        have hcomp : TensorProduct.map (SC.pH p) (SD.pL (k + 1 - p)) =
            (TensorProduct.map LinearMap.id (SD.pL (k + 1 - p))).comp
              (TensorProduct.map (SC.pH p) LinearMap.id) := by
          ext c d'
          simp
        rw [hcomp, LinearMap.comp_apply, hw₂_pH_left p] at hsum
        exact hsum
      simp only [Pi.zero_apply]
      rcases p with ⟨pv, hpv⟩
      by_cases hq0 : k + 1 - pv = 0
      · have h0 : TensorProduct.map (LinearMap.id (R := K) (M := C.X pv)) (SD.pL (k + 1 - pv)) = 0 := by
          rw [hq0]
          ext c d'
          simp [SD.pL_zero]
        have h_res := LinearMap.congr_fun h0 (w₂ ⟨pv, hpv⟩)
        simpa [hw₂_pL_right] using h_res
      · have h_lt : pv < k + 1 := by omega
        let p' : Fin (k + 1) := ⟨pv, h_lt⟩
        have hdiff_p' := congrFun hw₂_diff p'
        simp only [tensorDiff, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.proj_apply, Pi.zero_apply] at hdiff_p'
        have h_left0 : (tensorLeft C D k p') ((TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
            (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)) (w₂ p'.succ)) = 0 := by
          rw [← hw₂_pH_left p'.succ]
          have hcomm : (tensorLeft C D k p').comp
              ((TensorProduct.congr (LinearEquiv.refl K (C.X (p' + 1)))
                (reindex (by omega : k + 1 - (p' : ℕ).succ = k - p') D)).toLinearMap.comp
                (TensorProduct.map (SC.pH p'.succ) LinearMap.id)) = 0 := by
            ext c d'
            have hc : C.d p' (SC.pH (p' + 1) c) = 0 := LinearMap.congr_fun (SC.d_comp_pH p') c
            simp [tensorLeft, hc]
          exact LinearMap.congr_fun hcomm (w₂ p'.succ)
        simp only [LinearEquiv.coe_toLinearMap] at hdiff_p'
        rw [h_left0, zero_add] at hdiff_p'
        have h_h := congrArg (TensorProduct.map LinearMap.id (SD.h (k - p'))) hdiff_p'
        rw [map_zero] at h_h
        have hcomp : (TensorProduct.map LinearMap.id (SD.pL (k - p' + 1))).comp
            ((TensorProduct.congr (LinearEquiv.refl K (C.X p'))
              (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).toLinearMap) =
            (TensorProduct.congr (LinearEquiv.refl K (C.X p'))
              (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).toLinearMap.comp
              (TensorProduct.map LinearMap.id (SD.pL (k + 1 - (p' : ℕ)))) := by
          ext c d'
          have hd' : reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D
              (SD.pL (k + 1 - (p' : ℕ)) d') =
              SD.pL (k - p' + 1) (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D d') :=
            reindex_natural (by omega) D SD.pL d'
          simpa using congrArg (c ⊗ₜ[K] ·) hd'.symm
        have hcomp2 : (TensorProduct.map LinearMap.id (SD.h (k - p'))).comp
            ((tensorRight C D k p').comp
              (TensorProduct.congr (LinearEquiv.refl K (C.X p'))
                (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).toLinearMap) =
            ((-1 : K) ^ (p' : ℕ)) •
              ((TensorProduct.map LinearMap.id (SD.pL (k - p' + 1))).comp
                ((TensorProduct.congr (LinearEquiv.refl K (C.X p'))
                  (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).toLinearMap)) := by
          ext c d'
          have hd := LinearMap.congr_fun (SD.h_comp_d (k - p'))
            (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D d')
          simp only [LinearMap.comp_apply] at hd
          simp [tensorRight, hd]
        rw [hcomp] at hcomp2
        have h_eq := LinearMap.congr_fun hcomp2 (w₂ p'.castSucc)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap] at h_eq
        rw [h_eq] at h_h
        have hpow_ne : ((-1 : K) ^ (p' : ℕ)) ≠ 0 := pow_ne_zero _ (by norm_num)
        have h_zero1 : (TensorProduct.congr (LinearEquiv.refl K (C.X p'))
            (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D))
            (TensorProduct.map LinearMap.id (SD.pL (k + 1 - (p' : ℕ))) (w₂ p'.castSucc)) = 0 :=
          (smul_eq_zero_iff_right hpow_ne).mp h_h
        have hinj := (TensorProduct.congr (LinearEquiv.refl K (C.X p'))
          (reindex (by omega : k + 1 - (p' : ℕ) = k - p' + 1) D)).injective
        have h_res : TensorProduct.map LinearMap.id (SD.pL (k + 1 - (p' : ℕ))) (w₂ p'.castSucc) = 0 :=
          hinj (by simpa using h_zero1)
        have h_idx : (⟨pv, hpv⟩ : Fin (k + 2)) = p'.castSucc := Fin.ext rfl
        rw [h_idx] at hw₂_pL_right
        simp only [Fin.val_castSucc] at hw₂_pL_right
        rw [h_res] at hw₂_pL_right
        rw [h_idx]
        exact hw₂_pL_right.symm
  have hw_eq : w = tensorDiff C D n (liftH_C C D SC n w + liftH_D C D SC SD n w₁) := by
    rw [map_add]
    have : w₂ = 0 := hw₂_zero
    dsimp [w₂, w₁] at this
    rw [sub_eq_zero] at this
    -- w₁ = d (liftH_D w₁), so w - d (liftH_C w) = d (liftH_D w₁)
    have h1 : w - tensorDiff C D n (liftH_C C D SC n w) =
        tensorDiff C D n (liftH_D C D SC SD n w₁) := this
    rw [add_comm]
    exact sub_eq_iff_eq_add.mp h1
  exact ⟨liftH_C C D SC n w + liftH_D C D SC SD n w₁, hw_eq.symm⟩

private lemma kunnethMap_comp_kunnethInv (C D : ChainComplex K)
    (SC : HodgeSplitting C) (SD : HodgeSplitting D) (n : ℕ) :
    (kunnethMap C D n).comp (kunnethInv C D SC SD n) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := homologyMk_surjective (tensor C D) n x
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  let z_proj : tensorObj C D n :=
    ∑ p : Fin (n + 1),
      tensorSingle C D n p (n - p) (by omega)
        (TensorProduct.map (SC.s p ∘ₗ SC.π p) (SD.s (n - p) ∘ₗ SD.π (n - p)) (z.1 p))
  have hz_proj_cyc : z_proj ∈ cycles (tensor C D) n := by
    cases n with
    | zero => trivial
    | succ k =>
      change tensorDiff C D k z_proj = 0
      simp only [z_proj, map_sum]
      refine Finset.sum_eq_zero fun p _ => ?_
      have h_mem : ∀ u : C.X p ⊗[K] D.X (k + 1 - p),
          tensorDiff C D k (tensorSingle C D (k + 1) p (k + 1 - p) (by omega)
            (TensorProduct.map (SC.s p ∘ₗ SC.π p) (SD.s (k + 1 - p) ∘ₗ SD.π (k + 1 - p)) u)) = 0 := by
        intro u
        induction u using TensorProduct.inductionOn with
        | tmul c d' =>
          simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
          exact tensorDiff_single_cycle C D k p (k + 1 - p) (by omega)
            ⟨SC.s p (SC.π p c), SC.s_mem_cycles p _⟩
            ⟨SD.s (k + 1 - p) (SD.π (k + 1 - p) d'), SD.s_mem_cycles (k + 1 - p) _⟩
        | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_zero]
      exact h_mem (z.1 p)
  have hk_eq : kunnethMap C D n (kunnethInv C D SC SD n (homologyMk (tensor C D) n z)) =
      homologyMk (tensor C D) n ⟨z_proj, hz_proj_cyc⟩ := by
    rw [kunnethInv_homologyMk]
    simp only [kunnethMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    have h_comp : ∀ p : Fin (n + 1), ∀ u : C.X p ⊗[K] D.X (n - p),
        kunnethMapComponent C D n p (TensorProduct.map (SC.π p) (SD.π (n - p)) u) =
          homologyMk (tensor C D) n
            ⟨tensorSingle C D n p (n - p) (by omega)
              (TensorProduct.map (SC.s p ∘ₗ SC.π p) (SD.s (n - p) ∘ₗ SD.π (n - p)) u),
              by
                induction u using TensorProduct.inductionOn with
                | tmul c d' =>
                  simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
                  exact tensorSingle_mem_cycles C D n p (n - p) (by omega)
                    ⟨SC.s p (SC.π p c), SC.s_mem_cycles p _⟩
                    ⟨SD.s (n - p) (SD.π (n - p) d'), SD.s_mem_cycles (n - p) _⟩
                | add a b ha hb =>
                  simp only [map_add]
                  exact Submodule.add_mem _ ha hb⟩ := by
      intro p u
      induction u using TensorProduct.inductionOn with
      | tmul c d' =>
        simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
        have hs1 := SC.homologyMk_s p (SC.π p c)
        have hs2 := SD.homologyMk_s (n - p) (SD.π (n - p) d')
        conv_lhs => rw [← hs1, ← hs2]
        simp only [kunnethMapComponent, homologyMk, TensorProduct.lift.tmul,
          LinearMap.flip_apply]
        rfl
      | add a b ha hb =>
        simp only [map_add]
        rw [ha, hb]
        rfl
    calc ∑ p : Fin (n + 1), kunnethMapComponent C D n p
          (TensorProduct.map (SC.π p) (SD.π (n - p)) (z.1 p))
        = ∑ p : Fin (n + 1), homologyMk (tensor C D) n
            ⟨tensorSingle C D n p (n - p) (by omega)
              (TensorProduct.map (SC.s p ∘ₗ SC.π p) (SD.s (n - p) ∘ₗ SD.π (n - p)) (z.1 p)),
              by
                induction z.1 p using TensorProduct.inductionOn with
                | tmul c d' =>
                  simp only [TensorProduct.map_tmul, LinearMap.comp_apply]
                  exact tensorSingle_mem_cycles C D n p (n - p) (by omega)
                    ⟨SC.s p (SC.π p c), SC.s_mem_cycles p _⟩
                    ⟨SD.s (n - p) (SD.π (n - p) d'), SD.s_mem_cycles (n - p) _⟩
                | add a b ha hb =>
                  simp only [map_add]
                  exact Submodule.add_mem _ ha hb⟩ :=
          Finset.sum_congr rfl fun p _ => h_comp p (z.1 p)
      _ = homologyMk (tensor C D) n ⟨z_proj, hz_proj_cyc⟩ := by
          rw [← map_sum]
          congr 1
          exact Subtype.ext (by simp [z_proj]; rfl)
  rw [hk_eq, ← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff]
  let z' : tensorObj C D n := z.1
  change z_proj - z' ∈ boundaries (tensor C D) n
  refine cycle_mem_boundaries_of_pH_eq_zero C D SC SD n (z_proj - z')
    (Submodule.sub_mem _ hz_proj_cyc z.2) ?_
  have h_self : ∀ (q : Fin (n + 1)) (u : C.X q ⊗[K] D.X (n - q)),
      tensorSingle C D n q (n - q) (by omega) u q = u := by
    intro q u
    induction u using TensorProduct.inductionOn with
    | tmul c d' => simp [tensorSingle_proj_eq]
    | add a b ha hb => simp [ha, hb]
  have h_ne : ∀ (p q : Fin (n + 1)) (hpq : q ≠ p) (u : C.X q ⊗[K] D.X (n - q)),
      tensorSingle C D n q (n - q) (by omega) u p = 0 := by
    intro p q hpq u
    induction u using TensorProduct.inductionOn with
    | tmul c d' =>
      have hne : (p : ℕ) ≠ (q : ℕ) := fun h => hpq (Fin.ext h).symm
      simp [tensorSingle_proj_eq, hne]
    | add a b ha hb => simp [ha, hb]
  intro p
  simp only [Pi.sub_apply, map_sub, z_proj, Finset.sum_apply]
  rw [Finset.sum_eq_single p (fun q _ hqp => h_ne p q hqp _)
    (fun hp => absurd (Finset.mem_univ p) hp)]
  rw [h_self]
  have hcomp : (TensorProduct.map (SC.pH p) (SD.pH (n - p))).comp
      (TensorProduct.map (SC.s p ∘ₗ SC.π p) (SD.s (n - p) ∘ₗ SD.π (n - p))) =
      TensorProduct.map (SC.pH p) (SD.pH (n - p)) := by
    apply TensorProduct.ext'
    intro c d'
    have h1 := LinearMap.congr_fun (SC.s_comp_π p) c
    have h1' := LinearMap.congr_fun (SC.s_comp_π p) (SC.s p (SC.π p c))
    have h2 := LinearMap.congr_fun (SD.s_comp_π (n - p)) d'
    have h2' := LinearMap.congr_fun (SD.s_comp_π (n - p)) (SD.s (n - p) (SD.π (n - p) d'))
    have h3 := LinearMap.congr_fun (SC.π_comp_s p) (SC.π p c)
    have h4 := LinearMap.congr_fun (SD.π_comp_s (n - p)) (SD.π (n - p) d')
    simp only [LinearMap.comp_apply, LinearMap.id_apply, TensorProduct.map_tmul] at h1 h1' h2 h2' h3 h4 ⊢
    rw [← h1', ← h2', h3, h4, h1, h2]
  have h0 := LinearMap.congr_fun hcomp (z' p)
  simp only [LinearMap.comp_apply] at h0
  change (TensorProduct.map (SC.pH p) (SD.pH (n - p)))
      ((TensorProduct.map (SC.s p ∘ₗ SC.π p) (SD.s (n - p) ∘ₗ SD.π (n - p))) (z' p)) -
    (TensorProduct.map (SC.pH p) (SD.pH (n - p))) (z' p) = 0
  rw [h0, sub_self]

/-- **Künneth theorem over a field**: for `ℕ`-graded chain complexes `C, D` over
a field `K`, the natural Künneth map induces a `K`-linear isomorphism
`H_n(C ⊗ D) ≃ₗ[K] ∏_{p : Fin (n+1)} (H_p(C) ⊗_K H_{n-p}(D))`. -/
noncomputable def kunneth_iso (C D : ChainComplex K) (n : ℕ) :
    Homology (tensor C D) n ≃ₗ[K]
      ((p : Fin (n + 1)) → (Homology C p ⊗[K] Homology D (n - p))) :=
  let SC := exists_hodgeSplitting C
  let SD := exists_hodgeSplitting D
  LinearEquiv.ofLinearMap (kunnethInv C D SC SD n) (kunnethMap C D n)
    (kunnethInv_comp_kunnethMap C D SC SD n)
    (kunnethMap_comp_kunnethInv C D SC SD n)

end KunnethTheorem

end KunnethField

end
