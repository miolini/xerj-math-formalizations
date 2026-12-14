module

public import Mathlib

/-!
# Universal Coefficient Theorem over a Field

This file formalizes the Universal Coefficient Theorem for homology and cohomology of
`ℕ`-graded chain complexes over a field `K`:

1. **Cohomology UCT** (`UniversalCoefficient.uct_cohomology_iso`):
   `Cohomology C M n ≃ₗ[K] (Homology C n →ₗ[K] M)`
2. **Homology UCT** (`UniversalCoefficient.uct_homology_iso`):
   `Homology C n ⊗[K] M ≃ₗ[K] Homology (tensorModule C M) n`

Both isomorphisms are proved using the Hodge-type direct-sum splitting
`C_n = B_n ⊕ H_n ⊕ L_n` (`HodgeSplitting`, `exists_hodgeSplitting`) valid over any field `K`.
-/

public section

namespace UniversalCoefficient

open scoped TensorProduct

section ChainComplex

variable {K : Type*} [Field K]

/-- An `ℕ`-graded chain complex of `K`-vector spaces, with differentials
`d n : X (n + 1) →ₗ[K] X n` satisfying `d n ∘ d (n + 1) = 0`. -/
structure ChainComplex (K : Type*) [Field K] where
  X : ℕ → Type*
  [addCommGroup : ∀ n, AddCommGroup (X n)]
  [module : ∀ n, Module K (X n)]
  d : ∀ n, X (n + 1) →ₗ[K] X n
  d_comp_d : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] ChainComplex.addCommGroup ChainComplex.module

/-- The `n`-cycles `Z_n(C) = ker(d_{n-1})` (with `Z_0(C) = C_0`). -/
def cycles (C : ChainComplex K) : ∀ n : ℕ, Submodule K (C.X n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)

/-- The `n`-boundaries `B_n(C) = im(d_n)`. -/
def boundaries (C : ChainComplex K) (n : ℕ) : Submodule K (C.X n) :=
  LinearMap.range (C.d n)

lemma boundaries_le_cycles (C : ChainComplex K) (n : ℕ) :
    boundaries C n ≤ cycles C n := by
  cases n with
  | zero => exact le_top
  | succ n =>
    rintro _ ⟨x, rfl⟩
    simp only [cycles, LinearMap.mem_ker]
    exact LinearMap.congr_fun (C.d_comp_d n) x

/-- The `n`-th homology `H_n(C) = Z_n(C) / B_n(C)`. -/
abbrev Homology (C : ChainComplex K) (n : ℕ) : Type _ :=
  ↥(cycles C n) ⧸ (boundaries C n).comap (cycles C n).subtype

/-- Quotient map `Z_n(C) →ₗ[K] H_n(C)` sending a cycle to its homology class. -/
noncomputable def homologyMk (C : ChainComplex K) (n : ℕ) :
    cycles C n →ₗ[K] Homology C n :=
  ((boundaries C n).comap (cycles C n).subtype).mkQ

lemma homologyMk_surjective (C : ChainComplex K) (n : ℕ) :
    Function.Surjective (homologyMk C n) :=
  Submodule.mkQ_surjective _

lemma homologyMk_eq_zero_iff (C : ChainComplex K) (n : ℕ) (z : cycles C n) :
    homologyMk C n z = 0 ↔ (z : C.X n) ∈ boundaries C n := by
  simp only [homologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype]

end ChainComplex

section HodgeSplitting

variable {K : Type*} [Field K]

/-- A Hodge-type splitting `C_n = B_n ⊕ H_n ⊕ L_n` of a chain complex `C` over a field `K`. -/
structure HodgeSplitting (C : ChainComplex K) where
  pB : ∀ n, C.X n →ₗ[K] C.X n
  pH : ∀ n, C.X n →ₗ[K] C.X n
  pL : ∀ n, C.X n →ₗ[K] C.X n
  decomp : ∀ n, pB n + pH n + pL n = LinearMap.id
  pL_zero : pL 0 = 0
  pB_mem : ∀ n x, pB n x ∈ boundaries C n
  pH_mem : ∀ n x, pH n x ∈ cycles C n
  pB_comp_d : ∀ n, (pB n).comp (C.d n) = C.d n
  pH_comp_d : ∀ n, (pH n).comp (C.d n) = 0
  pL_comp_d : ∀ n, (pL n).comp (C.d n) = 0
  pB_comp_pH : ∀ n, (pB n).comp (pH n) = 0
  pB_comp_pL : ∀ n, (pB n).comp (pL n) = 0
  pH_comp_pB : ∀ n, (pH n).comp (pB n) = 0
  pH_comp_pL : ∀ n, (pH n).comp (pL n) = 0
  pL_comp_pB : ∀ n, (pL n).comp (pB n) = 0
  pL_comp_pH : ∀ n, (pL n).comp (pH n) = 0
  d_comp_pB : ∀ n, (C.d n).comp (pB (n + 1)) = 0
  d_comp_pH : ∀ n, (C.d n).comp (pH (n + 1)) = 0
  h : ∀ n, C.X n →ₗ[K] C.X (n + 1)
  d_comp_h : ∀ n, (C.d n).comp (h n) = pB n
  h_comp_d : ∀ n, (h n).comp (C.d n) = pL (n + 1)
  pB_comp_h : ∀ n, (pB (n + 1)).comp (h n) = 0
  pH_comp_h : ∀ n, (pH (n + 1)).comp (h n) = 0
  π : ∀ n, C.X n →ₗ[K] Homology C n
  π_cycle : ∀ n (z : cycles C n), π n z.1 = homologyMk C n z
  π_comp_d : ∀ n, (π n).comp (C.d n) = 0
  s : ∀ n, Homology C n →ₗ[K] C.X n
  s_mem_cycles : ∀ n u, s n u ∈ cycles C n
  homologyMk_s : ∀ n u, homologyMk C n ⟨s n u, s_mem_cycles n u⟩ = u
  s_comp_π : ∀ n, (s n).comp (π n) = pH n

/-- Every chain complex over a field `K` admits a `HodgeSplitting`. -/
noncomputable def exists_hodgeSplitting (C : ChainComplex K) : HodgeSplitting C := by
  classical
  let L : ∀ n, Submodule K (C.X n) := fun n =>
    if n = 0 then ⊥ else Classical.choose (cycles C n).exists_isCompl
  have hZL : ∀ n, IsCompl (cycles C n) (L n) := fun n => by
    by_cases hn : n = 0
    · subst hn
      simp only [L, ↓reduceIte, cycles]
      exact isCompl_top_bot
    · simp only [L, hn, ↓reduceIte]
      exact Classical.choose_spec (cycles C n).exists_isCompl
  let Bsub : ∀ n, Submodule K (cycles C n) := fun n =>
    (boundaries C n).comap (cycles C n).subtype
  let Hsub : ∀ n, Submodule K (cycles C n) := fun n =>
    Classical.choose (Bsub n).exists_isCompl
  have hBH : ∀ n, IsCompl (Bsub n) (Hsub n) := fun n =>
    Classical.choose_spec (Bsub n).exists_isCompl
  let qZ : ∀ n, C.X n →ₗ[K] cycles C n := fun n =>
    (cycles C n).projectionOnto (L n) (hZL n)
  let qL : ∀ n, C.X n →ₗ[K] L n := fun n =>
    (L n).projectionOnto (cycles C n) (hZL n).symm
  let qB : ∀ n, cycles C n →ₗ[K] Bsub n := fun n =>
    (Bsub n).projectionOnto (Hsub n) (hBH n)
  let qH : ∀ n, cycles C n →ₗ[K] Hsub n := fun n =>
    (Hsub n).projectionOnto (Bsub n) (hBH n).symm
  let pB : ∀ n, C.X n →ₗ[K] C.X n := fun n =>
    (cycles C n).subtype.comp ((Bsub n).subtype.comp ((qB n).comp (qZ n)))
  let pH : ∀ n, C.X n →ₗ[K] C.X n := fun n =>
    (cycles C n).subtype.comp ((Hsub n).subtype.comp ((qH n).comp (qZ n)))
  let pL : ∀ n, C.X n →ₗ[K] C.X n := fun n =>
    (L n).subtype.comp (qL n)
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
  let eL : ∀ n, L (n + 1) ≃ₗ[K] boundaries C n := fun n =>
    LinearEquiv.ofBijective (dL n) (hdL_bij n)
  let BsubToB : ∀ n, Bsub n →ₗ[K] boundaries C n := fun n =>
    { toFun := fun x => ⟨(x : C.X n), x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let h : ∀ n, C.X n →ₗ[K] C.X (n + 1) := fun n =>
    (L (n + 1)).subtype.comp ((eL n).symm.toLinearMap.comp ((BsubToB n).comp ((qB n).comp (qZ n))))
  let π : ∀ n, C.X n →ₗ[K] Homology C n := fun n =>
    (homologyMk C n).comp (qZ n)
  let qHtoH : ∀ n, Homology C n →ₗ[K] Hsub n := fun n =>
    (Bsub n).liftQ (qH n) (by
      rintro x hx
      rw [LinearMap.mem_ker]
      exact Submodule.projectionOnto_apply_right (hBH n).symm ⟨x, hx⟩)
  let s : ∀ n, Homology C n →ₗ[K] C.X n := fun n =>
    (cycles C n).subtype.comp ((Hsub n).subtype.comp (qHtoH n))
  have hqZ_cycle : ∀ n (z : cycles C n), qZ n z.1 = z := fun n z =>
    Submodule.projectionOnto_apply_left (hZL n) z
  have hqZ_L : ∀ n (l : L n), qZ n l.1 = 0 := fun n l =>
    Submodule.projectionOnto_apply_right (hZL n) l
  have hqL_cycle : ∀ n (z : cycles C n), qL n z.1 = 0 := fun n z =>
    Submodule.projectionOnto_apply_right (hZL n).symm z
  have hqL_L : ∀ n (l : L n), qL n l.1 = l := fun n l =>
    Submodule.projectionOnto_apply_left (hZL n).symm l
  have hqB_B : ∀ n (b : Bsub n), qB n b.1 = b := fun n b =>
    Submodule.projectionOnto_apply_left (hBH n) b
  have hqB_H : ∀ n (u : Hsub n), qB n u.1 = 0 := fun n u =>
    Submodule.projectionOnto_apply_right (hBH n) u
  have hqH_B : ∀ n (b : Bsub n), qH n b.1 = 0 := fun n b =>
    Submodule.projectionOnto_apply_right (hBH n).symm b
  have hqH_H : ∀ n (u : Hsub n), qH n u.1 = u := fun n u =>
    Submodule.projectionOnto_apply_left (hBH n).symm u
  refine
    { pB := pB
      pH := pH
      pL := pL
      decomp := fun n => by
        ext x
        have h1 : (cycles C n).subtype (qZ n x) + (L n).subtype (qL n x) = x :=
          LinearMap.congr_fun
            (Submodule.subtype_comp_projectionOnto_add_eq_id (hZL n)) x
        have h2 : (Bsub n).subtype (qB n (qZ n x)) + (Hsub n).subtype (qH n (qZ n x)) = qZ n x :=
          LinearMap.congr_fun
            (Submodule.subtype_comp_projectionOnto_add_eq_id (hBH n)) (qZ n x)
        simp only [LinearMap.add_apply, LinearMap.id_apply, pB, pH, pL, LinearMap.comp_apply]
        calc (cycles C n).subtype ((Bsub n).subtype (qB n (qZ n x))) +
              (cycles C n).subtype ((Hsub n).subtype (qH n (qZ n x))) +
              (L n).subtype (qL n x)
            = (cycles C n).subtype ((Bsub n).subtype (qB n (qZ n x)) +
                (Hsub n).subtype (qH n (qZ n x))) + (L n).subtype (qL n x) := by rw [map_add]
          _ = (cycles C n).subtype (qZ n x) + (L n).subtype (qL n x) := by rw [h2]
          _ = x := h1
      pL_zero := by
        ext x
        simp only [pL, LinearMap.comp_apply, LinearMap.zero_apply]
        have hL0 : L 0 = ⊥ := by simp [L]
        have hmem : (L 0).subtype (qL 0 x) ∈ (⊥ : Submodule K (C.X 0)) := hL0 ▸ (qL 0 x).2
        exact hmem
      pB_mem := fun n x => (qB n (qZ n x)).2
      pH_mem := fun n x => ((Hsub n).subtype (qH n (qZ n x))).2
      pB_comp_d := fun n => by
        ext x
        have hd_memZ : C.d n x ∈ cycles C n := boundaries_le_cycles C n ⟨x, rfl⟩
        have hd_memB : (⟨C.d n x, hd_memZ⟩ : cycles C n) ∈ Bsub n := ⟨x, rfl⟩
        simp only [pB, LinearMap.comp_apply]
        rw [hqZ_cycle n ⟨C.d n x, hd_memZ⟩, hqB_B n ⟨⟨C.d n x, hd_memZ⟩, hd_memB⟩]
        rfl
      pH_comp_d := fun n => by
        ext x
        have hd_memZ : C.d n x ∈ cycles C n := boundaries_le_cycles C n ⟨x, rfl⟩
        have hd_memB : (⟨C.d n x, hd_memZ⟩ : cycles C n) ∈ Bsub n := ⟨x, rfl⟩
        simp only [pH, LinearMap.comp_apply, LinearMap.zero_apply]
        rw [hqZ_cycle n ⟨C.d n x, hd_memZ⟩, hqH_B n ⟨⟨C.d n x, hd_memZ⟩, hd_memB⟩]
        simp
      pL_comp_d := fun n => by
        ext x
        have hd_memZ : C.d n x ∈ cycles C n := boundaries_le_cycles C n ⟨x, rfl⟩
        simp only [pL, LinearMap.comp_apply, LinearMap.zero_apply]
        rw [hqL_cycle n ⟨C.d n x, hd_memZ⟩]
        simp
      pB_comp_pH := fun n => by
        ext x
        simp only [pB, pH, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        have hz := hqZ_cycle n ((Hsub n).subtype (qH n (qZ n x)))
        simp only [Submodule.coe_subtype] at hz
        rw [hz, hqB_H n (qH n (qZ n x))]
        simp
      pB_comp_pL := fun n => by
        ext x
        simp only [pB, pL, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        rw [hqZ_L n (qL n x)]
        simp
      pH_comp_pB := fun n => by
        ext x
        simp only [pH, pB, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        have hz := hqZ_cycle n ((Bsub n).subtype (qB n (qZ n x)))
        simp only [Submodule.coe_subtype] at hz
        rw [hz, hqH_B n (qB n (qZ n x))]
        simp
      pH_comp_pL := fun n => by
        ext x
        simp only [pH, pL, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        rw [hqZ_L n (qL n x)]
        simp
      pL_comp_pB := fun n => by
        ext x
        simp only [pL, pB, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        have hz := hqL_cycle n ((Bsub n).subtype (qB n (qZ n x)))
        simp only [Submodule.coe_subtype] at hz
        rw [hz]
        simp
      pL_comp_pH := fun n => by
        ext x
        simp only [pL, pH, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        have hz := hqL_cycle n ((Hsub n).subtype (qH n (qZ n x)))
        simp only [Submodule.coe_subtype] at hz
        rw [hz]
        simp
      d_comp_pB := fun n => by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, pB]
        exact ((Bsub (n + 1)).subtype (qB (n + 1) (qZ (n + 1) x))).2
      d_comp_pH := fun n => by
        ext x
        simp only [LinearMap.comp_apply, LinearMap.zero_apply, pH]
        exact ((Hsub (n + 1)).subtype (qH (n + 1) (qZ (n + 1) x))).2
      h := h
      d_comp_h := fun n => by
        ext x
        simp only [h, pB, LinearMap.comp_apply]
        let u := (eL n).symm (BsubToB n (qB n (qZ n x)))
        have hu : dL n u = BsubToB n (qB n (qZ n x)) := (eL n).apply_symm_apply _
        have hu_val := congrArg Subtype.val hu
        exact hu_val
      h_comp_d := fun n => by
        ext x
        have hd_memZ : C.d n x ∈ cycles C n := boundaries_le_cycles C n ⟨x, rfl⟩
        have hd_memB : (⟨C.d n x, hd_memZ⟩ : cycles C n) ∈ Bsub n := ⟨x, rfl⟩
        have h1 : (cycles C (n + 1)).subtype (qZ (n + 1) x) + (L (n + 1)).subtype (qL (n + 1) x) = x :=
          LinearMap.congr_fun
            (Submodule.subtype_comp_projectionOnto_add_eq_id (hZL (n + 1))) x
        have hd_eq : C.d n x = C.d n ((L (n + 1)).subtype (qL (n + 1) x)) := by
          have hz0 : C.d n ((cycles C (n + 1)).subtype (qZ (n + 1) x)) = 0 := (qZ (n + 1) x).2
          conv_lhs => rw [← h1, map_add, hz0, zero_add]
        have hdL_eq : BsubToB n ⟨⟨C.d n x, hd_memZ⟩, hd_memB⟩ = dL n (qL (n + 1) x) :=
          Subtype.ext hd_eq
        simp only [h, pL, LinearMap.comp_apply]
        rw [hqZ_cycle n ⟨C.d n x, hd_memZ⟩, hqB_B n ⟨⟨C.d n x, hd_memZ⟩, hd_memB⟩, hdL_eq]
        change (L (n + 1)).subtype ((eL n).symm (eL n (qL (n + 1) x))) = _
        rw [(eL n).symm_apply_apply]
      pB_comp_h := fun n => by
        ext x
        simp only [pB, h, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        rw [hqZ_L (n + 1) _]
        simp
      pH_comp_h := fun n => by
        ext x
        simp only [pH, h, LinearMap.comp_apply, LinearMap.zero_apply, Submodule.coe_subtype]
        rw [hqZ_L (n + 1) _]
        simp
      π := π
      π_cycle := fun n z => by
        simp only [π, LinearMap.comp_apply, hqZ_cycle]
      π_comp_d := fun n => by
        ext x
        have hd_memZ : C.d n x ∈ cycles C n := boundaries_le_cycles C n ⟨x, rfl⟩
        simp only [π, LinearMap.comp_apply, LinearMap.zero_apply]
        rw [hqZ_cycle n ⟨C.d n x, hd_memZ⟩, homologyMk_eq_zero_iff]
        exact ⟨x, rfl⟩
      s := s
      s_mem_cycles := fun n u => ((Hsub n).subtype (qHtoH n u)).2
      homologyMk_s := fun n u => by
        obtain ⟨z, rfl⟩ := homologyMk_surjective C n u
        have h2 : (Bsub n).subtype (qB n z) + (Hsub n).subtype (qH n z) = z :=
          LinearMap.congr_fun
            (Submodule.subtype_comp_projectionOnto_add_eq_id (hBH n)) z
        have hq : qHtoH n (homologyMk C n z) = qH n z := rfl
        have hdiff : ((⟨((Hsub n).subtype (qH n z)).1, ((Hsub n).subtype (qH n z)).2⟩ :
            cycles C n) : C.X n) - z.1 ∈ boundaries C n := by
          have hsub : ((Hsub n).subtype (qH n z)) - z = -((Bsub n).subtype (qB n z)) := by
            calc ((Hsub n).subtype (qH n z)) - z
                = ((Hsub n).subtype (qH n z)) -
                    ((Bsub n).subtype (qB n z) + (Hsub n).subtype (qH n z)) := by rw [h2]
              _ = -((Bsub n).subtype (qB n z)) := by abel
          have hmem : ((Hsub n).subtype (qH n z)) - z ∈ Bsub n := by
            rw [hsub]
            exact Submodule.neg_mem _ (qB n z).2
          exact hmem
        have h_eq : homologyMk C n ⟨((Hsub n).subtype (qH n z)).1, ((Hsub n).subtype (qH n z)).2⟩ =
            homologyMk C n z := by
          rw [← sub_eq_zero, ← map_sub]
          exact (homologyMk_eq_zero_iff C n _).mpr hdiff
        simpa [s, LinearMap.comp_apply, hq] using h_eq
      s_comp_π := fun n => by
        ext x
        rfl }

end HodgeSplitting

section CohomologyUCT

variable {K : Type*} [Field K]

/-- Coboundary map `d^*_n : Hom_K(C_n, M) →ₗ[K] Hom_K(C_{n+1}, M)` given by `f ↦ f ∘ d_n`. -/
def coboundary (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ) :
    (C.X n →ₗ[K] M) →ₗ[K] (C.X (n + 1) →ₗ[K] M) where
  toFun f := f.comp (C.d n)
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

/-- The `n`-cocycles `Z^n(Hom_K(C, M)) = ker(d^*_n)`. -/
def cocycles (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ) :
    Submodule K (C.X n →ₗ[K] M) :=
  LinearMap.ker (coboundary C M n)

/-- The `n`-coboundaries `B^n(Hom_K(C, M)) = im(d^*_{n-1})` (with `B^0 = ⊥`). -/
def coboundaries (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M] :
    ∀ n : ℕ, Submodule K (C.X n →ₗ[K] M)
  | 0 => ⊥
  | n + 1 => LinearMap.range (coboundary C M n)

lemma coboundaries_le_cocycles (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M]
    (n : ℕ) : coboundaries C M n ≤ cocycles C M n := by
  cases n with
  | zero => exact bot_le
  | succ n =>
    rintro _ ⟨g, rfl⟩
    simp only [cocycles, LinearMap.mem_ker, coboundary, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.comp_assoc, C.d_comp_d n, LinearMap.comp_zero]

/-- The `n`-th cohomology `H^n(Hom_K(C, M)) = Z^n / B^n`. -/
abbrev Cohomology (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ) :
    Type _ :=
  ↥(cocycles C M n) ⧸ (coboundaries C M n).comap (cocycles C M n).subtype

/-- Quotient map `Z^n(Hom_K(C, M)) →ₗ[K] H^n(Hom_K(C, M))`. -/
noncomputable def cohomologyMk (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M]
    (n : ℕ) : cocycles C M n →ₗ[K] Cohomology C M n :=
  ((coboundaries C M n).comap (cocycles C M n).subtype).mkQ

lemma cohomologyMk_surjective (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M]
    (n : ℕ) : Function.Surjective (cohomologyMk C M n) :=
  Submodule.mkQ_surjective _

lemma cohomologyMk_eq_zero_iff (C : ChainComplex K) (M : Type*) [AddCommGroup M] [Module K M]
    (n : ℕ) (f : cocycles C M n) :
    cohomologyMk C M n f = 0 ↔ (f : C.X n →ₗ[K] M) ∈ coboundaries C M n := by
  simp only [cohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype]

private noncomputable def evalOnCycles (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    cocycles C M n →ₗ[K] (Homology C n →ₗ[K] M) where
  toFun f :=
    ((boundaries C n).comap (cycles C n).subtype).liftQ
      (f.1.comp (cycles C n).subtype) (by
        rintro z ⟨w, hw⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
        have hf : f.1.comp (C.d n) = 0 := f.2
        have h0 := LinearMap.congr_fun hf w
        rw [LinearMap.comp_apply, LinearMap.zero_apply] at h0
        have hw' : C.d n w = z.1 := hw
        rw [← hw']
        exact h0)
  map_add' f g := by
    apply LinearMap.ext
    intro u
    obtain ⟨z, rfl⟩ := homologyMk_surjective C n u
    rfl
  map_smul' r f := by
    apply LinearMap.ext
    intro u
    obtain ⟨z, rfl⟩ := homologyMk_surjective C n u
    rfl

private lemma evalOnCycles_apply (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) (f : cocycles C M n) (z : cycles C n) :
    evalOnCycles C M n f (homologyMk C n z) = f.1 z.1 :=
  rfl

private lemma evalOnCycles_ker (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    (coboundaries C M n).comap (cocycles C M n).subtype ≤
      LinearMap.ker (evalOnCycles C M n) := by
  intro f hf
  rw [LinearMap.mem_ker]
  apply LinearMap.ext
  intro u
  obtain ⟨z, rfl⟩ := homologyMk_surjective C n u
  rw [evalOnCycles_apply, LinearMap.zero_apply]
  cases n with
  | zero =>
    have hf0 : f.1 = 0 := hf
    simp [hf0]
  | succ n =>
    rcases hf with ⟨g, hg⟩
    have hfg : g.comp (C.d n) = f.1 := hg
    rw [← hfg, LinearMap.comp_apply]
    have hz : C.d n z.1 = 0 := z.2
    rw [hz, map_zero]

/-- The canonical evaluation map `H^n(Hom_K(C, M)) →ₗ[K] Hom_K(H_n(C), M)`
in the Universal Coefficient Theorem for cohomology. -/
noncomputable def uctCohomologyMap (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    Cohomology C M n →ₗ[K] (Homology C n →ₗ[K] M) :=
  ((coboundaries C M n).comap (cocycles C M n).subtype).liftQ
    (evalOnCycles C M n) (evalOnCycles_ker C M n)

private lemma uctCohomologyMap_cohomologyMk (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) (f : cocycles C M n) (z : cycles C n) :
    uctCohomologyMap C M n (cohomologyMk C M n f) (homologyMk C n z) = f.1 z.1 :=
  rfl

/-- Inverse map `Hom_K(H_n(C), M) →ₗ[K] H^n(Hom_K(C, M))` induced by a `HodgeSplitting`. -/
noncomputable def uctCohomologyInv (C : ChainComplex K) (SC : HodgeSplitting C) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    (Homology C n →ₗ[K] M) →ₗ[K] Cohomology C M n where
  toFun φ := cohomologyMk C M n ⟨φ.comp (SC.π n), by
    simp only [cocycles, LinearMap.mem_ker, coboundary, LinearMap.coe_mk, AddHom.coe_mk]
    rw [LinearMap.comp_assoc, SC.π_comp_d n, LinearMap.comp_zero]⟩
  map_add' _ _ := by
    rw [← map_add]
    congr 1
  map_smul' _ _ := by
    rw [← map_smul]
    congr 1

/-- **Universal Coefficient Theorem for Cohomology** (over a field `K`):
`H^n(Hom_K(C, M)) ≃ₗ[K] Hom_K(H_n(C), M)`. -/
noncomputable def uct_cohomology_iso (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    Cohomology C M n ≃ₗ[K] (Homology C n →ₗ[K] M) :=
  let SC := exists_hodgeSplitting C
  LinearEquiv.ofLinearMap (uctCohomologyMap C M n) (uctCohomologyInv C SC M n)
    (by
      apply LinearMap.ext
      intro φ
      apply LinearMap.ext
      intro u
      obtain ⟨z, rfl⟩ := homologyMk_surjective C n u
      simp only [LinearMap.comp_apply, LinearMap.id_apply, uctCohomologyInv,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [uctCohomologyMap_cohomologyMk]
      simp [SC.π_cycle n z])
    (by
      apply LinearMap.ext
      intro α
      obtain ⟨f, rfl⟩ := cohomologyMk_surjective C M n α
      simp only [LinearMap.comp_apply, LinearMap.id_apply, uctCohomologyInv,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [← sub_eq_zero, ← map_sub, cohomologyMk_eq_zero_iff]
      set ψ := uctCohomologyMap C M n (cohomologyMk C M n f)
      have h_on_cycles : ∀ (z : cycles C n), ψ (homologyMk C n z) = f.1 z.1 :=
        fun z => uctCohomologyMap_cohomologyMk C M n f z
      have h_zero_B : ∀ x, (ψ.comp (SC.π n) - f.1) (SC.pB n x) = 0 := by
        intro x
        rcases SC.pB_mem n x with ⟨w, hw⟩
        have hf0 := LinearMap.congr_fun f.2 w
        simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          LinearMap.zero_apply] at hf0
        have hπ0 := LinearMap.congr_fun (SC.π_comp_d n) w
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hπ0
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, ← hw, hπ0, hf0, map_zero, sub_self]
      have h_zero_H : ∀ x, (ψ.comp (SC.π n) - f.1) (SC.pH n x) = 0 := by
        intro x
        have h_cyc : SC.pH n x ∈ cycles C n := SC.pH_mem n x
        have hπ_eq : SC.π n (SC.pH n x) = homologyMk C n ⟨SC.pH n x, h_cyc⟩ :=
          SC.π_cycle n ⟨SC.pH n x, h_cyc⟩
        simp only [LinearMap.sub_apply, LinearMap.comp_apply, hπ_eq,
          h_on_cycles ⟨SC.pH n x, h_cyc⟩, sub_self]
      cases n with
      | zero =>
        change ψ.comp (SC.π 0) - f.1 ∈ (⊥ : Submodule K (C.X 0 →ₗ[K] M))
        rw [Submodule.mem_bot]
        ext x
        have hdec := LinearMap.congr_fun (SC.decomp 0) x
        have hpL0 : SC.pL 0 x = 0 := LinearMap.congr_fun SC.pL_zero x
        simp only [LinearMap.add_apply, LinearMap.id_apply, hpL0, add_zero] at hdec
        conv_lhs => rw [← hdec, map_add, h_zero_B x, h_zero_H x, add_zero]
        rfl
      | succ k =>
        refine ⟨(ψ.comp (SC.π (k + 1)) - f.1).comp (SC.h k), ?_⟩
        ext x
        have hdec := LinearMap.congr_fun (SC.decomp (k + 1)) x
        simp only [LinearMap.add_apply, LinearMap.id_apply] at hdec
        have hpL_eq : SC.h k (C.d k x) = SC.pL (k + 1) x :=
          LinearMap.congr_fun (SC.h_comp_d k) x
        simp only [coboundary, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, hpL_eq]
        simp only [Submodule.coe_sub]
        conv_rhs => rw [← hdec, map_add, map_add, h_zero_B x, h_zero_H x, zero_add, zero_add])

end CohomologyUCT

section HomologyUCT

variable {K : Type*} [Field K]

/-- Tensor product of a chain complex `C` with a `K`-vector space `M`: `(C ⊗_K M)_n = C_n ⊗_K M`
with differential `d_n ⊗ id_M`. -/
@[reducible] noncomputable def tensorModule (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] : ChainComplex K where
  X n := C.X n ⊗[K] M
  d n := TensorProduct.map (C.d n) LinearMap.id
  d_comp_d n := by
    refine TensorProduct.ext' fun c m => ?_
    have h0 := LinearMap.congr_fun (C.d_comp_d n) c
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    simp [h0]

private noncomputable def uctHomologyBilinear (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    Homology C n →ₗ[K] (M →ₗ[K] Homology (tensorModule C M) n) :=
  let raw : cycles C n →ₗ[K] (M →ₗ[K] Homology (tensorModule C M) n) :=
    { toFun := fun c =>
        { toFun := fun m => homologyMk (tensorModule C M) n ⟨(c : C.X n) ⊗ₜ[K] m, by
            cases n with
            | zero => exact trivial
            | succ n =>
              simp only [cycles, LinearMap.mem_ker, tensorModule, TensorProduct.map_tmul,
                LinearMap.id_apply]
              have hc : C.d n c.1 = 0 := c.2
              rw [hc, TensorProduct.zero_tmul]⟩
          map_add' := fun m₁ m₂ => by
            rw [← map_add]
            congr 1
            exact Subtype.ext (TensorProduct.tmul_add _ _ _)
          map_smul' := fun r m => by
            rw [← map_smul]
            congr 1
            exact Subtype.ext (TensorProduct.tmul_smul _ _ _) }
      map_add' := fun c₁ c₂ => by
        apply LinearMap.ext
        intro m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← map_add]
        congr 1
        exact Subtype.ext (TensorProduct.add_tmul _ _ _)
      map_smul' := fun r c₁ => by
        apply LinearMap.ext
        intro m
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        rw [← map_smul]
        congr 1 }
  ((boundaries C n).comap (cycles C n).subtype).liftQ raw (by
    rintro c ⟨w, hw⟩
    rw [LinearMap.mem_ker]
    apply LinearMap.ext
    intro m
    simp only [raw, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply]
    rw [homologyMk_eq_zero_iff]
    refine ⟨w ⊗ₜ[K] m, ?_⟩
    simp only [tensorModule, TensorProduct.map_tmul, LinearMap.id_apply]
    have hw' : C.d n w = c.1 := hw
    rw [hw'])

/-- The canonical map `H_n(C) ⊗_K M →ₗ[K] H_n(C ⊗_K M)`
in the Universal Coefficient Theorem for homology. -/
noncomputable def uctHomologyMap (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    Homology C n ⊗[K] M →ₗ[K] Homology (tensorModule C M) n :=
  TensorProduct.lift (uctHomologyBilinear C M n)

private lemma uctHomologyMap_tmul (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) (c : cycles C n) (m : M) :
    uctHomologyMap C M n (homologyMk C n c ⊗ₜ[K] m) =
      homologyMk (tensorModule C M) n ⟨(c : C.X n) ⊗ₜ[K] m, by
        cases n with
        | zero => exact trivial
        | succ n =>
          simp only [cycles, LinearMap.mem_ker, tensorModule, TensorProduct.map_tmul,
            LinearMap.id_apply]
          have hc : C.d n c.1 = 0 := c.2
          rw [hc, TensorProduct.zero_tmul]⟩ :=
  rfl

private noncomputable def uctHomologyProjCycles (C : ChainComplex K) (SC : HodgeSplitting C)
    (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ) :
    cycles (tensorModule C M) n →ₗ[K] (Homology C n ⊗[K] M) :=
  (TensorProduct.map (SC.π n) (LinearMap.id (R := K) (M := M))).comp
    (cycles (tensorModule C M) n).subtype

private lemma uctHomologyProjCycles_ker (C : ChainComplex K) (SC : HodgeSplitting C)
    (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ) :
    (boundaries (tensorModule C M) n).comap (cycles (tensorModule C M) n).subtype ≤
      LinearMap.ker (uctHomologyProjCycles C SC M n) := by
  rintro z ⟨w, hw⟩
  simp only [LinearMap.mem_ker, uctHomologyProjCycles]
  change TensorProduct.map (SC.π n) LinearMap.id z.1 = 0
  have hw' : (tensorModule C M).d n w = z.1 := hw
  rw [← hw']
  have hcomp : (TensorProduct.map (SC.π n) (LinearMap.id (R := K) (M := M))).comp
      ((tensorModule C M).d n) = 0 := by
    refine TensorProduct.ext' fun c m => ?_
    simp only [LinearMap.comp_apply, tensorModule, TensorProduct.map_tmul, LinearMap.id_apply,
      LinearMap.zero_apply]
    have h0 := LinearMap.congr_fun (SC.π_comp_d n) c
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
    rw [h0, TensorProduct.zero_tmul]
  exact LinearMap.congr_fun hcomp w

/-- Inverse map `H_n(C ⊗_K M) →ₗ[K] H_n(C) ⊗_K M` induced by a `HodgeSplitting`. -/
noncomputable def uctHomologyInv (C : ChainComplex K) (SC : HodgeSplitting C) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    Homology (tensorModule C M) n →ₗ[K] (Homology C n ⊗[K] M) :=
  let g := ((boundaries (tensorModule C M) n).comap
      (cycles (tensorModule C M) n).subtype).liftQ
    (uctHomologyProjCycles C SC M n) (uctHomologyProjCycles_ker C SC M n)
  { toFun := g
    map_add' := g.map_add
    map_smul' := g.map_smul }

private lemma uctHomologyInv_homologyMk (C : ChainComplex K) (SC : HodgeSplitting C)
    (M : Type*) [AddCommGroup M] [Module K M] (n : ℕ)
    (z : cycles (tensorModule C M) n) :
    uctHomologyInv C SC M n (homologyMk (tensorModule C M) n z) =
      TensorProduct.map (SC.π n) (LinearMap.id (R := K) (M := M)) z.1 :=
  rfl

/-- **Universal Coefficient Theorem for Homology** (over a field `K`):
`H_n(C) ⊗_K M ≃ₗ[K] H_n(C ⊗_K M)`. -/
noncomputable def uct_homology_iso (C : ChainComplex K) (M : Type*)
    [AddCommGroup M] [Module K M] (n : ℕ) :
    Homology C n ⊗[K] M ≃ₗ[K] Homology (tensorModule C M) n :=
  let SC := exists_hodgeSplitting C
  LinearEquiv.ofLinearMap (uctHomologyMap C M n) (uctHomologyInv C SC M n)
    (by
      apply LinearMap.ext
      intro α
      obtain ⟨z, rfl⟩ := homologyMk_surjective (tensorModule C M) n α
      simp only [LinearMap.comp_apply, LinearMap.id_apply]
      rw [uctHomologyInv_homologyMk]
      let z_proj : C.X n ⊗[K] M :=
        TensorProduct.map ((SC.s n).comp (SC.π n)) (LinearMap.id (R := K) (M := M)) z.1
      have hz_proj_cyc : (z_proj : (tensorModule C M).X n) ∈ cycles (tensorModule C M) n := by
        cases n with
        | zero => exact trivial
        | succ k =>
          simp only [cycles, LinearMap.mem_ker]
          change ((tensorModule C M).d k) z_proj = 0
          have hcomp : ((tensorModule C M).d k).comp
              (TensorProduct.map ((SC.s (k + 1)).comp (SC.π (k + 1)))
                (LinearMap.id (R := K) (M := M))) = 0 := by
            refine TensorProduct.ext' fun c m => ?_
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
              LinearMap.zero_apply]
            have h0 : C.d k (SC.s (k + 1) (SC.π (k + 1) c)) = 0 :=
              SC.s_mem_cycles (k + 1) (SC.π (k + 1) c)
            rw [h0, TensorProduct.zero_tmul]
          exact LinearMap.congr_fun hcomp z.1
      have hk_eq : uctHomologyMap C M n
          (TensorProduct.map (SC.π n) (LinearMap.id (R := K) (M := M)) z.1) =
          homologyMk (tensorModule C M) n ⟨z_proj, hz_proj_cyc⟩ := by
        have h_comp : ∀ u : C.X n ⊗[K] M,
            uctHomologyMap C M n (TensorProduct.map (SC.π n) (LinearMap.id (R := K) (M := M)) u) =
              homologyMk (tensorModule C M) n
                ⟨TensorProduct.map ((SC.s n).comp (SC.π n)) (LinearMap.id (R := K) (M := M)) u,
                  by
                    induction u using TensorProduct.inductionOn with
                    | tmul c m =>
                      simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
                      cases n with
                      | zero => exact trivial
                      | succ k =>
                        simp only [cycles, LinearMap.mem_ker, tensorModule, TensorProduct.map_tmul,
                          LinearMap.id_apply]
                        have h0 : C.d k (SC.s (k + 1) (SC.π (k + 1) c)) = 0 :=
                          SC.s_mem_cycles (k + 1) (SC.π (k + 1) c)
                        rw [h0, TensorProduct.zero_tmul]
                    | add a b ha hb =>
                      simp only [map_add]
                      exact Submodule.add_mem _ ha hb⟩ := by
          intro u
          induction u using TensorProduct.inductionOn with
          | tmul c m =>
            simp only [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.id_apply]
            have hs := SC.homologyMk_s n (SC.π n c)
            conv_lhs => rw [← hs]
            rw [uctHomologyMap_tmul]
          | add a b ha hb =>
            simp only [map_add]
            rw [ha, hb]
            rfl
        exact h_comp z.1
      rw [hk_eq, ← sub_eq_zero, ← map_sub, homologyMk_eq_zero_iff]
      let d_diff : C.X n ⊗[K] M := z_proj - z.1
      change d_diff ∈ boundaries (tensorModule C M) n
      have hpH_diff : TensorProduct.map (SC.pH n) (LinearMap.id (R := K) (M := M)) d_diff = 0 := by
        have hpH_idem : (SC.pH n).comp (SC.s n) = SC.s n := by
          apply LinearMap.ext
          intro u
          have hs_eq := LinearMap.congr_fun (SC.s_comp_π n) (SC.s n u)
          have hπ_s : SC.π n (SC.s n u) = u := by
            rw [SC.π_cycle n ⟨SC.s n u, SC.s_mem_cycles n u⟩, SC.homologyMk_s n u]
          simp only [LinearMap.comp_apply] at hs_eq ⊢
          rw [hπ_s] at hs_eq
          exact hs_eq.symm
        have hcomp : (TensorProduct.map (SC.pH n) (LinearMap.id (R := K) (M := M))).comp
            (TensorProduct.map ((SC.s n).comp (SC.π n)) (LinearMap.id (R := K) (M := M))) =
            TensorProduct.map (SC.pH n) (LinearMap.id (R := K) (M := M)) := by
          refine TensorProduct.ext' fun c m => ?_
          simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
          have h1 := LinearMap.congr_fun hpH_idem (SC.π n c)
          have h2 := LinearMap.congr_fun (SC.s_comp_π n) c
          simp only [LinearMap.comp_apply] at h1 h2
          rw [h1, h2]
        simp only [d_diff, z_proj, map_sub]
        rw [← LinearMap.comp_apply, hcomp, sub_self]
      have hpL_diff : TensorProduct.map (SC.pL n) (LinearMap.id (R := K) (M := M)) d_diff = 0 := by
        cases n with
        | zero =>
          have h0 : TensorProduct.map (SC.pL 0) (LinearMap.id (R := K) (M := M)) = 0 := by
            refine TensorProduct.ext' fun c m => ?_
            rw [SC.pL_zero]
            simp
          exact LinearMap.congr_fun h0 d_diff
        | succ k =>
          have h_cyc : (tensorModule C M).d k d_diff = 0 := by
            have hd_proj : (tensorModule C M).d k z_proj = 0 := hz_proj_cyc
            have hd_z : (tensorModule C M).d k z.1 = 0 := z.2
            change (tensorModule C M).d k (z_proj - z.1) = 0
            rw [map_sub, hd_proj, hd_z, sub_self]
          have h_app := congrArg (TensorProduct.map (SC.h k) (LinearMap.id (R := K) (M := M))) h_cyc
          have hcomp : (TensorProduct.map (SC.h k) (LinearMap.id (R := K) (M := M))).comp
              ((tensorModule C M).d k) =
              TensorProduct.map (SC.pL (k + 1)) (LinearMap.id (R := K) (M := M)) := by
            refine TensorProduct.ext' fun c m => ?_
            simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
            have h1 := LinearMap.congr_fun (SC.h_comp_d k) c
            simp only [LinearMap.comp_apply] at h1
            rw [h1]
          rw [← LinearMap.comp_apply, hcomp, map_zero] at h_app
          exact h_app
      have hpB_diff : TensorProduct.map (SC.pB n) (LinearMap.id (R := K) (M := M)) d_diff = d_diff := by
        have hsum : TensorProduct.map (SC.pB n) (LinearMap.id (R := K) (M := M)) d_diff +
            TensorProduct.map (SC.pH n) (LinearMap.id (R := K) (M := M)) d_diff +
            TensorProduct.map (SC.pL n) (LinearMap.id (R := K) (M := M)) d_diff = d_diff := by
          have hmap : TensorProduct.map (SC.pB n) (LinearMap.id (R := K) (M := M)) +
              TensorProduct.map (SC.pH n) (LinearMap.id (R := K) (M := M)) +
              TensorProduct.map (SC.pL n) (LinearMap.id (R := K) (M := M)) =
              LinearMap.id := by
            refine TensorProduct.ext' fun c m => ?_
            have hdec := LinearMap.congr_fun (SC.decomp n) c
            simp only [LinearMap.add_apply, LinearMap.id_apply] at hdec
            simp [← TensorProduct.add_tmul, hdec]
          exact LinearMap.congr_fun hmap d_diff
        rw [hpH_diff, hpL_diff, add_zero, add_zero] at hsum
        exact hsum
      refine ⟨TensorProduct.map (SC.h n) (LinearMap.id (R := K) (M := M)) d_diff, ?_⟩
      have hcomp : ((tensorModule C M).d n).comp
          (TensorProduct.map (SC.h n) (LinearMap.id (R := K) (M := M))) =
          TensorProduct.map (SC.pB n) (LinearMap.id (R := K) (M := M)) := by
        refine TensorProduct.ext' fun c m => ?_
        simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
        have h1 := LinearMap.congr_fun (SC.d_comp_h n) c
        simp only [LinearMap.comp_apply] at h1
        rw [h1]
      rw [← LinearMap.comp_apply, hcomp, hpB_diff])
    (by
      apply LinearMap.ext
      intro u
      induction u using TensorProduct.inductionOn with
      | tmul v m =>
        obtain ⟨c, rfl⟩ := homologyMk_surjective C n v
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        rw [uctHomologyMap_tmul, uctHomologyInv_homologyMk]
        simp [SC.π_cycle n c]
      | add a b ha hb =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, map_add] at ha hb ⊢
        rw [ha, hb])

end HomologyUCT

end UniversalCoefficient
