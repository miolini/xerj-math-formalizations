module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section

namespace BurnsideMatrix

/-!
# Burnside's Theorem on Matrix Algebras

Formalization of Burnside's theorem (`Q1996305`): if `V` is a finite-dimensional
vector space over an algebraically closed field `K`, and `A` is a `K`-subalgebra
of `Module.End K V` acting irreducibly on `V` (`Nontrivial V` and no proper
nontrivial `A`-invariant subspaces), then `A = ⊤`.

1. `schur_algClosed`: every `A`-linear endomorphism of `V` is a scalar `c • 1`.
2. `burnside_theorem`: `A = ⊤`.
3. `burnside_matrix_algebra`: matrix form for `Subalgebra K (Matrix (Fin n) (Fin n) K)`.
-/

section Burnside

/-- A `K`-subalgebra `A ≤ End_K(V)` acts *irreducibly* on `V` if `V` is nontrivial
and has no proper nontrivial `A`-invariant subspaces. -/
def ActsIrreducibly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Subalgebra K (Module.End K V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule K V, (∀ a ∈ A, ∀ v ∈ W, a v ∈ W) → W = ⊥ ∨ W = ⊤

private lemma isSimpleModule_of_actsIrreducibly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] {A : Subalgebra K (Module.End K V)}
    (hirr : ActsIrreducibly A) : IsSimpleModule A V := by
  have : Nontrivial V := hirr.1
  rw [isSimpleModule_iff]
  refine ⟨fun W => ?_⟩
  let W_K : Submodule K V :=
    { carrier := (W : Set V)
      zero_mem' := W.zero_mem
      add_mem' := fun hx hy => W.add_mem hx hy
      smul_mem' := fun c v hv => by
        have hsmul : c • v = (algebraMap K A c) • v := by
          change c • v = (c • (1 : Module.End K V)) v
          simp
        rw [hsmul]
        exact W.smul_mem (algebraMap K A c) hv }
  rcases hirr.2 W_K (fun a ha v hv => W.smul_mem ⟨a, ha⟩ hv) with hbot | htop
  · left; ext v; exact SetLike.ext_iff.mp hbot v
  · right; ext v; exact SetLike.ext_iff.mp htop v

/-- **Schur's Lemma over Algebraically Closed Fields**: If `A ≤ End_K(V)` acts
irreducibly on a finite-dimensional space `V` over an algebraically closed field `K`,
every `A`-linear endomorphism of `V` is a scalar multiple of the identity. -/
theorem schur_algClosed {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A : Subalgebra K (Module.End K V)} (hirr : ActsIrreducibly A)
    (f : Module.End A V) :
    ∃ c : K, ∀ v : V, f v = c • v := by
  have : Nontrivial V := hirr.1
  have : IsSimpleModule A V := isSimpleModule_of_actsIrreducibly hirr
  let f_K : Module.End K V := f.restrictScalars K
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue f_K
  refine ⟨c, fun v => ?_⟩
  let g : Module.End A V := f - algebraMap K (Module.End A V) c
  have hker_ne : LinearMap.ker g ≠ ⊥ := by
    intro hbot
    have heig : f_K.eigenspace c ≠ ⊥ := hc
    rw [Module.End.eigenspace_def] at heig
    apply heig
    rw [eq_bot_iff]
    intro w hw
    rw [LinearMap.mem_ker] at hw
    have hw' : w ∈ LinearMap.ker g := by
      rw [LinearMap.mem_ker]
      simpa [g, f_K, Algebra.algebraMap_eq_smul_one] using hw
    rw [hbot] at hw'
    exact hw'
  have hker_top : LinearMap.ker g = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (LinearMap.ker g)).resolve_left hker_ne
  have hv_mem : v ∈ LinearMap.ker g := hker_top.symm ▸ trivial
  rw [LinearMap.mem_ker] at hv_mem
  have hv' : f v - c • v = 0 := by
    simpa [g, Algebra.algebraMap_eq_smul_one] using hv_mem
  exact sub_eq_zero.mp hv'

/-- **Burnside's Theorem on Matrix Algebras**: If `V` is a finite-dimensional vector
space over an algebraically closed field `K`, and `A : Subalgebra K (Module.End K V)`
acts irreducibly on `V`, then `A = ⊤`. -/
theorem burnside_theorem {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A : Subalgebra K (Module.End K V)} (hirr : ActsIrreducibly A) :
    A = ⊤ := by
  have : Nontrivial V := hirr.1
  have : IsSimpleModule A V := isSimpleModule_of_actsIrreducibly hirr
  have : IsSemisimpleModule A V := inferInstance
  have : Module.Finite (Module.End A V) V := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := K) (M := V)
    refine ⟨⟨s, ?_⟩⟩
    rw [eq_top_iff]
    intro v _
    have hv : v ∈ Submodule.span K (s : Set V) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ (h₁ Submodule.mem_top) (h₂ Submodule.mem_top)
    | smul c x _ hx =>
      have hsmul : c • x = (algebraMap K (Module.End A V) c) • x := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hsmul]
      exact Submodule.smul_mem _ _ (hx Submodule.mem_top)
  rw [eq_top_iff]
  intro T _
  let T' : Module.End (Module.End A V) V :=
    { toFun := T
      map_add' := T.map_add
      map_smul' := fun f v => by
        obtain ⟨c, hc⟩ := schur_algClosed hirr f
        simp only [RingHom.id_apply, Module.End.smul_def]
        rw [hc (T v), hc v, T.map_smul] }
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := V) T'
  have ha_eq : (a : Module.End K V) = T := by
    ext v
    exact LinearMap.congr_fun ha v
  rw [← ha_eq]
  exact a.2

/-- **Burnside's Theorem (Matrix Form)**: For `n ≥ 1` and an algebraically closed
field `K`, any `K`-subalgebra `A ≤ Matrix (Fin n) (Fin n) K` acting irreducibly
on `Fin n → K` equals `⊤`. -/
theorem burnside_matrix_algebra {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} [NeZero n]
    (A : Subalgebra K (Matrix (Fin n) (Fin n) K))
    (hirr : ActsIrreducibly (A.map (Matrix.toLinAlgEquiv (Pi.basisFun K (Fin n))).toAlgHom)) :
    A = ⊤ := by
  let e := Matrix.toLinAlgEquiv (Pi.basisFun K (Fin n))
  have htop : A.map e.toAlgHom = ⊤ := burnside_theorem hirr
  rw [eq_top_iff]
  intro M _
  have hmem : e M ∈ A.map e.toAlgHom := htop.symm ▸ trivial
  rcases hmem with ⟨M', hM', hMM'⟩
  have heq : M' = M := e.injective hMM'
  rwa [← heq]

end Burnside

end BurnsideMatrix
