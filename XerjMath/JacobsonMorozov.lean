module

public import Mathlib

/-!
# Jacobson-Morozov Theorem

This file formalizes the Jacobson-Morozov theorem for finite-dimensional Lie algebras with
nondegenerate Killing form (in particular, finite-dimensional semisimple Lie algebras) over a
field of characteristic zero:

For any nonzero nilpotent element `e` (meaning `e ≠ 0` and `IsNilpotent (LieAlgebra.ad k L e)`),
there exist `h f : L` such that `IsSl2Triple h e f`, i.e., `h ≠ 0`, `⁅e, f⁆ = h`,
`⁅h, e⁆ = 2 • e`, and `⁅h, f⁆ = -(2 • f)`.
-/

public section

namespace JacobsonMorozov

section LinearAlgebraHelpers

open Module LinearMap
open scoped TensorProduct

/-- If `f : End K V` preserves a submodule `p`, then `trace K V f` equals
`trace K p (f.restrict hp)` plus `trace K (V ⧸ p) (p.mapQ p f ...)`. -/
lemma trace_eq_trace_restrict_add_quot {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : End K V) (p : Submodule K V)
    (hp : ∀ x ∈ p, f x ∈ p) :
    trace K V f =
      trace K p (f.restrict hp) +
        trace K (V ⧸ p) (Submodule.mapQ p p f (fun _ hx => hp _ hx)) := by
  classical
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  let b₁ := Module.Basis.ofVectorSpace K p
  let b₂ := Module.Basis.ofVectorSpace K q
  let e : V ≃ₗ[K] p × q := (Submodule.prodEquivOfIsCompl p q hq).symm
  let eq_quot : q ≃ₗ[K] V ⧸ p := (Submodule.quotientEquivOfIsCompl p q hq).symm
  let b := (b₁.prod b₂).map e.symm
  have he_symm : ∀ (x₁ : p) (x₂ : q), e.symm (x₁, x₂) = (x₁ : V) + (x₂ : V) :=
    fun x₁ x₂ => rfl
  rw [trace_eq_matrix_trace K b f,
    trace_eq_matrix_trace K b₁ (f.restrict hp),
    trace_eq_matrix_trace K (b₂.map eq_quot) (Submodule.mapQ p p f (fun _ hx => hp _ hx))]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, toMatrix_apply, Basis.map_apply]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hb₁ : e.symm (b₁ i, 0) = (b₁ i : V) := by rw [he_symm]; simp
    have hi : f (b₁ i : V) ∈ p := hp _ (b₁ i).2
    have h1 : (b₁.prod b₂).repr (e (f (b₁ i : V))) (Sum.inl i) =
        b₁.repr ⟨f (b₁ i : V), hi⟩ i := by
      have he : e (f (b₁ i : V)) = (⟨f (b₁ i : V), hi⟩, 0) := by
        apply e.symm.injective
        rw [e.symm_apply_apply, he_symm]
        simp
      rw [he, Basis.prod_repr_inl]
    simpa [b, Basis.prod_apply, hb₁, LinearMap.restrict_apply] using h1
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hb₂ : e.symm (0, b₂ j) = (b₂ j : V) := by rw [he_symm]; simp
    have hq_rep : ∀ y : V, (b₁.prod b₂).repr (e y) (Sum.inr j) =
        (b₂.map eq_quot).repr (Submodule.mkQ p y) j := by
      intro y
      have hy : ((e y).1 : V) + ((e y).2 : V) = y := by
        simpa [he_symm] using e.symm_apply_apply y
      rw [← hy]
      have hey : e (((e y).1 : V) + ((e y).2 : V)) = e y := by rw [hy]
      rw [hey, Basis.prod_repr_inr, map_add, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero p).mpr (e y).1.2, zero_add]
      have hmk : Submodule.mkQ p ((e y).2 : V) = eq_quot (e y).2 := rfl
      rw [hmk]
      simp [Basis.map_repr]
    simpa [b, Basis.prod_apply, hb₂, eq_quot, Submodule.mapQ_apply] using hq_rep (f (b₂ j : V))

lemma mem_biSup_of_forall_mem {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (P : ι → Submodule K V) (f : End K V) (hf : ∀ i, ∀ x ∈ P i, f x ∈ P i) (s : Finset ι) :
    ∀ x ∈ ⨆ i ∈ s, P i, f x ∈ ⨆ i ∈ s, P i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx ⊢
    simp [hx]
  | insert a s' _ ih =>
    intro x hx
    rw [Finset.iSup_insert] at hx ⊢
    rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hf a x₁ hx₁))
      (Submodule.mem_sup_right (ih x₂ hx₂))

lemma trace_biSup_eq_sum_of_iSupIndep {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [DecidableEq ι] (P : ι → Submodule K V) (hP : iSupIndep P)
    (f : End K V) (hf : ∀ i, ∀ x ∈ P i, f x ∈ P i) (s : Finset ι) :
    trace K ↥(⨆ i ∈ s, P i) (f.restrict (mem_biSup_of_forall_mem P f hf s)) =
      ∑ i ∈ s, trace K (P i) (f.restrict (hf i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    let b0 := Module.Basis.ofVectorSpace K ↥(⨆ i ∈ (∅ : Finset ι), P i)
    have : IsEmpty (Module.Basis.ofVectorSpaceIndex K ↥(⨆ i ∈ (∅ : Finset ι), P i)) := by
      refine ⟨fun i => ?_⟩
      have h0 : b0 i = 0 := by
        apply Subtype.ext
        have : (b0 i : V) ∈ (⊥ : Submodule K V) := by
          simpa using (b0 i).2
        simpa using this
      exact b0.ne_zero i h0
    rw [trace_eq_matrix_trace K b0]
    simp [Matrix.trace]
  | insert a s' ha ih =>
    have hdisj : Disjoint (P a) (⨆ i ∈ s', P i) := hP.disjoint_biSup ha
    have hsup : ⨆ i ∈ insert a s', P i = P a ⊔ ⨆ i ∈ s', P i := Finset.iSup_insert _ _ _
    let p₁ : Submodule K ↥(⨆ i ∈ insert a s', P i) :=
      (P a).comap (Submodule.subtype _)
    let p₂ : Submodule K ↥(⨆ i ∈ insert a s', P i) :=
      (⨆ i ∈ s', P i).comap (Submodule.subtype _)
    have hcompl : IsCompl p₁ p₂ := by
      constructor
      · rw [disjoint_iff, eq_bot_iff]
        rintro ⟨x, hx⟩ ⟨hx₁, hx₂⟩
        change x ∈ P a at hx₁
        change x ∈ ⨆ i ∈ s', P i at hx₂
        have h0 : x = 0 := Submodule.disjoint_def.mp hdisj x hx₁ hx₂
        exact Subtype.ext h0
      · rw [codisjoint_iff, eq_top_iff]
        rintro ⟨x, hx⟩ _
        rw [hsup] at hx
        rcases Submodule.mem_sup.mp hx with ⟨x₁, hx₁, x₂, hx₂, hsum⟩
        have hx₁' : x₁ ∈ ⨆ i ∈ insert a s', P i := hsup ▸ Submodule.mem_sup_left hx₁
        have hx₂' : x₂ ∈ ⨆ i ∈ insert a s', P i := hsup ▸ Submodule.mem_sup_right hx₂
        refine Submodule.mem_sup.mpr ⟨⟨x₁, hx₁'⟩, hx₁, ⟨x₂, hx₂'⟩, hx₂, ?_⟩
        exact Subtype.ext hsum
    let e_prod := Submodule.prodEquivOfIsCompl p₁ p₂ hcompl
    let e₁ : p₁ ≃ₗ[K] P a :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, hsup ▸ Submodule.mem_sup_left x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e₂ : p₂ ≃ₗ[K] ↥(⨆ i ∈ s', P i) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, hsup ▸ Submodule.mem_sup_right x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let e := (e_prod.symm).trans (e₁.prodCongr e₂)
    have hconj : e.conj (f.restrict (mem_biSup_of_forall_mem P f hf (insert a s'))) =
        (f.restrict (hf a)).prodMap (f.restrict (mem_biSup_of_forall_mem P f hf s')) := by
      apply LinearMap.ext fun xy => ?_
      have hsymm : (f.restrict (mem_biSup_of_forall_mem P f hf (insert a s'))) (e.symm xy) =
          e.symm (((f.restrict (hf a)).prodMap (f.restrict (mem_biSup_of_forall_mem P f hf s'))) xy) := by
        apply Subtype.ext
        rcases xy with ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩
        have hcoprod : ∀ (u : p₁) (v : p₂), (e_prod (u, v) : ↥(⨆ i ∈ insert a s', P i)).1 = u.1.1 + v.1.1 :=
          fun _ _ => rfl
        change f ((e_prod (⟨⟨x₁, _⟩, hx₁⟩, ⟨⟨x₂, _⟩, hx₂⟩) : ↥(⨆ i ∈ insert a s', P i)).1) =
          (e_prod (⟨⟨f x₁, _⟩, hf a x₁ hx₁⟩, ⟨⟨f x₂, _⟩, mem_biSup_of_forall_mem P f hf s' x₂ hx₂⟩) :
            ↥(⨆ i ∈ insert a s', P i)).1
        rw [hcoprod, hcoprod, map_add]
      calc e ((f.restrict (mem_biSup_of_forall_mem P f hf (insert a s'))) (e.symm xy))
        _ = e (e.symm (((f.restrict (hf a)).prodMap (f.restrict (mem_biSup_of_forall_mem P f hf s'))) xy)) :=
            congr_arg e hsymm
        _ = ((f.restrict (hf a)).prodMap (f.restrict (mem_biSup_of_forall_mem P f hf s'))) xy :=
            e.apply_symm_apply _
    rw [← trace_conj' _ e, hconj, trace_prodMap', ih, Finset.sum_insert ha]

lemma isNilpotent_of_forall_trace_pow_eq_zero_algClosed {L V : Type*} [Field L] [CharZero L]
    [IsAlgClosed L] [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (WL : End L V) (hWL_tr : ∀ m : ℕ, 1 ≤ m → trace L V (WL ^ m) = 0) :
    IsNilpotent WL := by
  classical
  have htop : ⨆ μ : L, WL.maxGenEigenspace μ = ⊤ := Module.End.iSup_maxGenEigenspace_eq_top WL
  have hind : iSupIndep WL.maxGenEigenspace := Module.End.independent_maxGenEigenspace WL
  obtain ⟨s, hs⟩ : ∃ s : Finset L, ⨆ μ ∈ s, WL.maxGenEigenspace μ = ⊤ := by
    let b := Module.Basis.ofVectorSpace L V
    let S : Finset L → Submodule L V := fun s => ⨆ μ ∈ s, WL.maxGenEigenspace μ
    have hdir : Directed (· ≤ ·) S := fun s₁ s₂ =>
      ⟨s₁ ∪ s₂, iSup₂_le fun μ hμ => le_iSup₂ (f := fun μ _ => WL.maxGenEigenspace μ) μ (Finset.mem_union_left s₂ hμ),
        iSup₂_le fun μ hμ => le_iSup₂ (f := fun μ _ => WL.maxGenEigenspace μ) μ (Finset.mem_union_right s₁ hμ)⟩
    have hS_top : ⨆ s : Finset L, S s = ⊤ := by
      rw [← htop]
      exact le_antisymm (iSup_le fun s => iSup₂_le fun μ _ => le_iSup _ μ)
        (iSup_le fun μ => le_iSup_of_le {μ}
          (le_iSup₂ (f := fun μ _ => WL.maxGenEigenspace μ) μ (Finset.mem_singleton_self μ)))
    have hex : ∀ i, ∃ s : Finset L, b i ∈ S s := by
      intro i
      have hmem : b i ∈ ⨆ s : Finset L, S s := hS_top ▸ Submodule.mem_top
      exact (Submodule.mem_iSup_of_directed S hdir).mp hmem
    choose fs hfs using hex
    refine ⟨Finset.univ.biUnion fs, eq_top_iff.mpr fun x _ => ?_⟩
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact (iSup₂_le fun μ hμ =>
      le_iSup₂ (f := fun μ _ => WL.maxGenEigenspace μ) μ
        (Finset.subset_biUnion_of_mem fs (Finset.mem_univ i) hμ)) (hfs i)
  have hpres : ∀ μ : L, ∀ x ∈ WL.maxGenEigenspace μ, WL x ∈ WL.maxGenEigenspace μ :=
    fun μ x hx => Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl WL) μ hx
  have hpres_pow : ∀ (m : ℕ) (μ : L), ∀ x ∈ WL.maxGenEigenspace μ, (WL ^ m) x ∈ WL.maxGenEigenspace μ := by
    intro m μ x hx
    induction m with
    | zero => simpa using hx
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hpres μ _ ih
  have htr_sum : ∀ m : ℕ, trace L V (WL ^ m) =
      ∑ μ ∈ s, trace L (WL.maxGenEigenspace μ) ((WL ^ m).restrict (hpres_pow m μ)) := by
    intro m
    let e_top : ↥(⨆ μ ∈ s, WL.maxGenEigenspace μ) ≃ₗ[L] V :=
      (LinearEquiv.ofEq _ ⊤ hs).trans Submodule.topEquiv
    have hconj : e_top.conj ((WL ^ m).restrict (mem_biSup_of_forall_mem WL.maxGenEigenspace (WL ^ m) (hpres_pow m) s)) =
        WL ^ m := by
      ext x; rfl
    conv_lhs => rw [← hconj]
    rw [trace_conj', trace_biSup_eq_sum_of_iSupIndep WL.maxGenEigenspace hind (WL ^ m) (hpres_pow m) s]
  have htr_eig : ∀ (m : ℕ) (μ : L),
      trace L (WL.maxGenEigenspace μ) ((WL ^ m).restrict (hpres_pow m μ)) =
        (finrank L (WL.maxGenEigenspace μ) : L) * μ ^ m := by
    intro m μ
    let Rμ : End L (WL.maxGenEigenspace μ) := WL.restrict (hpres μ)
    let Nμ : End L (WL.maxGenEigenspace μ) := Rμ - μ • (1 : End L (WL.maxGenEigenspace μ))
    have hN : IsNilpotent Nμ := by
      let bμ := Module.Basis.ofVectorSpace L (WL.maxGenEigenspace μ)
      have hex : ∀ i, ∃ k : ℕ, (Nμ ^ k) (bμ i) = 0 := by
        intro i
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (bμ i).2
        refine ⟨k, ?_⟩
        apply Subtype.ext
        have hpow_sub : ∀ (r : ℕ) (x : WL.maxGenEigenspace μ),
            ((Nμ ^ r) x : V) = ((WL - μ • 1) ^ r) x.1 := by
          intro r x
          induction r with
          | zero => simp
          | succ r ihr =>
            rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihr]
            simp [Nμ, Rμ, LinearMap.sub_apply, LinearMap.smul_apply]
        simpa [hpow_sub] using hk
      choose ks hks using hex
      refine ⟨Finset.univ.sup ks + 1, ?_⟩
      apply LinearMap.ext fun x => ?_
      rw [← bμ.sum_repr x, map_sum, LinearMap.zero_apply]
      refine Fintype.sum_eq_zero _ fun i => ?_
      rw [map_smul, smul_eq_zero]
      right
      have hle : ks i ≤ Finset.univ.sup ks + 1 :=
        Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, add_comm, pow_add, mul_apply_eq_comp, hks i, map_zero]
    have hpow_R : (WL ^ m).restrict (hpres_pow m μ) = Rμ ^ m := by
      ext ⟨x, hx⟩
      induction m generalizing x hx with
      | zero => simp [Rμ]
      | succ m ih =>
        simp only [LinearMap.restrict_apply, pow_succ', mul_apply_eq_comp]
        change WL ((WL ^ m) x) = WL ((Rμ ^ m) ⟨x, hx⟩).1
        congr 1
        exact ih x hx
    rw [hpow_R]
    have hR : Rμ = μ • (1 : End L (WL.maxGenEigenspace μ)) + Nμ := by
      simp [Nμ]
    have hcomm : Commute (μ • (1 : End L (WL.maxGenEigenspace μ))) Nμ :=
      (Commute.one_left Nμ).smul_left μ
    rw [hR, hcomm.add_pow, map_sum]
    have hsplit : ∑ i ∈ Finset.range (m + 1),
        trace L (WL.maxGenEigenspace μ)
          ((μ • (1 : End L _)) ^ i * Nμ ^ (m - i) * (m.choose i : End L _)) =
        trace L (WL.maxGenEigenspace μ)
          ((μ • (1 : End L _)) ^ m * Nμ ^ 0 * (m.choose m : End L _)) +
        ∑ i ∈ Finset.range m,
          trace L (WL.maxGenEigenspace μ)
            ((μ • (1 : End L _)) ^ i * Nμ ^ (m - i) * (m.choose i : End L _)) := by
      rw [Finset.sum_range_succ, Nat.sub_self, add_comm]
    rw [hsplit]
    have hnil_terms : ∀ i ∈ Finset.range m,
        trace L (WL.maxGenEigenspace μ)
          ((μ • (1 : End L _)) ^ i * Nμ ^ (m - i) * (m.choose i : End L _)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      have hsub : 1 ≤ m - i := Nat.sub_pos_of_lt hi
      have hNpow : IsNilpotent (Nμ ^ (m - i)) := by
        obtain ⟨n, hn⟩ := hN
        refine ⟨n, ?_⟩
        rw [← pow_mul, mul_comm (m - i) n, pow_mul, hn, zero_pow (Nat.ne_of_gt hsub)]
      have hcomm1 : Commute ((μ • (1 : End L (WL.maxGenEigenspace μ))) ^ i) (Nμ ^ (m - i)) :=
        (hcomm.pow_left i).pow_right (m - i)
      have hnil1 : IsNilpotent ((μ • (1 : End L _)) ^ i * Nμ ^ (m - i)) :=
        hcomm1.isNilpotent_mul_left hNpow
      have hnil2 : IsNilpotent ((m.choose i : ℕ) • ((μ • (1 : End L _)) ^ i * Nμ ^ (m - i))) := by
        obtain ⟨k, hk⟩ := hnil1
        refine ⟨k, ?_⟩
        rw [smul_pow, hk, smul_zero]
      have htr0 := (isNilpotent_trace_of_isNilpotent hnil2).eq_zero
      rwa [nsmul_eq_mul, Nat.cast_comm] at htr0
    rw [Finset.sum_eq_zero hnil_terms, add_zero, pow_zero, mul_one, Nat.choose_self,
      Nat.cast_one, mul_one]
    have hsmul_pow : (μ • (1 : End L (WL.maxGenEigenspace μ))) ^ m = μ ^ m • 1 := by
      simp [smul_pow]
    rw [hsmul_pow, map_smul, trace_one, smul_eq_mul, mul_comm]
  let t := s.filter (fun μ => μ ≠ 0 ∧ WL.maxGenEigenspace μ ≠ ⊥)
  have ht_empty : t = ∅ := by
    by_contra ht
    have hnon : t.Nonempty := Finset.ne_empty_iff_nonempty.mp ht
    let n := t.card
    let e_fin : Fin n ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
    let lam : Fin n → L := fun i => (e_fin i).1
    have hlam_inj : Function.Injective lam := by
      intro i j hij
      apply e_fin.injective
      exact Subtype.ext hij
    let Vm : Matrix (Fin n) (Fin n) L := (Matrix.vandermonde lam).transpose * Matrix.diagonal lam
    have hdet : Vm.det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_vandermonde, Matrix.det_diagonal]
      apply mul_ne_zero
      · rw [Finset.prod_ne_zero_iff]
        intro i _
        rw [Finset.prod_ne_zero_iff]
        intro j hij
        exact sub_ne_zero.mpr (hlam_inj.ne (Finset.mem_Ioi.mp hij).ne')
      · rw [Finset.prod_ne_zero_iff]
        intro i _
        exact (Finset.mem_filter.mp (e_fin i).2).2.1
    let vec : Fin n → L := fun j => (finrank L (WL.maxGenEigenspace (lam j)) : L)
    have hmul : Matrix.mulVec Vm vec = 0 := by
      ext i
      simp only [Vm, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.diagonal_apply, Matrix.vandermonde_apply, Pi.zero_apply]
      have hrow : ∑ i_1 : Fin n, (∑ j : Fin n, lam j ^ (i : ℕ) * if j = i_1 then lam j else 0) * vec i_1 =
          ∑ j : Fin n, vec j * lam j ^ ((i : ℕ) + 1) := by
        refine Finset.sum_congr rfl fun i_1 _ => ?_
        rw [Finset.sum_eq_single i_1 (fun j _ hj => by simp [hj]) (fun hi_1 => absurd (Finset.mem_univ i_1) hi_1)]
        simp only [↓reduceIte]
        rw [pow_succ]
        ring
      change (∑ i_1 : Fin n, (∑ j : Fin n, lam j ^ (i : ℕ) * if j = i_1 then lam j else 0) * vec i_1) = 0
      rw [hrow]
      have hsum_t : ∑ j : Fin n, vec j * lam j ^ ((i : ℕ) + 1) =
          ∑ μ ∈ t, (finrank L (WL.maxGenEigenspace μ) : L) * μ ^ ((i : ℕ) + 1) := by
        rw [← Finset.sum_coe_sort t]
        exact Fintype.sum_equiv e_fin _ (fun x => (finrank L (WL.maxGenEigenspace x.1) : L) * x.1 ^ ((i : ℕ) + 1))
          fun _ => rfl
      rw [hsum_t]
      have hsum_s : ∑ μ ∈ t, (finrank L (WL.maxGenEigenspace μ) : L) * μ ^ ((i : ℕ) + 1) =
          ∑ μ ∈ s, (finrank L (WL.maxGenEigenspace μ) : L) * μ ^ ((i : ℕ) + 1) := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun μ hμs hμt => ?_
        rw [Finset.mem_filter, not_and, not_and] at hμt
        by_cases h0 : μ = 0
        · simp [h0]
        · have hbot : WL.maxGenEigenspace μ = ⊥ := by
            by_contra hnb
            exact hμt hμs h0 hnb
          simp [hbot]
      rw [hsum_s]
      have htr := hWL_tr ((i : ℕ) + 1) (Nat.succ_pos i)
      rw [htr_sum] at htr
      simp_rw [htr_eig] at htr
      exact htr
    have hvec0 : vec = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hmul
    obtain ⟨μ₀, hμ₀⟩ := hnon
    let j₀ := e_fin.symm ⟨μ₀, hμ₀⟩
    have hj₀ : vec j₀ = 0 := by rw [hvec0]; rfl
    have hlam_eq : lam j₀ = μ₀ := congr_arg Subtype.val (e_fin.apply_symm_apply ⟨μ₀, hμ₀⟩)
    dsimp only [vec] at hj₀
    rw [hlam_eq] at hj₀
    have h0 : finrank L (WL.maxGenEigenspace μ₀) = 0 := Nat.cast_eq_zero.mp hj₀
    have hpos : 0 < finrank L (WL.maxGenEigenspace μ₀) :=
      Module.finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr (Finset.mem_filter.mp hμ₀).2.2)
    omega
  have hzero_top : WL.maxGenEigenspace 0 = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hs]
    refine iSup₂_le fun μ hμ => ?_
    by_cases h0 : μ = 0
    · subst h0; exact le_rfl
    · have hbot : WL.maxGenEigenspace μ = ⊥ := by
        by_contra hnb
        have hmem : μ ∈ t := Finset.mem_filter.mpr ⟨hμ, h0, hnb⟩
        rw [ht_empty] at hmem
        exact Finset.notMem_empty _ hmem
      rw [hbot]; exact bot_le
  let b := Module.Basis.ofVectorSpace L V
  have hex : ∀ i, ∃ k : ℕ, (WL ^ k) (b i) = 0 := by
    intro i
    have hmem : b i ∈ WL.maxGenEigenspace 0 := hzero_top ▸ Submodule.mem_top
    simpa [Module.End.mem_maxGenEigenspace] using hmem
  choose ks hks using hex
  refine ⟨Finset.univ.sup ks + 1, ?_⟩
  apply LinearMap.ext fun x => ?_
  rw [← b.sum_repr x, map_sum, LinearMap.zero_apply]
  refine Fintype.sum_eq_zero _ fun i => ?_
  rw [map_smul, smul_eq_zero]
  right
  have hle : ks i ≤ Finset.univ.sup ks + 1 :=
    Nat.le_succ_of_le (Finset.le_sup (Finset.mem_univ i))
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  rw [hd, add_comm, pow_add, mul_apply_eq_comp, hks i, map_zero]

lemma isNilpotent_of_forall_trace_pow_eq_zero {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : End K V) (hW : ∀ m : ℕ, 1 ≤ m → trace K V (W ^ m) = 0) :
    IsNilpotent W := by
  let L := AlgebraicClosure K
  let WL : End L (L ⊗[K] V) := W.baseChange L
  have hWL_tr : ∀ m : ℕ, 1 ≤ m → trace L (L ⊗[K] V) (WL ^ m) = 0 := by
    intro m hm
    have hpow : WL ^ m = (W ^ m).baseChange L := by
      clear hm hW
      induction m with
      | zero => simp [WL]
      | succ m ih => rw [pow_succ, ih, pow_succ, LinearMap.baseChange_mul]
    rw [hpow, trace_baseChange, hW m hm, map_zero]
  obtain ⟨N, hN⟩ := isNilpotent_of_forall_trace_pow_eq_zero_algClosed WL hWL_tr
  refine ⟨N, ?_⟩
  apply LinearMap.ext fun x => ?_
  have h1 : ((W ^ N).baseChange L) (1 ⊗ₜ[K] x) = 0 := by
    have hpow : WL ^ N = (W ^ N).baseChange L := by
      clear hN
      induction N with
      | zero => simp [WL]
      | succ n ih => rw [pow_succ, ih, pow_succ, LinearMap.baseChange_mul]
    rw [← hpow, hN, LinearMap.zero_apply]
  rw [LinearMap.baseChange_tmul] at h1
  by_contra hx
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual K V, φ ((W ^ N) x) = 1 := by
    let b := Module.Basis.ofVectorSpace K V
    have hne : b.repr ((W ^ N) x) ≠ 0 := fun h => hx (b.repr.injective (by simp [h]))
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
    refine ⟨(b.repr ((W ^ N) x) i)⁻¹ • (b.coord i), ?_⟩
    simp [Basis.coord_apply, inv_mul_cancel₀ hi]
  let eval : (L ⊗[K] V) →ₗ[K] L :=
    TensorProduct.lift
      { toFun := fun a =>
          { toFun := fun v => φ v • a
            map_add' := fun u v => by simp [add_smul]
            map_smul' := fun r v => by simp [smul_smul] }
        map_add' := fun a b => by ext v; simp [smul_add]
        map_smul' := fun r a => by
          ext v
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [smul_comm] }
  have heval : eval (1 ⊗ₜ[K] (W ^ N) x) = 1 := by
    dsimp [eval]
    rw [hφ, one_smul]
  rw [h1, map_zero] at heval
  exact zero_ne_one heval

lemma trace_comp_eq_zero_of_isNilpotent_of_commute_lie {K V : Type*} [Field K] [CharZero K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (E Z : End K V) (hE : IsNilpotent E) (hEZ : E * (E * Z - Z * E) = (E * Z - Z * E) * E) :
    trace K V (E * Z) = 0 := by
  let W : End K V := E * Z - Z * E
  have hEW : E * W = W * E := hEZ
  have hEW_pow : ∀ k : ℕ, E * W ^ k = W ^ k * E := fun k => Commute.pow_right hEW k
  have hW_tr : ∀ m : ℕ, 1 ≤ m → trace K V (W ^ m) = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [pow_succ']
    have h1 : W * W ^ k = E * (Z * W ^ k) - Z * (E * W ^ k) := by
      simp only [W, sub_mul, mul_assoc]
    rw [h1, map_sub, hEW_pow k, ← mul_assoc Z (W ^ k) E, trace_mul_comm K (Z * W ^ k) E,
      ← mul_assoc E Z (W ^ k), sub_self]
  have hW_nil : IsNilpotent W := isNilpotent_of_forall_trace_pow_eq_zero W hW_tr
  have hEZ_pow : ∀ k : ℕ, E * Z * E ^ k = E ^ (k + 1) * Z - (k : ℕ) • (E ^ k * W) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc E * Z * E ^ (k + 1)
        _ = (E * Z * E ^ k) * E := by rw [pow_succ, ← mul_assoc]
        _ = (E ^ (k + 1) * Z - k • (E ^ k * W)) * E := by rw [ih]
        _ = E ^ (k + 1) * (Z * E) - k • (E ^ k * (W * E)) := by
            simp only [sub_mul, smul_mul_assoc, mul_assoc]
        _ = E ^ (k + 1) * (E * Z - W) - k • (E ^ k * (E * W)) := by
            have hZE : Z * E = E * Z - W := by simp [W]
            rw [← hEW, hZE]
        _ = E ^ (k + 2) * Z - (k + 1) • (E ^ (k + 1) * W) := by
            rw [mul_sub, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_succ,
              add_smul, one_smul]
            have h1 : k + 1 + 1 = k + 2 := by omega
            rw [h1]
            abel
  let P : ℕ → Submodule K V := fun k => LinearMap.range (E ^ k)
  have hP_anti : ∀ k, P (k + 1) ≤ P k := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    rw [pow_succ, mul_apply_eq_comp]
    exact ⟨E x, rfl⟩
  have hP_pres_EZ : ∀ k, ∀ x ∈ P k, (E * Z) x ∈ P k := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    change (E * Z * E ^ k) x ∈ P k
    rw [hEZ_pow k, LinearMap.sub_apply, LinearMap.smul_apply]
    refine Submodule.sub_mem _ ?_ (nsmul_mem ?_ _)
    · rw [pow_succ, mul_apply_eq_comp]; exact ⟨E (Z x), rfl⟩
    · exact ⟨W x, rfl⟩
  have hP_pres_W : ∀ k, ∀ x ∈ P k, W x ∈ P k := by
    intro k y hy
    rcases hy with ⟨x, rfl⟩
    have hWk : W * E ^ k = E ^ k * W := (Commute.pow_right (Commute.symm hEW) k).eq
    change (W * E ^ k) x ∈ P k
    rw [hWk, mul_apply_eq_comp]
    exact ⟨W x, rfl⟩
  have htr_step : ∀ k : ℕ,
      trace K (P k) ((E * Z).restrict (hP_pres_EZ k)) =
        trace K (P (k + 1)) ((E * Z).restrict (hP_pres_EZ (k + 1))) := by
    intro k
    let Q : Submodule K (P k) := (P (k + 1)).comap (Submodule.subtype (P k))
    have hQ_pres : ∀ x ∈ Q, (E * Z).restrict (hP_pres_EZ k) x ∈ Q := by
      intro ⟨x, hx⟩ hxq
      exact hP_pres_EZ (k + 1) x hxq
    rw [trace_eq_trace_restrict_add_quot ((E * Z).restrict (hP_pres_EZ k)) Q hQ_pres]
    let eQ : Q ≃ₗ[K] P (k + 1) :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun x => ⟨⟨x.1, hP_anti k x.2⟩, x.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hconj : eQ.conj (((E * Z).restrict (hP_pres_EZ k)).restrict hQ_pres) =
        (E * Z).restrict (hP_pres_EZ (k + 1)) := by
      ext x; rfl
    rw [← hconj, trace_conj']
    suffices hq0 : trace K (P k ⧸ Q)
        (Submodule.mapQ Q Q ((E * Z).restrict (hP_pres_EZ k)) (fun _ hx => hQ_pres _ hx)) = 0 by
      rw [hq0, add_zero]
    let Wk : End K (P k) := W.restrict (hP_pres_W k)
    have hWk_nil : IsNilpotent Wk := by
      obtain ⟨N, hN⟩ := hW_nil
      refine ⟨N, ?_⟩
      ext ⟨x, hx⟩
      have hpow : ∀ (r : ℕ) (y : P k), ((Wk ^ r) y : V) = (W ^ r) y.1 := by
        intro r y
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp, ← ihr]
          rfl
      simp [hpow, hN]
    have hQW : ∀ x ∈ Q, Wk x ∈ Q := by
      intro ⟨x, hx⟩ hxq
      exact hP_pres_W (k + 1) x hxq
    let Wq : End K (P k ⧸ Q) := Submodule.mapQ Q Q Wk (fun _ hx => hQW _ hx)
    have hWq_nil : IsNilpotent Wq := by
      obtain ⟨N, hN⟩ := hWk_nil
      refine ⟨N, ?_⟩
      ext x
      have hpow : ∀ (r : ℕ) (x : P k), (Wq ^ r) (Submodule.mkQ Q x) = Submodule.mkQ Q ((Wk ^ r) x) := by
        intro r x
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [pow_succ', mul_apply_eq_comp, ihr, pow_succ', mul_apply_eq_comp]
          simp [Wq, Submodule.mapQ_apply]
      change (Wq ^ N) (Submodule.mkQ Q x) = 0
      rw [hpow, hN, LinearMap.zero_apply, map_zero]
    have hmap_eq : Submodule.mapQ Q Q ((E * Z).restrict (hP_pres_EZ k)) (fun _ hx => hQ_pres _ hx) =
        -((k : K) • Wq) := by
      ext x
      rcases x with ⟨_, ⟨u, rfl⟩⟩
      change (Submodule.mapQ Q Q ((E * Z).restrict (hP_pres_EZ k)) (fun _ hx => hQ_pres _ hx))
          (Submodule.mkQ Q ⟨(E ^ k) u, ⟨u, rfl⟩⟩) =
        (-((k : K) • Wq)) (Submodule.mkQ Q ⟨(E ^ k) u, ⟨u, rfl⟩⟩)
      dsimp only [Wq, Wk]
      rw [LinearMap.neg_apply, LinearMap.smul_apply, Submodule.mkQ_apply,
        Submodule.mapQ_apply, Submodule.mapQ_apply,
        ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_neg, Submodule.Quotient.eq,
        sub_neg_eq_add]
      change (((E * Z).restrict (hP_pres_EZ k)) ⟨(E ^ k) u, ⟨u, rfl⟩⟩ +
          (k : K) • W.restrict (hP_pres_W k) ⟨(E ^ k) u, ⟨u, rfl⟩⟩ : P k).1 ∈ P (k + 1)
      have hcoe : (((E * Z).restrict (hP_pres_EZ k)) ⟨(E ^ k) u, ⟨u, rfl⟩⟩ +
          (k : K) • W.restrict (hP_pres_W k) ⟨(E ^ k) u, ⟨u, rfl⟩⟩ : P k).1 =
          (E * Z) ((E ^ k) u) + (k : K) • W ((E ^ k) u) := rfl
      rw [hcoe]
      have hLHS : (E * Z) ((E ^ k) u) + (k : K) • W ((E ^ k) u) = (E ^ (k + 1)) (Z u) := by
        have h1 := congr_arg (fun (f : End K V) => f u) (hEZ_pow k)
        simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply] at h1
        rw [mul_apply_eq_comp, h1]
        have hWk_u : W ((E ^ k) u) = (E ^ k) (W u) := by
          have := congr_arg (fun (f : End K V) => f u) (Commute.pow_right hEW.symm k).eq
          simpa [mul_apply_eq_comp] using this
        rw [hWk_u, ← Nat.cast_smul_eq_nsmul K k]
        abel
      rw [hLHS]
      exact ⟨Z u, rfl⟩
    rw [hmap_eq, map_neg, map_smul, (isNilpotent_trace_of_isNilpotent hWq_nil).eq_zero,
      smul_zero, neg_zero]
  obtain ⟨N, hN⟩ := hE
  have htr_down : ∀ d : ℕ, trace K (P (N - d)) ((E * Z).restrict (hP_pres_EZ (N - d))) = 0 := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.sub_zero]
      have hPN : P N = ⊥ := by
        rw [eq_bot_iff]
        rintro y ⟨x, rfl⟩
        simp [hN]
      let bN := Module.Basis.ofVectorSpace K ↥(P N)
      have : IsEmpty (Module.Basis.ofVectorSpaceIndex K ↥(P N)) := by
        refine ⟨fun i => ?_⟩
        have h0 : bN i = 0 := by
          apply Subtype.ext
          have : (bN i : V) ∈ (⊥ : Submodule K V) := hPN ▸ (bN i).2
          simpa using this
        exact bN.ne_zero i h0
      rw [trace_eq_matrix_trace K bN]
      simp [Matrix.trace]
    | succ d ih =>
      by_cases hd : d + 1 ≤ N
      · have hsub : N - d = (N - (d + 1)) + 1 := by omega
        rw [htr_step (N - (d + 1)), ← hsub, ih]
      · have hzero : N - (d + 1) = 0 := by omega
        have hzero' : N - d = 0 := by omega
        rw [hzero]; rwa [hzero'] at ih
  have h0 := htr_down N
  rw [Nat.sub_self] at h0
  have hP0 : P 0 = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact ⟨x, by simp⟩
  let e0 : P 0 ≃ₗ[K] V := (LinearEquiv.ofEq _ ⊤ hP0).trans Submodule.topEquiv
  have hconj0 : e0.conj ((E * Z).restrict (hP_pres_EZ 0)) = E * Z := by
    ext x; rfl
  rw [← hconj0, trace_conj', h0]

end LinearAlgebraHelpers

section JacobsonMorozovTheorem

open Module LinearMap

/-- **Jacobson-Morozov Theorem** (for Lie algebras with nondegenerate Killing form):
For any nonzero nilpotent element `e` (meaning `e ≠ 0` and `IsNilpotent (LieAlgebra.ad k L e)`)
in a finite-dimensional Lie algebra `L` over a field `k` of characteristic zero with nondegenerate
Killing form (`LieAlgebra.IsKilling k L`), there exist `h f : L` such that `IsSl2Triple h e f`,
i.e., `h ≠ 0`, `⁅e, f⁆ = h`, `⁅h, e⁆ = 2 • e`, and `⁅h, f⁆ = -(2 • f)`. -/
theorem exists_isSl2Triple_of_isNilpotent {k L : Type*} [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieAlgebra.IsKilling k L]
    {e : L} (he_ne : e ≠ 0) (he_nil : IsNilpotent (LieAlgebra.ad k L e)) :
    ∃ h f : L, IsSl2Triple h e f := by
  let E : Module.End k L := LieAlgebra.ad k L e
  let κ : LinearMap.BilinForm k L := killingForm k L
  have hκ_nd : κ.Nondegenerate := LieAlgebra.IsKilling.killingForm_nondegenerate k L
  have hκ_symm : ∀ a b : L, κ a b = κ b a := LieModule.traceForm_comm k L L
  have hκ_inv : ∀ a b c : L, κ a ⁅b, c⁆ = -κ ⁅b, a⁆ c := by
    intro a b c
    rw [← lie_skew b a, map_neg, LinearMap.neg_apply, neg_neg,
      LieModule.traceForm_apply_lie_apply k L L]
  -- Step 1: e ∈ range (E ^ 2) via Killing orthogonality to ker (E ^ 2).
  have he_mem_orth : e ∈ κ.orthogonal (LinearMap.ker (E ^ 2)) := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    have hz2 : ⁅e, ⁅e, z⁆⁆ = 0 := by
      simpa [E, sq, mul_apply_eq_comp] using LinearMap.mem_ker.mp hz
    let Z : Module.End k L := LieAlgebra.ad k L z
    have hEZ : E * (E * Z - Z * E) = (E * Z - Z * E) * E := by
      apply sub_eq_zero.mp
      ext u
      simp only [LinearMap.zero_apply, LinearMap.sub_apply, mul_apply_eq_comp, E, Z,
        LieAlgebra.ad_apply]
      have h1 : ⁅e, ⁅z, u⁆⁆ - ⁅z, ⁅e, u⁆⁆ = ⁅⁅e, z⁆, u⁆ := (lie_lie e z u).symm
      have h2 : ⁅e, ⁅z, ⁅e, u⁆⁆⁆ - ⁅z, ⁅e, ⁅e, u⁆⁆⁆ = ⁅⁅e, z⁆, ⁅e, u⁆⁆ := (lie_lie e z ⁅e, u⁆).symm
      rw [h1, h2, ← lie_lie e ⁅e, z⁆ u, hz2, zero_lie]
    have htr : trace k L (E * Z) = 0 :=
      trace_comp_eq_zero_of_isNilpotent_of_commute_lie E Z he_nil hEZ
    have hκ_ez : κ z e = 0 := by
      rw [hκ_symm z e]
      change trace k L (E ∘ₗ Z) = 0
      simpa [Module.End.mul_eq_comp] using htr
    exact hκ_ez
  have hrange_le : LinearMap.range (E ^ 2) ≤ κ.orthogonal (LinearMap.ker (E ^ 2)) := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    have hz2 : ⁅e, ⁅e, z⁆⁆ = 0 := by
      simpa [E, sq, mul_apply_eq_comp] using LinearMap.mem_ker.mp hz
    have h1 : κ z ((E ^ 2) x) = κ z ⁅e, ⁅e, x⁆⁆ := by simp [E, sq, mul_apply_eq_comp]
    rw [h1, hκ_inv z e ⁅e, x⁆, hκ_inv ⁅e, z⁆ e x, neg_neg,
      hz2, map_zero, LinearMap.zero_apply]
  have hdim_eq : finrank k (LinearMap.range (E ^ 2)) =
      finrank k (κ.orthogonal (LinearMap.ker (E ^ 2))) := by
    rw [LinearMap.BilinForm.finrank_orthogonal hκ_nd]
    have h := LinearMap.finrank_range_add_finrank_ker (E ^ 2)
    omega
  have hrange_eq : LinearMap.range (E ^ 2) = κ.orthogonal (LinearMap.ker (E ^ 2)) :=
    Submodule.eq_of_le_of_finrank_eq hrange_le hdim_eq
  have he_range2 : e ∈ LinearMap.range (E ^ 2) := hrange_eq ▸ he_mem_orth
  obtain ⟨x, hx⟩ := he_range2
  -- Set y₀ = (-2 : k) • x and h = ⁅e, y₀⁆
  let y₀ : L := (-2 : k) • x
  let h : L := ⁅e, y₀⁆
  have hhe : ⁅h, e⁆ = 2 • e := by
    have hx' : ⁅e, ⁅e, x⁆⁆ = e := by simpa [E, sq, mul_apply_eq_comp] using hx
    calc ⁅h, e⁆
      _ = -⁅e, h⁆ := (lie_skew h e).symm
      _ = -⁅e, ⁅e, (-2 : k) • x⁆⁆ := rfl
      _ = -((-2 : k) • ⁅e, ⁅e, x⁆⁆) := by simp [lie_smul]
      _ = (2 : k) • e := by rw [hx', ← neg_smul, neg_neg]
      _ = 2 • e := by rw [two_smul, two_smul]
  -- Step 2: ad h preserves ker E, and (ad h + 2 I) y₀ ∈ ker E
  let H : End k L := LieAlgebra.ad k L h
  let Y : End k L := LieAlgebra.ad k L y₀
  have hH_eq : H = E * Y - Y * E := by
    ext u
    simp only [H, E, Y, LinearMap.sub_apply, mul_apply_eq_comp, LieAlgebra.ad_apply, h]
    exact lie_lie e y₀ u
  have hHE_eq : H * E - E * H = (2 : k) • E := by
    ext u
    simp only [H, E, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      LieAlgebra.ad_apply]
    rw [← lie_lie h e u, hhe, two_smul, add_lie, two_smul]
  have hker_pres : ∀ z ∈ LinearMap.ker E, H z ∈ LinearMap.ker E := by
    intro z hz
    rw [LinearMap.mem_ker] at hz ⊢
    have hEz : ⁅e, z⁆ = 0 := by simpa [E] using hz
    change ⁅e, ⁅h, z⁆⁆ = 0
    have hjac : ⁅e, ⁅h, z⁆⁆ = ⁅⁅e, h⁆, z⁆ + ⁅h, ⁅e, z⁆⁆ :=
      eq_add_of_sub_eq (lie_lie e h z).symm
    rw [hjac, ← lie_skew e h, hhe, two_smul, neg_lie, add_lie, hEz, lie_zero, add_zero]
    simp
  have hy₀_mem : H y₀ + (2 : k) • y₀ ∈ LinearMap.ker E := by
    rw [LinearMap.mem_ker]
    have hHy₀ : H y₀ = ⁅h, y₀⁆ := rfl
    change ⁅e, H y₀ + (2 : k) • y₀⁆ = 0
    have h2 : ⁅e, (2 : k) • y₀⁆ = (2 : k) • ⁅e, y₀⁆ := lie_smul _ _ _
    rw [hHy₀, lie_add, h2]
    have hjac : ⁅e, ⁅h, y₀⁆⁆ = ⁅⁅e, h⁆, y₀⁆ + ⁅h, ⁅e, y₀⁆⁆ :=
      eq_add_of_sub_eq (lie_lie e h y₀).symm
    rw [hjac, ← lie_skew e h, hhe, two_smul, neg_lie, add_lie]
    have hh : ⁅h, ⁅e, y₀⁆⁆ = 0 := lie_self h
    rw [hh, add_zero]
    change -(⁅e, y₀⁆ + ⁅e, y₀⁆) + (2 : k) • h = 0
    rw [← two_smul k h]
    simp
  -- Step 3: (H + 2 • 1) restricted to ker E is injective, hence surjective
  let T_full : End k L := H + (2 : k) • (1 : End k L)
  have hT_pres : ∀ z ∈ LinearMap.ker E, T_full z ∈ LinearMap.ker E := by
    intro z hz
    exact Submodule.add_mem _ (hker_pres z hz) (Submodule.smul_mem _ _ hz)
  let T : End k (LinearMap.ker E) := T_full.restrict hT_pres
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, hv_ker⟩ hvT
    by_contra hv_ne
    have hv0 : v ≠ 0 := fun h0 => hv_ne (Subtype.ext h0)
    have hv_eig : H v = (-2 : k) • v := by
      have h1 : T_full v = 0 := congr_arg Subtype.val (LinearMap.mem_ker.mp hvT)
      simp only [T_full, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self] at h1
      rw [← eq_neg_iff_add_eq_zero, ← neg_smul] at h1
      exact h1
    have hEv : E v = 0 := LinearMap.mem_ker.mp hv_ker
    have hv_range1 : v ∈ LinearMap.range (E ^ 1) := by
      rw [pow_one]
      have hHv : H v = E (Y v) := by
        have := congr_arg (fun (f : End k L) => f v) hH_eq
        simpa [mul_apply_eq_comp, hEv] using this
      rw [hv_eig] at hHv
      refine ⟨(-(2 : k))⁻¹ • Y v, ?_⟩
      rw [map_smul, ← hHv, smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr (two_ne_zero)), one_smul]
    obtain ⟨N, hN⟩ := he_nil
    have hv_not_N : v ∉ LinearMap.range (E ^ N) := by
      rintro ⟨w, hw⟩
      rw [hN, LinearMap.zero_apply] at hw
      exact hv0 hw.symm
    have hex_r : ∃ r : ℕ, v ∉ LinearMap.range (E ^ r) := ⟨N, hv_not_N⟩
    classical
    let r := Nat.find hex_r
    have hr_spec : v ∉ LinearMap.range (E ^ r) := Nat.find_spec hex_r
    have hr_ge2 : 2 ≤ r := by
      by_contra hr_lt
      have hr_le1 : r ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr_le1 with hr0 | hr1
      · apply hr_spec
        rw [hr0, pow_zero]
        exact ⟨v, rfl⟩
      · apply hr_spec
        rw [hr1]
        exact hv_range1
    let k_idx : ℕ := r - 1
    have hk_ge1 : 1 ≤ k_idx := by omega
    have hk_lt : k_idx < r := by omega
    have hv_mem_k : v ∈ LinearMap.range (E ^ k_idx) := by
      by_contra hnot
      exact Nat.find_min hex_r hk_lt hnot
    have hv_not_k1 : v ∉ LinearMap.range (E ^ (k_idx + 1)) := by
      have : k_idx + 1 = r := by omega
      rwa [this]
    obtain ⟨u, hu⟩ := hv_mem_k
    -- Pick a dual functional φ vanishing on range (E ^ (k_idx + 1)) with φ v = 1
    obtain ⟨φ, hφ_ker, hφ_v⟩ :
        ∃ φ : Module.Dual k L, (∀ y ∈ LinearMap.range (E ^ (k_idx + 1)), φ y = 0) ∧ φ v = 1 := by
      let P := LinearMap.range (E ^ (k_idx + 1))
      have hq_ne : Submodule.mkQ P v ≠ 0 := by
        intro hq0
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq0
        exact hv_not_k1 hq0
      let bq := Module.Basis.ofVectorSpace k (L ⧸ P)
      have hne_rep : bq.repr (Submodule.mkQ P v) ≠ 0 :=
        fun h => hq_ne (bq.repr.injective (by rw [h, map_zero]))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne_rep
      let ψ : Module.Dual k (L ⧸ P) := (bq.repr (Submodule.mkQ P v) i)⁻¹ • bq.coord i
      refine ⟨ψ.comp (Submodule.mkQ P), ?_, ?_⟩
      · intro y hy
        simp only [LinearMap.comp_apply, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero P).mpr hy, map_zero]
      · dsimp [ψ]
        rw [Basis.coord_apply, ← Submodule.mkQ_apply P v, inv_mul_cancel₀ hi]
    -- Compute S = ∑ j ∈ range (k_idx + 1), φ ((E ^ (k_idx - j)) (H ((E ^ j) u))) in two ways
    let S : k := ∑ j ∈ Finset.range (k_idx + 1), φ ((E ^ (k_idx - j)) (H ((E ^ j) u)))
    have hS_zero : S = 0 := by
      let a : ℕ → k := fun j => φ ((E ^ (k_idx + 1 - j)) (Y ((E ^ j) u)))
      have hterm : ∀ j ∈ Finset.range (k_idx + 1),
          φ ((E ^ (k_idx - j)) (H ((E ^ j) u))) = a j - a (j + 1) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have h1 : H ((E ^ j) u) = E (Y ((E ^ j) u)) - Y (E ((E ^ j) u)) := by
          have := congr_arg (fun (f : End k L) => f ((E ^ j) u)) hH_eq
          simpa [mul_apply_eq_comp] using this
        have hpow1 : (E ^ (k_idx - j)) (E (Y ((E ^ j) u))) = (E ^ (k_idx + 1 - j)) (Y ((E ^ j) u)) := by
          have hexp : k_idx + 1 - j = (k_idx - j) + 1 := by omega
          rw [hexp, pow_succ, mul_apply_eq_comp]
        have hpow2 : (E ^ (k_idx - j)) (Y (E ((E ^ j) u))) = (E ^ (k_idx + 1 - (j + 1))) (Y ((E ^ (j + 1)) u)) := by
          have hexp : k_idx + 1 - (j + 1) = k_idx - j := by omega
          rw [hexp, pow_succ', mul_apply_eq_comp]
        rw [h1, map_sub, hpow1, hpow2, map_sub]
      calc S
        _ = ∑ j ∈ Finset.range (k_idx + 1), (a j - a (j + 1)) :=
            Finset.sum_congr rfl hterm
        _ = a 0 - a (k_idx + 1) := Finset.sum_range_sub' a (k_idx + 1)
        _ = 0 := by
            have ha0 : a 0 = 0 := by
              dsimp [a]
              exact hφ_ker _ ⟨Y ((E ^ 0) u), rfl⟩
            have ha1 : a (k_idx + 1) = 0 := by
              dsimp [a]
              have hexp : (E ^ (k_idx + 1)) u = 0 := by
                rw [pow_succ', mul_apply_eq_comp, hu, hEv]
              rw [hexp, map_zero, map_zero, map_zero]
            rw [ha0, ha1, sub_zero]
    have hE_pow_H : ∀ m : ℕ, E ^ m * H = (H - (2 * m : k) • (1 : End k L)) * E ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        calc E ^ (m + 1) * H
          _ = E * (E ^ m * H) := by rw [pow_succ', mul_assoc]
          _ = E * ((H - (2 * m : k) • 1) * E ^ m) := by rw [ih]
          _ = (E * H) * E ^ m - (2 * m : k) • (E * E ^ m) := by
              simp only [sub_mul, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_assoc]
          _ = (H * E - (2 : k) • E) * E ^ m - (2 * m : k) • (E * E ^ m) := by
              have hEH : E * H = H * E - (2 : k) • E := by
                rw [← hHE_eq]
                abel
              rw [hEH]
          _ = (H - (2 * (m + 1 : ℕ) : k) • 1) * E ^ (m + 1) := by
              simp only [sub_mul, smul_mul_assoc, pow_succ', mul_assoc, Nat.cast_add,
                Nat.cast_one, mul_add, mul_one, add_smul]
              rw [add_mul, smul_mul_assoc, smul_mul_assoc]
              simp only [one_mul]
              abel
    have hS_val : S = -((2 * (k_idx + 1) + ∑ j ∈ Finset.range (k_idx + 1), 2 * (k_idx - j) : ℕ) : k) := by
      have hterm2 : ∀ j ∈ Finset.range (k_idx + 1),
          φ ((E ^ (k_idx - j)) (H ((E ^ j) u))) = -((2 + 2 * (k_idx - j) : ℕ) : k) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hcomm_j : (E ^ (k_idx - j)) (H ((E ^ j) u)) =
            (H - (2 * (k_idx - j : ℕ) : k) • (1 : End k L)) ((E ^ (k_idx - j)) ((E ^ j) u)) := by
          have := congr_arg (fun (f : End k L) => f ((E ^ j) u)) (hE_pow_H (k_idx - j))
          simpa [mul_apply_eq_comp] using this
        have hpow_add : (E ^ (k_idx - j)) ((E ^ j) u) = v := by
          rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hj), hu]
        rw [hcomm_j, hpow_add, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          hv_eig, map_sub, map_smul, map_smul, hφ_v, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
        push_cast
        ring
      calc S
        _ = ∑ j ∈ Finset.range (k_idx + 1), -((2 + 2 * (k_idx - j) : ℕ) : k) :=
            Finset.sum_congr rfl hterm2
        _ = - ∑ j ∈ Finset.range (k_idx + 1), ((2 + 2 * (k_idx - j) : ℕ) : k) :=
            Finset.sum_neg_distrib (f := fun j => ((2 + 2 * (k_idx - j) : ℕ) : k))
        _ = -((∑ j ∈ Finset.range (k_idx + 1), (2 + 2 * (k_idx - j)) : ℕ) : k) := by
            push_cast; rfl
        _ = -((2 * (k_idx + 1) + ∑ j ∈ Finset.range (k_idx + 1), 2 * (k_idx - j) : ℕ) : k) := by
            congr 2
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    rw [hS_val, neg_eq_zero, Nat.cast_eq_zero] at hS_zero
    omega
  have hT_surj : Function.Surjective T := LinearMap.surjective_of_injective hT_inj
  obtain ⟨⟨z, hz_ker⟩, hzT⟩ := hT_surj ⟨H y₀ + (2 : k) • y₀, hy₀_mem⟩
  let f : L := y₀ - z
  refine ⟨h, f, ?_⟩
  have hne_h : h ≠ 0 := by
    intro h0
    have h1 : ⁅h, e⁆ = 0 := by rw [h0, zero_lie]
    rw [hhe] at h1
    have h2 : (2 : k) • e = 0 := by simpa [two_smul] using h1
    rcases smul_eq_zero.mp h2 with h20 | he0
    · exact two_ne_zero h20
    · exact he_ne he0
  refine ⟨hne_h, ?_, hhe, ?_⟩
  · have hEz : ⁅e, z⁆ = 0 := by simpa [E] using LinearMap.mem_ker.mp hz_ker
    change ⁅e, y₀ - z⁆ = h
    rw [lie_sub, hEz, sub_zero]
  · have hTz : H z + (2 : k) • z = H y₀ + (2 : k) • y₀ := by
      have := congr_arg Subtype.val hzT
      simpa [T, T_full, LinearMap.restrict_apply] using this
    have hf_eq : H (y₀ - z) + (2 : k) • (y₀ - z) = 0 := by
      rw [map_sub, smul_sub]
      rw [sub_add_sub_comm, hTz, sub_self]
    have hf_eq' : ⁅h, f⁆ + (2 : k) • f = 0 := by simpa [H, f] using hf_eq
    have hf_neg : ⁅h, f⁆ = -((2 : k) • f) := eq_neg_of_add_eq_zero_left hf_eq'
    simpa [two_smul] using hf_neg

/-- **Jacobson-Morozov Theorem** for finite-dimensional semisimple Lie algebras over a field
of characteristic zero. -/
theorem exists_isSl2Triple_of_isSemisimple {k L : Type*} [Field k] [CharZero k]
    [LieRing L] [LieAlgebra k L] [Module.Finite k L] [LieAlgebra.IsSemisimple k L]
    {e : L} (he_ne : e ≠ 0) (he_nil : IsNilpotent (LieAlgebra.ad k L e)) :
    ∃ h f : L, IsSl2Triple h e f :=
  exists_isSl2Triple_of_isNilpotent he_ne he_nil

end JacobsonMorozovTheorem

end JacobsonMorozov
