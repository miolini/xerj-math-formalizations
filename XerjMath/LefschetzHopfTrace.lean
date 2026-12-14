module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace LefschetzHopfTrace

section TraceAdditivity

variable {K : Type*} [Field K]

/-- For an `f`-invariant submodule `S ≤ V` of a finite-dimensional `K`-vector space `V`,
the trace of `f` equals the trace of `f|_S` plus the trace of the induced map on `V ⧸ S`. -/
lemma trace_eq_trace_restrict_add_trace_mapQ {V : Type*} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : V →ₗ[K] V) (S : Submodule K V)
    (hS : ∀ x ∈ S, f x ∈ S) :
    LinearMap.trace K V f =
      LinearMap.trace K S (f.restrict hS) +
        LinearMap.trace K (V ⧸ S) (S.mapQ S f hS) := by
  classical
  let bS := Module.Basis.ofVectorSpace K S
  let bQ := Module.Basis.ofVectorSpace K (V ⧸ S)
  let ι₁ := Module.Basis.ofVectorSpaceIndex K S
  let ι₂ := Module.Basis.ofVectorSpaceIndex K (V ⧸ S)
  let _inst1 : Fintype ι₁ := inferInstance
  let _inst2 : Fintype ι₂ := inferInstance
  have hsurj : ∀ j : ι₂, ∃ v : V, S.mkQ v = bQ j :=
    fun j => Submodule.Quotient.mk_surjective S (bQ j)
  choose v hv using hsurj
  let vecs : ι₁ ⊕ ι₂ → V := Sum.elim (fun i => (bS i : V)) v
  have hli : LinearIndependent K vecs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hQ : (∑ j : ι₂, c (Sum.inr j) • bQ j) = 0 := by
      have hmk := congr_arg S.mkQ hc
      simp only [map_sum, map_smul, map_zero, Fintype.sum_sum_type, map_add] at hmk
      have hzero1 : (∑ i : ι₁, c (Sum.inl i) • S.mkQ (vecs (Sum.inl i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [vecs, Sum.elim_inl, Submodule.mkQ_apply,
          (Submodule.Quotient.mk_eq_zero S).mpr (bS i).2, smul_zero]
      rw [hzero1, zero_add] at hmk
      simpa [vecs, hv] using hmk
    have hc2 : ∀ j : ι₂, c (Sum.inr j) = 0 :=
      fun j => (Fintype.linearIndependent_iff.mp bQ.linearIndependent) (fun j => c (Sum.inr j)) hQ j
    have hS_eq : (∑ i : ι₁, c (Sum.inl i) • bS i) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      rw [Fintype.sum_sum_type] at hc
      have hzero2 : (∑ j : ι₂, c (Sum.inr j) • vecs (Sum.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => by simp [hc2 j]
      rw [hzero2, add_zero] at hc
      simpa [vecs] using hc
    have hc1 : ∀ i : ι₁, c (Sum.inl i) = 0 :=
      (Fintype.linearIndependent_iff.mp bS.linearIndependent) (fun i => c (Sum.inl i)) hS_eq
    intro x
    cases x with
    | inl i => exact hc1 i
    | inr j => exact hc2 j
  have hsp : ⊤ ≤ Submodule.span K (Set.range vecs) := by
    intro x _
    have hQx : S.mkQ x ∈ Submodule.span K (Set.range bQ) := bQ.mem_span (S.mkQ x)
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hQx
    rcases hQx with ⟨c₂, hc₂⟩
    have hdiff : x - ∑ j ∈ c₂.support, c₂ j • v j ∈ S := by
      have hmk : S.mkQ (x - ∑ j ∈ c₂.support, c₂ j • v j) = 0 := by
        rw [map_sub, map_sum]
        have hsum : (∑ j ∈ c₂.support, S.mkQ (c₂ j • v j)) = S.mkQ x := by
          simp_rw [map_smul, hv]
          exact hc₂
        rw [hsum, sub_self]
      exact (Submodule.Quotient.mk_eq_zero S).mp hmk
    have hS_span : (⟨x - ∑ j ∈ c₂.support, c₂ j • v j, hdiff⟩ : S) ∈
        Submodule.span K (Set.range bS) := bS.mem_span _
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hS_span
    rcases hS_span with ⟨c₁, hc₁⟩
    have h1 : (∑ i ∈ c₁.support, c₁ i • vecs (Sum.inl i)) ∈ Submodule.span K (Set.range vecs) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have h2 : (∑ j ∈ c₂.support, c₂ j • vecs (Sum.inr j)) ∈ Submodule.span K (Set.range vecs) :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    have hcomb : x = (∑ i ∈ c₁.support, c₁ i • vecs (Sum.inl i)) +
        (∑ j ∈ c₂.support, c₂ j • vecs (Sum.inr j)) := by
      have hcoe := congr_arg Subtype.val hc₁
      simp only [Finsupp.sum, Submodule.coe_sum, SetLike.val_smul] at hcoe
      dsimp only [vecs]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [hcoe]
      abel
    rw [hcomb]
    exact Submodule.add_mem _ h1 h2
  let b : Module.Basis (ι₁ ⊕ ι₂) K V := Module.Basis.mk hli hsp
  have hb_inl : ∀ i, b (Sum.inl i) = (bS i : V) := fun i => by simp [b, vecs]
  have hb_inr : ∀ j, b (Sum.inr j) = v j := fun j => by simp [b, vecs]
  rw [LinearMap.trace_eq_matrix_trace K b f,
    LinearMap.trace_eq_matrix_trace K bS (f.restrict hS),
    LinearMap.trace_eq_matrix_trace K bQ (S.mapQ S f hS)]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hrepr : ∀ x : S, (b.repr (x : V)) (Sum.inl i) = bS.repr x i := by
      intro x
      have hx := bS.sum_repr x
      have hcoe := congr_arg Subtype.val hx
      simp only [Submodule.coe_sum, SetLike.val_smul] at hcoe
      have hcoe' : (x : V) = ∑ k : ι₁, bS.repr x k • b (Sum.inl k) := by
        simpa [hb_inl] using hcoe.symm
      conv_lhs => rw [hcoe']
      rw [map_sum]
      simp_rw [map_smul, b.repr_self]
      have hsum_f : ∀ (s : Finset ι₁) (g : ι₁ → (ι₁ ⊕ ι₂) →₀ K) (z : ι₁ ⊕ ι₂),
          (∑ c ∈ s, g c) z = ∑ c ∈ s, g c z := fun s g z => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hsum_f]
      simp [Finsupp.single_apply]
    simp only [LinearMap.toMatrix_apply, hb_inl]
    exact hrepr ((f.restrict hS) (bS i))
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hrepr : ∀ y : V, (b.repr y) (Sum.inr j) = bQ.repr (S.mkQ y) j := by
      intro y
      have hy := (b.sum_equivFun y).symm
      have hmk := congr_arg S.mkQ hy
      simp only [Fintype.sum_sum_type, map_add, map_sum, map_smul] at hmk
      have hzero : (∑ i : ι₁, b.equivFun y (Sum.inl i) • S.mkQ (b (Sum.inl i))) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hb_inl, (Submodule.Quotient.mk_eq_zero S).mpr (bS i).2]
      rw [hzero, zero_add] at hmk
      have hmk' : S.mkQ y = ∑ k : ι₂, b.equivFun y (Sum.inr k) • bQ k := by
        simpa [hb_inr, hv] using hmk
      conv_rhs => rw [hmk']
      rw [map_sum]
      simp_rw [map_smul, bQ.repr_self]
      have hsum_f : ∀ (s : Finset ι₂) (g : ι₂ → ι₂ →₀ K) (z : ι₂),
          (∑ c ∈ s, g c) z = ∑ c ∈ s, g c z := fun s g z => by
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hsum_f]
      simp [Module.Basis.equivFun_apply, Finsupp.single_apply]
    simp only [LinearMap.toMatrix_apply, hb_inr]
    rw [hrepr (f (v j))]
    congr 1
    rw [← hv j]
    rfl

/-- Trace additivity for a short exact sequence `0 → U →[i] V →[p] W → 0`
with commuting endomorphisms `fU, fV, fW`. -/
lemma trace_add_of_ses {U V W : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (i : U →ₗ[K] V) (p : V →ₗ[K] W)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : LinearMap.range i = LinearMap.ker p)
    (fU : U →ₗ[K] U) (fV : V →ₗ[K] V) (fW : W →ₗ[K] W)
    (hcomm1 : fV ∘ₗ i = i ∘ₗ fU) (hcomm2 : p ∘ₗ fV = fW ∘ₗ p) :
    LinearMap.trace K V fV = LinearMap.trace K U fU + LinearMap.trace K W fW := by
  let S := LinearMap.ker p
  have hS : ∀ x ∈ S, fV x ∈ S := by
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    have := congr_fun (congr_arg DFunLike.coe hcomm2) x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero]
  rw [trace_eq_trace_restrict_add_trace_mapQ fV S hS]
  let e1 : U ≃ₗ[K] S := (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ hex)
  have hconj1 : fV.restrict hS = e1.conj fU := by
    ext ⟨x, hx⟩
    have hx' : x ∈ LinearMap.range i := hex ▸ hx
    rcases hx' with ⟨u, rfl⟩
    have h1 : e1 u = ⟨i u, hx⟩ := by ext; simp [e1]
    have he1_symm : e1.symm ⟨i u, hx⟩ = u := by rw [← h1, LinearEquiv.symm_apply_apply]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.restrict_apply, he1_symm]
    have hc := congr_fun (congr_arg DFunLike.coe hcomm1) u
    have h1' : (e1 (fU u) : V) = i (fU u) := by simp [e1]
    rw [h1']
    simpa [LinearMap.comp_apply] using hc
  let e2 : (V ⧸ S) ≃ₗ[K] W := p.quotKerEquivOfSurjective hp
  have hconj2 : fW = e2.conj (S.mapQ S fV hS) := by
    ext w
    rcases hp w with ⟨v, rfl⟩
    have he2 : e2 (S.mkQ v) = p v := rfl
    have he2_symm : e2.symm (p v) = S.mkQ v := by rw [← he2, LinearEquiv.symm_apply_apply]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, he2_symm]
    have he2' : e2 (S.mapQ S fV hS (S.mkQ v)) = p (fV v) := rfl
    rw [he2']
    have hc := congr_fun (congr_arg DFunLike.coe hcomm2) v
    simpa [LinearMap.comp_apply] using hc.symm
  rw [hconj1, LinearMap.trace_conj', ← LinearMap.trace_conj' (S.mapQ S fV hS) e2, ← hconj2]

end TraceAdditivity

section ChainComplex

/-- A bounded chain complex of finite-dimensional `K`-vector spaces, supported in degrees `0..N`. -/
structure BoundedChainComplex (K : Type*) [Field K] (N : ℕ) where
  C : ℕ → Type*
  [addCommGroup : ∀ k, AddCommGroup (C k)]
  [module : ∀ k, Module K (C k)]
  [finiteDimensional : ∀ k, FiniteDimensional K (C k)]
  d : ∀ k : ℕ, C (k + 1) →ₗ[K] C k
  d_comp_d : ∀ k : ℕ, d k ∘ₗ d (k + 1) = 0
  bounded : ∀ k > N, Subsingleton (C k)

attribute [instance] BoundedChainComplex.addCommGroup BoundedChainComplex.module
  BoundedChainComplex.finiteDimensional

/-- A chain map `f : C → C` on a bounded chain complex. -/
structure ChainMap {K : Type*} [Field K] {N : ℕ} (X : BoundedChainComplex K N) where
  f : ∀ k : ℕ, X.C k →ₗ[K] X.C k
  comm : ∀ k : ℕ, f k ∘ₗ X.d k = X.d k ∘ₗ f (k + 1)

namespace BoundedChainComplex

variable {K : Type*} [Field K] {N : ℕ} (X : BoundedChainComplex K N)

/-- The `k`-cycles `Z_k(X)` as a submodule of `C_k`. -/
def cycles : ∀ k : ℕ, Submodule K (X.C k)
  | 0 => ⊤
  | k + 1 => LinearMap.ker (X.d k)

/-- The `k`-boundaries `B_k(X)` as a submodule of `C_k`. -/
def boundaries (k : ℕ) : Submodule K (X.C k) :=
  LinearMap.range (X.d k)

lemma boundaries_le_cycles (k : ℕ) : X.boundaries k ≤ X.cycles k := by
  cases k with
  | zero => exact le_top
  | succ k =>
    intro x hx
    rcases hx with ⟨y, rfl⟩
    rw [cycles, LinearMap.mem_ker]
    have h := congr_fun (congr_arg DFunLike.coe (X.d_comp_d k)) y
    simpa [LinearMap.comp_apply] using h

/-- `B_k(X)` viewed as a submodule of `Z_k(X)`. -/
def boundariesInCycles (k : ℕ) : Submodule K (X.cycles k) :=
  (X.boundaries k).comap (X.cycles k).subtype

/-- The `k`-th homology `H_k(X) = Z_k(X) ⧸ B_k(X)`. -/
abbrev Homology (k : ℕ) : Type _ :=
  X.cycles k ⧸ X.boundariesInCycles k

end BoundedChainComplex

section InducedMaps

variable {K : Type*} [Field K] {N : ℕ} {X : BoundedChainComplex K N}

lemma cycles_invariant (g : ChainMap X) (k : ℕ) :
    ∀ x ∈ X.cycles k, g.f k x ∈ X.cycles k := by
  cases k with
  | zero => intro _ _; trivial
  | succ k =>
    intro x hx
    rw [BoundedChainComplex.cycles, LinearMap.mem_ker] at hx ⊢
    have hc := congr_fun (congr_arg DFunLike.coe (g.comm k)) x
    simp only [LinearMap.comp_apply] at hc
    rw [← hc, hx, map_zero]

lemma boundaries_invariant (g : ChainMap X) (k : ℕ) :
    ∀ x ∈ X.boundaries k, g.f k x ∈ X.boundaries k := by
  intro x hx
  rcases hx with ⟨y, rfl⟩
  have hc := congr_fun (congr_arg DFunLike.coe (g.comm k)) y
  simp only [LinearMap.comp_apply] at hc
  exact ⟨g.f (k + 1) y, hc.symm⟩

/-- Induced endomorphism on `k`-cycles `Z_k(X)`. -/
def inducedZ (g : ChainMap X) (k : ℕ) : X.cycles k →ₗ[K] X.cycles k :=
  (g.f k).restrict (cycles_invariant g k)

/-- Induced endomorphism on `k`-boundaries `B_k(X)`. -/
def inducedB (g : ChainMap X) (k : ℕ) : X.boundaries k →ₗ[K] X.boundaries k :=
  (g.f k).restrict (boundaries_invariant g k)

lemma boundariesInCycles_invariant (g : ChainMap X) (k : ℕ) :
    ∀ x ∈ X.boundariesInCycles k, inducedZ g k x ∈ X.boundariesInCycles k := by
  intro x hx
  change g.f k (x : X.C k) ∈ X.boundaries k
  exact boundaries_invariant g k x hx

/-- Induced endomorphism `H_k(g)` on `k`-th homology `H_k(X)`. -/
def inducedH (g : ChainMap X) (k : ℕ) : X.Homology k →ₗ[K] X.Homology k :=
  (X.boundariesInCycles k).mapQ (X.boundariesInCycles k) (inducedZ g k)
    (boundariesInCycles_invariant g k)

private lemma trace_cycles_eq (g : ChainMap X) (k : ℕ) :
    LinearMap.trace K (X.cycles k) (inducedZ g k) =
      LinearMap.trace K (X.boundaries k) (inducedB g k) +
        LinearMap.trace K (X.Homology k) (inducedH g k) := by
  let incl : X.boundaries k →ₗ[K] X.cycles k :=
    Submodule.inclusion (X.boundaries_le_cycles k)
  let mkq : X.cycles k →ₗ[K] X.Homology k := (X.boundariesInCycles k).mkQ
  have hi : Function.Injective incl := Submodule.inclusion_injective _
  have hp : Function.Surjective mkq := Submodule.mkQ_surjective _
  have hex : LinearMap.range incl = LinearMap.ker mkq := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    change (∃ y : X.boundaries k, incl y = ⟨x, hx⟩) ↔
      (X.boundariesInCycles k).mkQ ⟨x, hx⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨⟨y, hy⟩, heq⟩
      have hxy : y = x := congr_arg Subtype.val heq
      change x ∈ X.boundaries k
      rwa [← hxy]
    · intro hxB
      exact ⟨⟨x, hxB⟩, rfl⟩
  have hcomm1 : inducedZ g k ∘ₗ incl = incl ∘ₗ inducedB g k := by
    ext ⟨x, hx⟩; rfl
  have hcomm2 : mkq ∘ₗ inducedZ g k = inducedH g k ∘ₗ mkq := by
    ext ⟨x, hx⟩; rfl
  exact trace_add_of_ses incl mkq hi hp hex (inducedB g k) (inducedZ g k) (inducedH g k)
    hcomm1 hcomm2

private lemma trace_succ_eq (g : ChainMap X) (k : ℕ) :
    LinearMap.trace K (X.C (k + 1)) (g.f (k + 1)) =
      LinearMap.trace K (X.cycles (k + 1)) (inducedZ g (k + 1)) +
        LinearMap.trace K (X.boundaries k) (inducedB g k) := by
  let incl : X.cycles (k + 1) →ₗ[K] X.C (k + 1) := (X.cycles (k + 1)).subtype
  let d_res : X.C (k + 1) →ₗ[K] X.boundaries k := (X.d k).rangeRestrict
  have hi : Function.Injective incl := Submodule.subtype_injective _
  have hp : Function.Surjective d_res := (X.d k).surjective_rangeRestrict
  have hex : LinearMap.range incl = LinearMap.ker d_res := by
    rw [Submodule.range_subtype]
    exact (LinearMap.ker_rangeRestrict (X.d k)).symm
  have hcomm1 : g.f (k + 1) ∘ₗ incl = incl ∘ₗ inducedZ g (k + 1) := by
    ext ⟨x, hx⟩; rfl
  have hcomm2 : d_res ∘ₗ g.f (k + 1) = inducedB g k ∘ₗ d_res := by
    ext x
    have hc := congr_fun (congr_arg DFunLike.coe (g.comm k)) x
    simp only [LinearMap.comp_apply] at hc
    exact hc.symm
  exact trace_add_of_ses incl d_res hi hp hex (inducedZ g (k + 1)) (g.f (k + 1)) (inducedB g k)
    hcomm1 hcomm2

private lemma trace_zero_eq (g : ChainMap X) :
    LinearMap.trace K (X.C 0) (g.f 0) =
      LinearMap.trace K (X.cycles 0) (inducedZ g 0) := by
  let e : X.cycles 0 ≃ₗ[K] X.C 0 := LinearEquiv.ofTop (X.cycles 0) rfl
  have hconj : g.f 0 = e.conj (inducedZ g 0) := by
    ext x; rfl
  rw [hconj, LinearMap.trace_conj']

private lemma trace_boundaries_top_eq_zero (g : ChainMap X) :
    LinearMap.trace K (X.boundaries N) (inducedB g N) = 0 := by
  have hsub : Subsingleton (X.C (N + 1)) := X.bounded (N + 1) (Nat.lt_succ_self N)
  have hbot : X.boundaries N = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨y, rfl⟩
    rw [@Subsingleton.elim _ hsub y 0, map_zero]
    exact Submodule.zero_mem _
  have hsubB : Subsingleton (X.boundaries N) := by
    refine ⟨fun a b => Subtype.ext ?_⟩
    have ha : (a : X.C N) = 0 := by rw [← Submodule.mem_bot K, ← hbot]; exact a.2
    have hb : (b : X.C N) = 0 := by rw [← Submodule.mem_bot K, ← hbot]; exact b.2
    rw [ha, hb]
  have hzero : inducedB g N = 0 :=
    LinearMap.ext fun a => @Subsingleton.elim _ hsubB _ _
  rw [hzero, map_zero]

/-- **Hopf trace formula**: For any chain map `g` on a bounded finite-dimensional chain
complex `X`, the alternating sum of the traces of `g` on the chain groups equals the
alternating sum of the traces on homology. -/
theorem hopf_trace_formula (g : ChainMap X) :
    ∑ k ∈ Finset.range (N + 1), (-1 : K) ^ k * LinearMap.trace K (X.C k) (g.f k) =
      ∑ k ∈ Finset.range (N + 1), (-1 : K) ^ k * LinearMap.trace K (X.Homology k) (inducedH g k) := by
  have hrec : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * LinearMap.trace K (X.C k) (g.f k) =
        ∑ k ∈ Finset.range (m + 1), (-1 : K) ^ k * LinearMap.trace K (X.Homology k) (inducedH g k) +
          (-1 : K) ^ m * LinearMap.trace K (X.boundaries m) (inducedB g m) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, trace_zero_eq,
        trace_cycles_eq]
      ring
    | succ m ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ih, trace_succ_eq, trace_cycles_eq]
      have hpow : (-1 : K) ^ (m + 1) = -((-1 : K) ^ m) := by ring
      rw [hpow]
      ring
  have hN := hrec N
  rw [trace_boundaries_top_eq_zero, mul_zero, add_zero] at hN
  exact hN

/-- **Euler-Poincaré formula**: For any bounded finite-dimensional chain complex `X`,
the alternating sum of chain dimensions equals the alternating sum of Betti numbers. -/
theorem euler_poincare :
    ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (X.C k) : ℤ) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℤ) ^ k * (Module.finrank K (X.Homology k) : ℤ) := by
  have hZ : ∀ k, Module.finrank K (X.cycles k) =
      Module.finrank K (X.boundaries k) + Module.finrank K (X.Homology k) := by
    intro k
    have hq := Submodule.finrank_quotient_add_finrank (X.boundariesInCycles k)
    change Module.finrank K (X.Homology k) + Module.finrank K (X.boundariesInCycles k) =
      Module.finrank K (X.cycles k) at hq
    have he : Module.finrank K (X.boundariesInCycles k) = Module.finrank K (X.boundaries k) := by
      let incl : X.boundaries k →ₗ[K] X.cycles k :=
        Submodule.inclusion (X.boundaries_le_cycles k)
      have e : X.boundaries k ≃ₗ[K] X.boundariesInCycles k :=
        (LinearEquiv.ofInjective incl (Submodule.inclusion_injective _)).trans
          (LinearEquiv.ofEq _ _ (by
            ext ⟨x, hx⟩
            simp only [LinearMap.mem_range, incl, BoundedChainComplex.boundariesInCycles,
              Submodule.mem_comap, Submodule.coe_subtype]
            constructor
            · rintro ⟨⟨y, hy⟩, heq⟩
              have hxy : y = x := congr_arg Subtype.val heq
              rw [← hxy]
              exact hy
            · intro hxB
              exact ⟨⟨x, hxB⟩, rfl⟩))
      exact e.finrank_eq.symm
    omega
  have hS : ∀ k, Module.finrank K (X.C (k + 1)) =
      Module.finrank K (X.cycles (k + 1)) + Module.finrank K (X.boundaries k) := by
    intro k
    have hr := LinearMap.finrank_range_add_finrank_ker (X.d k)
    change Module.finrank K (X.boundaries k) + Module.finrank K (X.cycles (k + 1)) =
      Module.finrank K (X.C (k + 1)) at hr
    omega
  have h0 : Module.finrank K (X.C 0) = Module.finrank K (X.cycles 0) :=
    (LinearEquiv.ofTop (X.cycles 0) rfl).finrank_eq.symm
  have hN_B : Module.finrank K (X.boundaries N) = 0 := by
    have hsub : Subsingleton (X.C (N + 1)) := X.bounded (N + 1) (Nat.lt_succ_self N)
    have hbot : X.boundaries N = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨y, rfl⟩
      rw [@Subsingleton.elim _ hsub y 0, map_zero]
      exact Submodule.zero_mem _
    rw [hbot, finrank_bot]
  have hrec : ∀ m : ℕ,
      ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Module.finrank K (X.C k) : ℤ) =
        ∑ k ∈ Finset.range (m + 1), (-1 : ℤ) ^ k * (Module.finrank K (X.Homology k) : ℤ) +
          (-1 : ℤ) ^ m * (Module.finrank K (X.boundaries m) : ℤ) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, h0, hZ 0, Nat.cast_add]
      ring
    | succ m ih =>
      conv_lhs => rw [Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [ih, hS m, hZ (m + 1), Nat.cast_add, Nat.cast_add]
      have hpow : (-1 : ℤ) ^ (m + 1) = -((-1 : ℤ) ^ m) := by ring
      rw [hpow]
      ring
  have hN := hrec N
  rw [hN_B, Nat.cast_zero, mul_zero, add_zero] at hN
  exact hN

/-- **Simplicial Lefschetz fixed-point theorem**: Suppose each chain group `C_k` has a
finite basis `b k` indexed by `ι k` (the `k`-simplices), and a chain map `g` acts on
basis simplices by a simplicial/cellular map `φ k : ι k → Option (ι k)` (mapping `s` to
`b k t` if `φ k s = some t`, or `0` if `none`). If the Lefschetz number
`Λ(g) = ∑ k, (-1)^k Tr(H_k(g))` is nonzero, then `φ` fixes at least one simplex. -/
theorem simplicial_lefschetz_fixed_point (g : ChainMap X)
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] [∀ k, DecidableEq (ι k)]
    (b : ∀ k, Module.Basis (ι k) K (X.C k))
    (φ : ∀ k, ι k → Option (ι k))
    (hact : ∀ k (s : ι k), g.f k (b k s) = match φ k s with | none => 0 | some t => b k t)
    (hΛ : ∑ k ∈ Finset.range (N + 1),
      (-1 : K) ^ k * LinearMap.trace K (X.Homology k) (inducedH g k) ≠ 0) :
    ∃ k ∈ Finset.range (N + 1), ∃ s : ι k, φ k s = some s := by
  by_contra hnofix
  push Not at hnofix
  have htr : ∀ k ∈ Finset.range (N + 1), LinearMap.trace K (X.C k) (g.f k) = 0 := by
    intro k hk
    rw [LinearMap.trace_eq_matrix_trace K (b k) (g.f k)]
    simp only [Matrix.trace, Matrix.diag]
    refine Finset.sum_eq_zero fun s _ => ?_
    simp only [LinearMap.toMatrix_apply, hact k s]
    cases hφ : φ k s with
    | none => simp
    | some t =>
      have hne : t ≠ s := fun h => hnofix k hk s (h ▸ hφ)
      simp [hne]
  have hsum0 : ∑ k ∈ Finset.range (N + 1),
      (-1 : K) ^ k * LinearMap.trace K (X.C k) (g.f k) = 0 :=
    Finset.sum_eq_zero fun k hk => by rw [htr k hk, mul_zero]
  rw [hopf_trace_formula g] at hsum0
  exact hΛ hsum0

end InducedMaps

end ChainComplex

end LefschetzHopfTrace
