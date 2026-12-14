module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.FieldTheory.Fixed

/-!
# The Jacobson-Bourbaki Theorem

For a field `L` and a finite-dimensional left `L`-subspace `A` of `AddMonoidHom L L`
that is a subring containing the identity (hence all left multiplications `y ↦ c * y`),
we define the centralizer subfield `K = {x ∈ L | ∀ f ∈ A, ∀ y ∈ L, f (y * x) = f y * x}`
and prove the **Jacobson-Bourbaki theorem**:
1. `[L : K] = dim_L A` (in particular `L / K` is a finite field extension).
2. `A = End_K(L)`: every `K`-linear endomorphism of `L` is given by an element of `A`.
3. As a corollary, we deduce **Artin's lemma** for finite groups of automorphisms of `L`.
-/

public section

namespace JacobsonBourbaki

section MainTheorem

variable {L : Type*} [Field L]

/-- A finite-dimensional left `L`-subspace of `L →+ L` that is a subring
(contains `id` and is closed under composition). -/
structure JBSubring (L : Type*) [Field L] where
  carrier : Submodule L (L →+ L)
  id_mem : AddMonoidHom.id L ∈ carrier
  comp_mem : ∀ {f g}, f ∈ carrier → g ∈ carrier → f.comp g ∈ carrier
  finiteDim : FiniteDimensional L carrier

/-- The centralizer subfield `K` of `L` associated to `A : JBSubring L`:
elements `x ∈ L` such that every `f ∈ A` commutes with right multiplication by `x`. -/
def centralizerSubfield (A : JBSubring L) : Subfield L where
  carrier := {x : L | ∀ f ∈ A.carrier, ∀ y : L, f (y * x) = f y * x}
  mul_mem' {x₁ x₂} hx1 hx2 f hf y := by
    rw [← mul_assoc, hx2 f hf (y * x₁), hx1 f hf y, mul_assoc]
  one_mem' f _ y := by simp
  add_mem' {x₁ x₂} hx1 hx2 f hf y := by
    rw [mul_add, map_add, hx1 f hf y, hx2 f hf y, mul_add]
  zero_mem' f _ y := by simp
  neg_mem' {x} hx f hf y := by
    rw [mul_neg, map_neg, hx f hf y, mul_neg]
  inv_mem' {x} hx f hf y := by
    by_cases hx0 : x = 0
    · subst hx0; simp
    · apply mul_right_cancel₀ hx0
      rw [← hx f hf (y * x⁻¹), mul_assoc, inv_mul_cancel₀ hx0, mul_one, mul_assoc,
        inv_mul_cancel₀ hx0, mul_one]

lemma mem_centralizerSubfield_iff {A : JBSubring L} {x : L} :
    x ∈ centralizerSubfield A ↔ ∀ f ∈ A.carrier, ∀ y : L, f (y * x) = f y * x :=
  Iff.rfl

/-- Every `f ∈ A.carrier` induces a `(centralizerSubfield A)`-linear endomorphism of `L`. -/
def toEndK (A : JBSubring L) (f : A.carrier) :
    Module.End (centralizerSubfield A) L where
  toFun := f.1
  map_add' := f.1.map_add
  map_smul' c y := by
    change f.1 (c.1 * y) = c.1 * f.1 y
    rw [mul_comm c.1 y, c.2 f.1 f.2 y, mul_comm]

/-- The `L`-linear injection `Φ : A.carrier →ₗ[L] Module.End (centralizerSubfield A) L`. -/
def toEndKLinear (A : JBSubring L) :
    A.carrier →ₗ[L] Module.End (centralizerSubfield A) L where
  toFun := toEndK A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma toEndKLinear_injective (A : JBSubring L) :
    Function.Injective (toEndKLinear A) := by
  intro f g hfg
  ext x
  exact LinearMap.congr_fun hfg x

/-- Evaluation map `A.carrier →ₗ[L] (Fin m → L)` at `x : Fin m → L`. -/
private def evalFin (A : JBSubring L) {m : ℕ} (x : Fin m → L) :
    A.carrier →ₗ[L] (Fin m → L) where
  toFun f i := f.1 (x i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Key Jacobson-Bourbaki density lemma: for any `(centralizerSubfield A)`-linearly
independent tuple `x : Fin m → L`, the evaluation map `evalFin A x` is surjective. -/
private lemma evalFin_surjective (A : JBSubring L) :
    ∀ (m : ℕ) (x : Fin m → L),
      LinearIndependent (centralizerSubfield A) x →
      Function.Surjective (evalFin A x) := by
  intro m
  induction m with
  | zero =>
    intro x _ v
    exact ⟨0, funext (Fin.elim0 ·)⟩
  | succ k ih =>
    intro x hx
    let x' : Fin k → L := fun i => x i.castSucc
    have hx' : LinearIndependent (centralizerSubfield A) x' :=
      hx.comp Fin.castSucc (Fin.castSucc_injective k)
    have hsurj' : Function.Surjective (evalFin A x') := ih x' hx'
    let eLast : A.carrier →ₗ[L] L :=
      { toFun := fun f => f.1 (x (Fin.last k))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    by_cases hker : ∃ f : A.carrier, evalFin A x' f = 0 ∧ f.1 (x (Fin.last k)) ≠ 0
    · obtain ⟨f₀, hf0_ker, hf0_ne⟩ := hker
      intro v
      let v' : Fin k → L := fun i => v i.castSucc
      obtain ⟨g, hg⟩ := hsurj' v'
      let coeff : L := (v (Fin.last k) - g.1 (x (Fin.last k))) * (f₀.1 (x (Fin.last k)))⁻¹
      refine ⟨g + coeff • f₀, ?_⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [evalFin, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
          AddMonoidHom.add_apply, SetLike.val_smul, AddMonoidHom.smul_apply, smul_eq_mul, coeff]
        rw [mul_assoc, inv_mul_cancel₀ hf0_ne, mul_one, add_sub_cancel]
      · have hfj : f₀.1 (x j.castSucc) = 0 := congr_fun hf0_ker j
        have hgj : g.1 (x j.castSucc) = v j.castSucc := congr_fun hg j
        simp only [evalFin, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add,
          AddMonoidHom.add_apply, SetLike.val_smul, AddMonoidHom.smul_apply, smul_eq_mul,
          hfj, mul_zero, add_zero, hgj]
    · -- Contradiction: `ker (evalFin A x') ≤ ker eLast` implies `x (Fin.last k)` is a `K`-linear combination of `x'`
      push Not at hker
      have hker_le : LinearMap.ker (evalFin A x') ≤ LinearMap.ker eLast := by
        intro f hf
        exact hker f (LinearMap.mem_ker.mp hf)
      have hfactor : ∀ f₁ f₂ : A.carrier, evalFin A x' f₁ = evalFin A x' f₂ →
          f₁.1 (x (Fin.last k)) = f₂.1 (x (Fin.last k)) := by
        intro f₁ f₂ h12
        have hsub : f₁ - f₂ ∈ LinearMap.ker (evalFin A x') := by
          rw [LinearMap.mem_ker]
          ext i
          exact sub_eq_zero.mpr (congr_fun h12 i)
        have hsub' := LinearMap.mem_ker.mp (hker_le hsub)
        exact sub_eq_zero.mp hsub'
      -- Choose `h_basis j : A.carrier` mapping `x'` to `Pi.single j 1`
      have hbasis_ex : ∀ j : Fin k, ∃ h : A.carrier, evalFin A x' h = Pi.single j 1 :=
        fun j => hsurj' (Pi.single j 1)
      let c : Fin k → L := fun j => (Classical.choose (hbasis_ex j)).1 (x (Fin.last k))
      have hsum_apply : ∀ (s : Finset (Fin k)) (g : Fin k → A.carrier) (z : L),
          (∑ j ∈ s, g j).1 z = ∑ j ∈ s, (g j).1 z := by
        classical
        intro s g z
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ihs =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          change (g a + ∑ j ∈ s, g j).1 z = (g a).1 z + ∑ j ∈ s, (g j).1 z
          rw [Submodule.coe_add, AddMonoidHom.add_apply, ihs]
      have hc_eq : ∀ f : A.carrier, f.1 (x (Fin.last k)) = ∑ j : Fin k, f.1 (x' j) * c j := by
        intro f
        let f_sum : A.carrier := ∑ j : Fin k, f.1 (x' j) • Classical.choose (hbasis_ex j)
        have heval_eq : evalFin A x' f = evalFin A x' f_sum := by
          ext i
          change f.1 (x' i) = f_sum.1 (x' i)
          dsimp only [f_sum]
          rw [hsum_apply]
          have hchoose : ∀ j : Fin k,
              (Classical.choose (hbasis_ex j)).1 (x' i) = Pi.single (M := fun _ => L) j 1 i :=
            fun j => congr_fun (Classical.choose_spec (hbasis_ex j)) i
          simp [SetLike.val_smul, AddMonoidHom.smul_apply, smul_eq_mul, hchoose,
            Pi.single_apply]
        have hval := hfactor f f_sum heval_eq
        rw [hval]
        dsimp only [f_sum, c]
        rw [hsum_apply]
        rfl
      -- Show `c j ∈ centralizerSubfield A` for every `j : Fin k`
      have hc_mem : ∀ j : Fin k, c j ∈ centralizerSubfield A := by
        intro j f hf y
        have hy_ex : ∃ h : A.carrier, evalFin A x' h = Pi.single j y := hsurj' (Pi.single j y)
        obtain ⟨h, hh⟩ := hy_ex
        have hh_last : h.1 (x (Fin.last k)) = y * c j := by
          rw [hc_eq h]
          have hhi : ∀ i : Fin k, h.1 (x' i) = Pi.single (M := fun _ => L) j y i :=
            fun i => congr_fun hh i
          simp [hhi, Pi.single_apply]
        let fh : A.carrier := ⟨f.comp h.1, A.comp_mem hf h.2⟩
        have hfh_last : fh.1 (x (Fin.last k)) = f y * c j := by
          rw [hc_eq fh]
          have hfhi : ∀ i : Fin k, fh.1 (x' i) = if i = j then f y else 0 := by
            intro i
            change f (h.1 (x' i)) = _
            have hhi : h.1 (x' i) = Pi.single (M := fun _ => L) j y i := congr_fun hh i
            rw [hhi]
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
          simp [hfhi]
        have hfh_val : fh.1 (x (Fin.last k)) = f (h.1 (x (Fin.last k))) := rfl
        rw [← hh_last, ← hfh_val, hfh_last]
      -- Apply `hc_eq` to `id` to get `x (Fin.last k) = ∑ j, c j • x' j`, contradicting `hx`
      have hid : x (Fin.last k) = ∑ j : Fin k, (⟨c j, hc_mem j⟩ : centralizerSubfield A) • x' j := by
        have h0 := hc_eq ⟨AddMonoidHom.id L, A.id_mem⟩
        change x (Fin.last k) = ∑ j : Fin k, c j * x' j
        simpa [AddMonoidHom.id_apply, mul_comm] using h0
      exfalso
      let coeffK : Fin (k + 1) → centralizerSubfield A :=
        Fin.snoc (fun j => ⟨c j, hc_mem j⟩) (-1)
      have hzero : ∑ i : Fin (k + 1), coeffK i • x i = 0 := by
        rw [Fin.sum_univ_castSucc]
        simp only [coeffK, Fin.snoc_castSucc, Fin.snoc_last, neg_smul, one_smul]
        rw [← hid, add_neg_cancel]
      have hcoeff0 := Fintype.linearIndependent_iff.mp hx coeffK hzero (Fin.last k)
      simp only [coeffK, Fin.snoc_last, neg_eq_zero, one_ne_zero] at hcoeff0

/-- Finite-dimensionality and dimension bound `[L : K] ≤ dim_L A`. -/
theorem finite_over_centralizer (A : JBSubring L) :
    Module.Finite (centralizerSubfield A) L ∧
      Module.finrank (centralizerSubfield A) L ≤ Module.finrank L A.carrier := by
  have := A.finiteDim
  have hle : ∀ (m : ℕ) (x : Fin m → L), LinearIndependent (centralizerSubfield A) x →
      m ≤ Module.finrank L A.carrier := by
    intro m x hx
    have hsurj := evalFin_surjective A m x hx
    have hrank := LinearMap.finrank_le_finrank_of_surjective hsurj
    simpa [Module.finrank_fin_fun] using hrank
  have hfin : Module.Finite (centralizerSubfield A) L := by
    by_contra hnot
    let b := Module.Free.chooseBasis (centralizerSubfield A) L
    have hinf : Infinite (Module.Free.ChooseBasisIndex (centralizerSubfield A) L) := by
      rw [← not_finite_iff_infinite]
      intro hfin_idx
      exact hnot (Module.Finite.of_basis b)
    let emb : Fin (Module.finrank L A.carrier + 1) ↪ _ :=
      Fin.valEmbedding.trans (Infinite.natEmbedding (Module.Free.ChooseBasisIndex (centralizerSubfield A) L))
    exact absurd (hle _ (b ∘ emb) (b.linearIndependent.comp emb emb.injective)) (by omega)
  have hrank : Module.finrank (centralizerSubfield A) L ≤ Module.finrank L A.carrier := by
    let b := Module.finBasis (centralizerSubfield A) L
    exact hle (Module.finrank (centralizerSubfield A) L) b b.linearIndependent
  exact ⟨hfin, hrank⟩

/-- **Jacobson-Bourbaki theorem (surjectivity onto `End_K(L)`)**:
every `(centralizerSubfield A)`-linear endomorphism of `L` belongs to `A`. -/
theorem jacobson_bourbaki_end_surjective (A : JBSubring L) :
    Function.Surjective (toEndKLinear A) := by
  have ⟨hfin, _⟩ := finite_over_centralizer A
  let := hfin
  let b := Module.finBasis (centralizerSubfield A) L
  intro T
  obtain ⟨f, hf⟩ := evalFin_surjective A _ b b.linearIndependent (fun i => T (b i))
  refine ⟨f, ?_⟩
  apply b.ext
  intro i
  exact congr_fun hf i

/-- **Jacobson-Bourbaki theorem (`L`-linear isomorphism `A ≃ₗ[L] End_K(L)`)**. -/
noncomputable def jacobson_bourbaki_equiv (A : JBSubring L) :
    A.carrier ≃ₗ[L] Module.End (centralizerSubfield A) L :=
  LinearEquiv.ofBijective (toEndKLinear A)
    ⟨toEndKLinear_injective A, jacobson_bourbaki_end_surjective A⟩

/-- **Jacobson-Bourbaki theorem (dimension equality `[L : K] = dim_L A`)**. -/
theorem jacobson_bourbaki_finrank (A : JBSubring L) :
    Module.finrank (centralizerSubfield A) L = Module.finrank L A.carrier := by
  have ⟨hfin, _⟩ := finite_over_centralizer A
  let := hfin
  let b := Module.finBasis (centralizerSubfield A) L
  let endEquiv : Module.End (centralizerSubfield A) L ≃ₗ[L]
      (Fin (Module.finrank (centralizerSubfield A) L) → L) :=
    { toFun := fun T i => T (b i)
      invFun := fun v =>
        { toFun := fun x => ∑ i, (b.repr x i).1 * v i
          map_add' := fun x y => by
            simp only [map_add, Finsupp.coe_add, Pi.add_apply, Subfield.coe_add, add_mul,
              Finset.sum_add_distrib]
          map_smul' := fun c x => by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              Subfield.coe_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
            rfl }
      left_inv := fun T => by
        apply b.ext
        intro i
        simp [b.repr_self, Finsupp.single_apply, apply_ite ((↑) : centralizerSubfield A → L)]
      right_inv := fun v => by
        ext i
        simp [b.repr_self, Finsupp.single_apply, apply_ite ((↑) : centralizerSubfield A → L)]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : Module.finrank L A.carrier = Module.finrank L (Module.End (centralizerSubfield A) L) :=
    (jacobson_bourbaki_equiv A).finrank_eq
  have h2 : Module.finrank L (Module.End (centralizerSubfield A) L) =
      Module.finrank (centralizerSubfield A) L := by
    rw [endEquiv.finrank_eq, Module.finrank_fin_fun]
  exact h2.symm.trans h1.symm

end MainTheorem

section ArtinLemma

variable {L : Type*} [Field L]

/-- **Artin's lemma** as a corollary of the Jacobson-Bourbaki theorem:
for any finite subgroup `G` of field automorphisms of `L`, the degree `[L : L^G]`
is finite and bounded above by `|G|`. -/
theorem artin_lemma_finrank_le (G : Subgroup (L ≃+* L)) [Finite G] :
    Module.Finite (FixedPoints.subfield G L) L ∧
      Module.finrank (FixedPoints.subfield G L) L ≤ Nat.card G := by
  classical
  let A_car : Submodule L (L →+ L) :=
    Submodule.span L (Set.range (fun σ : G => (σ.1 : L →+ L)))
  have hid : AddMonoidHom.id L ∈ A_car := by
    refine Submodule.subset_span ⟨1, ?_⟩
    ext x; rfl
  have hcomp : ∀ {f g}, f ∈ A_car → g ∈ A_car → f.comp g ∈ A_car := by
    intro f g hf hg
    induction hf using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨σ, rfl⟩ := hu
      induction hg using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨τ, rfl⟩ := hv
        refine Submodule.subset_span ⟨σ * τ, ?_⟩
        ext x; rfl
      | zero =>
        simp [AddMonoidHom.comp_zero]
      | add _ _ _ _ ih1 ih2 =>
        rw [AddMonoidHom.comp_add]
        exact A_car.add_mem ih1 ih2
      | smul c v _ ih =>
        have hsm : (σ.1 : L →+ L).comp (c • v) = σ.1 c • ((σ.1 : L →+ L).comp v) := by
          ext x
          change σ.1 (c * v x) = σ.1 c * σ.1 (v x)
          exact map_mul σ.1 c (v x)
        rw [hsm]
        exact A_car.smul_mem (σ.1 c) ih
    | zero =>
      simp [AddMonoidHom.zero_comp]
    | add _ _ _ _ ih1 ih2 =>
      rw [AddMonoidHom.add_comp]
      exact A_car.add_mem ih1 ih2
    | smul c u _ ih =>
      have hsm : (c • u).comp g = c • (u.comp g) := by
        ext x; rfl
      rw [hsm]
      exact A_car.smul_mem c ih
  have hfinA : FiniteDimensional L A_car := by
    apply FiniteDimensional.span_of_finite
    exact Set.finite_range _
  let A : JBSubring L := ⟨A_car, hid, hcomp, hfinA⟩
  have hle_A : Module.finrank L A.carrier ≤ Nat.card G := by
    let := Fintype.ofFinite G
    have hcard : (Set.range (fun σ : G => (σ.1 : L →+ L))).toFinset.card ≤ Nat.card G := by
      rw [Set.toFinset_range, Nat.card_eq_fintype_card]
      exact Finset.card_image_le
    exact (finrank_span_le_card (R := L) _).trans hcard
  have hK_eq : centralizerSubfield A = FixedPoints.subfield G L := by
    ext x
    rw [mem_centralizerSubfield_iff]
    change (∀ f ∈ A.carrier, ∀ (y : L), f (y * x) = f y * x) ↔ ∀ σ : G, σ • x = x
    constructor
    · intro hx σ
      have hσ : (σ.1 : L →+ L) ∈ A.carrier := Submodule.subset_span ⟨σ, rfl⟩
      have h1 := hx (σ.1 : L →+ L) hσ 1
      change σ.1 (1 * x) = σ.1 1 * x at h1
      change σ.1 x = x
      simpa using h1
    · intro hx f hf y
      induction hf using Submodule.span_induction generalizing y with
      | mem u hu =>
        obtain ⟨σ, rfl⟩ := hu
        change σ.1 (y * x) = σ.1 y * x
        have hσx : σ.1 x = x := hx σ
        rw [map_mul, hσx]
      | zero => simp
      | add _ _ _ _ ih1 ih2 =>
        simp only [AddMonoidHom.add_apply, ih1, ih2, add_mul]
      | smul c u _ ih =>
        simp only [AddMonoidHom.smul_apply, smul_eq_mul, ih, mul_assoc]
  have ⟨hfin, _⟩ := finite_over_centralizer A
  have hdim := jacobson_bourbaki_finrank A
  rw [hK_eq] at hfin hdim
  exact ⟨hfin, hdim.le.trans hle_A⟩

end ArtinLemma

end JacobsonBourbaki
