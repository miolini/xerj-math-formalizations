module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Index

@[expose] public section

namespace LieKolchin

/-!
# Lie-Kolchin Theorem

Formalization of Kolchin's unipotent theorem and the Lie-Kolchin
triangularization theorem (`Q3527113`) over an algebraically closed field `K`:

1. `kolchin_common_fixed`: Every multiplicative submonoid `U ≤ Module.End K V`
   of unipotent operators (`IsNilpotent (u - 1)`) on a nontrivial finite-dimensional
   space `V` has a nonzero common fixed vector (`∃ v ≠ 0, ∀ u ∈ U, u v = v`).
2. `kolchin_triangularizable`: Every such `U` admits a complete invariant flag
   `0 = W₀ < W₁ < ... < W_n = V`.
3. `commuting_common_eigenvector` & `commuting_triangularizable`: Every commuting
   family of endomorphisms over `K` admits a common eigenvector and a complete
   simultaneous invariant flag.
4. `lie_kolchin_common_eigenvector` & `lie_kolchin_triangularizable`: Every solvable
   group `G` acting on `V` whose derived-series subgroups have no proper
   finite-index subgroups (connectedness) admits a common eigenvector and a
   complete `G`-invariant flag.
-/

section Flags

/-- A complete invariant flag for a set of endomorphisms `S ⊆ Module.End K V`. -/
def HasInvariantFlag {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (S : Set (Module.End K V)) : Prop :=
  ∃ (W : Fin (Module.finrank K V + 1) → Submodule K V),
    W 0 = ⊥ ∧
    W ⟨Module.finrank K V, Nat.lt_succ_self _⟩ = ⊤ ∧
    StrictMono W ∧
    (∀ i, Module.finrank K (W i) = i.val) ∧
    (∀ f ∈ S, ∀ i, ∀ v ∈ W i, f v ∈ W i)

private def restrictEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (f : Module.End K V) (hf : ∀ v ∈ W, f v ∈ W) :
    Module.End K W where
  toFun v := ⟨f v.1, hf v.1 v.2⟩
  map_add' x y := Subtype.ext (f.map_add x.1 y.1)
  map_smul' c x := Subtype.ext (f.map_smul c x.1)

private def quotientEnd {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (f : Module.End K V) (hf : ∀ v ∈ W, f v ∈ W) :
    Module.End K (V ⧸ W) :=
  Submodule.mapQ W W f hf

private lemma quotientEnd_mk {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {W : Submodule K V} (f : Module.End K V) (hf : ∀ v ∈ W, f v ∈ W) (v : V) :
    quotientEnd f hf (Submodule.Quotient.mk v) = Submodule.Quotient.mk (f v) := rfl

private lemma finrank_comap_mkQ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (L : Submodule K V) (W' : Submodule K (V ⧸ L)) :
    Module.finrank K (W'.comap L.mkQ) = Module.finrank K W' + Module.finrank K L := by
  let f : W'.comap L.mkQ →ₗ[K] W' :=
    { toFun := fun v => ⟨L.mkQ v.1, v.2⟩
      map_add' := fun x y => Subtype.ext (L.mkQ.map_add x.1 y.1)
      map_smul' := fun c x => Subtype.ext (L.mkQ.map_smul c x.1) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    rcases L.mkQ_surjective y with ⟨v, rfl⟩
    exact ⟨⟨v, hy⟩, rfl⟩
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hf_surj
  let eker : L ≃ₗ[K] LinearMap.ker f :=
    { toFun := fun v => ⟨⟨v.1, by
        rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero L).mpr v.2]
        exact Submodule.zero_mem _⟩, by
        rw [LinearMap.mem_ker]
        ext1
        exact (Submodule.Quotient.mk_eq_zero L).mpr v.2⟩
      invFun := fun v => ⟨v.1.1, by
        have hv := LinearMap.mem_ker.mp v.2
        have hv' : L.mkQ v.1.1 = 0 := congrArg Subtype.val hv
        exact (Submodule.Quotient.mk_eq_zero L).mp hv'⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hrange, finrank_top, ← eker.finrank_eq] at hrn
  exact hrn.symm

end Flags

section BurnsideHelper

private lemma schur_algClosed {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A : Subalgebra K (Module.End K V)}
    (hirr : Nontrivial V ∧ ∀ W : Submodule K V, (∀ a ∈ A, ∀ v ∈ W, a v ∈ W) → W = ⊥ ∨ W = ⊤)
    (f : Module.End A V) : ∃ c : K, ∀ v : V, f v = c • v := by
  have : Nontrivial V := hirr.1
  have : IsSimpleModule A V := by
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

private lemma burnside_top {K V : Type*} [Field K] [IsAlgClosed K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {A : Subalgebra K (Module.End K V)}
    (hirr : Nontrivial V ∧ ∀ W : Submodule K V, (∀ a ∈ A, ∀ v ∈ W, a v ∈ W) → W = ⊥ ∨ W = ⊤) :
    A = ⊤ := by
  have : Nontrivial V := hirr.1
  have : IsSimpleModule A V := by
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

end BurnsideHelper

section Kolchin

private lemma trace_eq_zero_of_isNilpotent {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {f : Module.End K V} (hf : IsNilpotent f) : LinearMap.trace K V f = 0 :=
  (LinearMap.isNilpotent_trace_of_isNilpotent hf).eq_zero

private lemma eq_zero_of_trace_mul_eq_zero {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {g : Module.End K V} (hg : ∀ a : Module.End K V, LinearMap.trace K V (a * g) = 0) :
    g = 0 := by
  by_contra hne
  have hex : ∃ x : V, g x ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    ext x
    exact hall x
  rcases hex with ⟨x, hx⟩
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hx
  let a : Module.End K V := φ.smulRight x
  have htr : LinearMap.trace K V (a * g) = φ (g x) := by
    have heq : a * g = (φ.comp g).smulRight x := by
      ext v
      simp [a]
    rw [heq, LinearMap.trace_smulRight]
    simp
  rw [hg a, hφ] at htr
  exact one_ne_zero htr.symm

/-- **Kolchin's Unipotent Theorem (Common Fixed Vector)**: Every multiplicative
submonoid `U` of `Module.End K V` consisting of unipotent operators (`IsNilpotent (u - 1)`)
on a nontrivial finite-dimensional space `V` over an algebraically closed field `K`
has a nonzero common fixed vector. -/
theorem kolchin_common_fixed {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (U : Submonoid (Module.End K V)),
      Module.finrank K V = d →
      (∀ u ∈ U, IsNilpotent (u - 1)) →
      ∃ v : V, v ≠ 0 ∧ ∀ u ∈ U, u v = v := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ _ U hd hU
    by_cases hirr : ∀ W : Submodule K V, (∀ u ∈ U, ∀ v ∈ W, u v ∈ W) → W = ⊥ ∨ W = ⊤
    · -- `U` acts irreducibly, hence `A = Algebra.adjoin K (U : Set _)` acts irreducibly
      let A : Subalgebra K (Module.End K V) := Algebra.adjoin K (U : Set (Module.End K V))
      have hAirr : Nontrivial V ∧ ∀ W : Submodule K V, (∀ a ∈ A, ∀ v ∈ W, a v ∈ W) → W = ⊥ ∨ W = ⊤ :=
        ⟨inferInstance, fun W hW => hirr W fun u hu v hv =>
          hW u (Algebra.subset_adjoin hu) v hv⟩
      have hAtop : A = ⊤ := burnside_top hAirr
      have hspan_U : Submodule.span K (U : Set (Module.End K V)) = ⊤ := by
        let S_alg : Subalgebra K (Module.End K V) :=
          { carrier := Submodule.span K (U : Set (Module.End K V))
            add_mem' := fun hx hy => Submodule.add_mem _ hx hy
            algebraMap_mem' := fun k => by
              rw [Algebra.algebraMap_eq_smul_one]
              exact Submodule.smul_mem _ k (Submodule.subset_span U.one_mem)
            mul_mem' := fun {x y} hx hy => by
              induction hx using Submodule.span_induction with
              | mem u hu =>
                induction hy using Submodule.span_induction with
                | mem v hv => exact Submodule.subset_span (U.mul_mem hu hv)
                | zero => simp
                | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
                | smul c _ _ h => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ h
              | zero => simp
              | add _ _ _ _ h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
              | smul c _ _ h => rw [Algebra.smul_mul_assoc]; exact Submodule.smul_mem _ _ h }
        have hsub : A ≤ S_alg := Algebra.adjoin_le fun u hu => Submodule.subset_span hu
        rw [hAtop] at hsub
        exact top_le_iff.mp hsub
      have htr_zero : ∀ u ∈ U, ∀ a : Module.End K V, LinearMap.trace K V (a * (u - 1)) = 0 := by
        intro u hu a
        have ha_mem : a ∈ Submodule.span K (U : Set (Module.End K V)) := hspan_U.symm ▸ trivial
        induction ha_mem using Submodule.span_induction with
        | mem w hw =>
          have h1 : LinearMap.trace K V (w * u - 1) = 0 :=
            trace_eq_zero_of_isNilpotent (hU (w * u) (U.mul_mem hw hu))
          have h2 : LinearMap.trace K V (w - 1) = 0 :=
            trace_eq_zero_of_isNilpotent (hU w hw)
          have hsub_eq : w * (u - 1) = (w * u - 1) - (w - 1) := by
            rw [mul_sub, mul_one]; abel
          rw [hsub_eq, map_sub, h1, h2, sub_zero]
        | zero => simp
        | add _ _ _ _ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
        | smul c _ _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
      have hU_one : ∀ u ∈ U, u = 1 := fun u hu =>
        sub_eq_zero.mp (eq_zero_of_trace_mul_eq_zero (htr_zero u hu))
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun u hu => by rw [hU_one u hu]; rfl⟩
    · push Not at hirr
      rcases hirr with ⟨W, hW_inv, hW_ne_bot, hW_ne_top⟩
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne_bot
      have hW_lt : Module.finrank K W < d := by
        rw [← hd]
        exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hW_ne_top)
          |>.trans_eq (finrank_top K V)
      let U_W : Submonoid (Module.End K W) :=
        { carrier := { f | ∃ u ∈ U, ∃ hu : u ∈ U, f = restrictEnd u (hW_inv u hu) }
          one_mem' := ⟨1, U.one_mem, U.one_mem, by ext ⟨v, _⟩; rfl⟩
          mul_mem' := by
            rintro _ _ ⟨u₁, hu₁, _, rfl⟩ ⟨u₂, hu₂, _, rfl⟩
            exact ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, U.mul_mem hu₁ hu₂, by ext ⟨v, _⟩; rfl⟩ }
      have hU_W_nilp : ∀ f ∈ U_W, IsNilpotent (f - 1) := by
        rintro _ ⟨u, hu, _, rfl⟩
        obtain ⟨k, hk⟩ := hU u hu
        refine ⟨k, ?_⟩
        ext ⟨v, hv⟩
        have hpow : ∀ (m : ℕ) (x : W),
            ((restrictEnd u (hW_inv u hu) - 1) ^ m) x = ⟨((u - 1) ^ m) x.1, by
              clear hk
              induction m generalizing x with
              | zero => exact x.2
              | succ m ihm =>
                rw [pow_succ', mul_apply_eq_comp]
                have h1 := ihm x
                rw [LinearMap.sub_apply, one_apply_eq_self]
                exact W.sub_mem (hW_inv u hu _ h1) h1⟩ := by
          intro m x
          induction m generalizing x with
          | zero => rfl
          | succ m ihm =>
            rw [pow_succ', mul_apply_eq_comp, ihm x]
            apply Subtype.ext
            dsimp [restrictEnd]
            rw [pow_succ', mul_apply_eq_comp]
            simp only [LinearMap.sub_apply, one_apply_eq_self]
        rw [hpow k ⟨v, hv⟩]
        simp [hk]
      obtain ⟨⟨v, hv_W⟩, hv_ne, hv_fix⟩ := ih (Module.finrank K W) hW_lt U_W rfl hU_W_nilp
      refine ⟨v, fun h0 => hv_ne (Subtype.ext h0), fun u hu => ?_⟩
      have hfix := hv_fix (restrictEnd u (hW_inv u hu)) ⟨u, hu, hu, rfl⟩
      exact congrArg Subtype.val hfix

/-- **Kolchin's Triangularization Theorem**: Every multiplicative submonoid `U`
of unipotent operators on a finite-dimensional space `V` over an algebraically
closed field `K` admits a complete `U`-invariant flag. -/
theorem kolchin_triangularizable {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (U : Submonoid (Module.End K V)),
      Module.finrank K V = n →
      (∀ u ∈ U, IsNilpotent (u - 1)) →
      HasInvariantFlag (U : Set (Module.End K V)) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ U hn _
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    refine ⟨fun _ => ⊥, rfl, ?_, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by omega,
      fun ⟨i, hi⟩ => by simp [show i = 0 by omega], fun f _ _ v hv => by simp [Subsingleton.elim (f v) 0]⟩
    exact Subsingleton.elim ⊥ ⊤
  | succ n ih =>
    intro V _ _ _ U hn hU
    have hpos : 0 < Module.finrank K V := by omega
    have : Nontrivial V := Module.finrank_pos_iff.mp hpos
    obtain ⟨v₀, hv₀_ne, hv₀_fix⟩ := kolchin_common_fixed (n + 1) U hn hU
    let L : Submodule K V := K ∙ v₀
    have hL_rank : Module.finrank K L = 1 := finrank_span_singleton hv₀_ne
    have hL_inv : ∀ u ∈ U, ∀ v ∈ L, u v ∈ L := by
      intro u hu v hv
      rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      exact ⟨c, by rw [map_smul, hv₀_fix u hu]⟩
    let Q := V ⧸ L
    have hQ_rank : Module.finrank K Q = n := by
      have h := Submodule.finrank_quotient_add_finrank L
      change Module.finrank K Q + Module.finrank K L = Module.finrank K V at h
      rw [hn, hL_rank] at h
      omega
    let U_Q : Submonoid (Module.End K Q) :=
      { carrier := { f | ∃ u ∈ U, ∃ hu : u ∈ U, f = quotientEnd u (hL_inv u hu) }
        one_mem' := ⟨1, U.one_mem, U.one_mem, by
          refine LinearMap.ext fun x => Submodule.Quotient.induction_on L x fun v => ?_
          rfl⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, _, rfl⟩ ⟨u₂, hu₂, _, rfl⟩
          exact ⟨u₁ * u₂, U.mul_mem hu₁ hu₂, U.mul_mem hu₁ hu₂, by
            refine LinearMap.ext fun x => Submodule.Quotient.induction_on L x fun v => ?_
            rfl⟩ }
    have hU_Q_nilp : ∀ f ∈ U_Q, IsNilpotent (f - 1) := by
      rintro _ ⟨u, hu, _, rfl⟩
      obtain ⟨k, hk⟩ := hU u hu
      refine ⟨k, ?_⟩
      refine LinearMap.ext fun x => Submodule.Quotient.induction_on L x fun v => ?_
      have hpow : ∀ (m : ℕ) (y : V),
          ((quotientEnd u (hL_inv u hu) - 1) ^ m) (Submodule.Quotient.mk y) =
            Submodule.Quotient.mk (((u - 1) ^ m) y) := by
        intro m y
        induction m generalizing y with
        | zero => rfl
        | succ m ihm =>
          rw [pow_succ', mul_apply_eq_comp, ihm y]
          change (quotientEnd u (hL_inv u hu) - 1) (L.mkQ (((u - 1) ^ m) y)) = _
          simp only [LinearMap.sub_apply, one_apply_eq_self, Submodule.mkQ_apply,
            quotientEnd_mk, ← Submodule.Quotient.mk_sub]
          rw [pow_succ', mul_apply_eq_comp]
          simp only [LinearMap.sub_apply, one_apply_eq_self]
      rw [hpow k v, hk]
      simp
    obtain ⟨WQ, hWQ0, hWQt, hWQmono, hWQrank, hWQinv⟩ := ih U_Q hQ_rank hU_Q_nilp
    let W : Fin (Module.finrank K V + 1) → Submodule K V := fun i =>
      if hi : i.val = 0 then ⊥
      else (WQ ⟨i.val - 1, by omega⟩).comap L.mkQ
    refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
    · simp [W]
    · simp only [W, show Module.finrank K V ≠ 0 by omega, ↓reduceDIte]
      have heq : (⟨Module.finrank K V - 1, by omega⟩ : Fin (Module.finrank K Q + 1)) =
          ⟨Module.finrank K Q, Nat.lt_succ_self _⟩ :=
        Fin.ext (by change Module.finrank K V - 1 = Module.finrank K Q; rw [hn, hQ_rank]; omega)
      rw [heq, hWQt, Submodule.comap_top]
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.lt_def] at hij
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := by omega
        simp only [W, ↓reduceDIte, hj0]
        rw [bot_lt_iff_ne_bot]
        intro hbot
        have hv0_mem : v₀ ∈ (WQ ⟨j - 1, by omega⟩).comap L.mkQ := by
          rw [Submodule.mem_comap, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)]
          exact Submodule.zero_mem _
        rw [hbot] at hv0_mem
        exact hv₀_ne hv0_mem
      · have hj0 : j ≠ 0 := by omega
        simp only [W, hi0, hj0, ↓reduceDIte]
        have hlt_Q : (⟨i - 1, by omega⟩ : Fin (Module.finrank K Q + 1)) <
            ⟨j - 1, by omega⟩ := by simp; omega
        have hmono_Q := hWQmono hlt_Q
        rw [Submodule.comap_lt_comap_iff_of_surjective L.mkQ_surjective]
        exact hmono_Q
    · intro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · simp [W, hi0]
      · have hW : W ⟨i, hi⟩ = (WQ ⟨i - 1, by omega⟩).comap L.mkQ := by simp [W, hi0]
        rw [hW, finrank_comap_mkQ, hWQrank ⟨i - 1, by omega⟩, hL_rank]
        dsimp
        omega
    · intro u hu ⟨i, hi⟩ v hv
      by_cases hi0 : i = 0
      · simp only [W, hi0, ↓reduceDIte, Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
      · simp only [W, hi0, ↓reduceDIte, Submodule.mem_comap, Submodule.mkQ_apply] at hv ⊢
        exact hWQinv (quotientEnd u (hL_inv u hu)) ⟨u, hu, hu, rfl⟩ ⟨i - 1, by omega⟩ _ hv

end Kolchin

section CommutingAndSolvable

/-- **Commuting Family Common Eigenvector**: Every commuting family `S` of
endomorphisms on a nontrivial finite-dimensional space `V` over an algebraically
closed field `K` admits a nonzero common eigenvector. -/
theorem commuting_common_eigenvector {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (d : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
      (S : Set (Module.End K V)),
      Module.finrank K V = d →
      (∀ f ∈ S, ∀ g ∈ S, Commute f g) →
      ∃ v : V, v ≠ 0 ∧ ∀ f ∈ S, ∃ c : K, f v = c • v := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ _ _ S hd hcomm
    by_cases hscal : ∀ f ∈ S, ∃ c : K, ∀ v : V, f v = c • v
    · obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact ⟨v, hv, fun f hf => let ⟨c, hc⟩ := hscal f hf; ⟨c, hc v⟩⟩
    · push Not at hscal
      rcases hscal with ⟨f₀, hf₀, hnot_scal⟩
      obtain ⟨c₀, hc₀⟩ := Module.End.exists_eigenvalue f₀
      let E₀ : Submodule K V := f₀.eigenspace c₀
      have hE₀_ne_bot : E₀ ≠ ⊥ := hc₀
      have hE₀_ne_top : E₀ ≠ ⊤ := by
        intro htop
        obtain ⟨v, hv⟩ := hnot_scal c₀
        exact hv (Module.End.mem_eigenspace_iff.mp (show v ∈ E₀ by rw [htop]; exact Submodule.mem_top))
      have hE₀_inv : ∀ f ∈ S, ∀ v ∈ E₀, f v ∈ E₀ := by
        intro f hf v hv
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        have hc := LinearMap.congr_fun (hcomm f hf f₀ hf₀) v
        simp only [mul_apply_eq_comp] at hc
        rw [← hc, hv, map_smul]
      have : Nontrivial E₀ := Submodule.nontrivial_iff_ne_bot.mpr hE₀_ne_bot
      have hE₀_lt : Module.finrank K E₀ < d := by
        rw [← hd]
        exact (Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hE₀_ne_top)).trans_eq
          (finrank_top K V)
      let S' : Set (Module.End K E₀) := { g | ∃ f ∈ S, ∃ hf : f ∈ S, g = restrictEnd f (hE₀_inv f hf) }
      have hcomm' : ∀ g₁ ∈ S', ∀ g₂ ∈ S', Commute g₁ g₂ := by
        rintro _ ⟨f₁, hf₁, _, rfl⟩ _ ⟨f₂, hf₂, _, rfl⟩
        ext ⟨v, _⟩
        exact LinearMap.congr_fun (hcomm f₁ hf₁ f₂ hf₂) v
      obtain ⟨⟨v, _⟩, hv_ne, hv_eig⟩ := ih (Module.finrank K E₀) hE₀_lt S' rfl hcomm'
      refine ⟨v, fun h0 => hv_ne (Subtype.ext h0), fun f hf => ?_⟩
      obtain ⟨c, hc⟩ := hv_eig (restrictEnd f (hE₀_inv f hf)) ⟨f, hf, hf, rfl⟩
      exact ⟨c, congrArg Subtype.val hc⟩

/-- **Commuting Family Triangularization**: Every commuting family `S` of
endomorphisms on a finite-dimensional space `V` over an algebraically closed
field `K` admits a complete `S`-invariant flag. -/
theorem commuting_triangularizable {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (S : Set (Module.End K V)),
      Module.finrank K V = n →
      (∀ f ∈ S, ∀ g ∈ S, Commute f g) →
      HasInvariantFlag S := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ S hn _
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    refine ⟨fun _ => ⊥, rfl, Subsingleton.elim ⊥ ⊤, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by omega,
      fun ⟨i, hi⟩ => by simp [show i = 0 by omega],
      fun f _ _ v hv => by simp [Subsingleton.elim (f v) 0]⟩
  | succ n ih =>
    intro V _ _ _ S hn hcomm
    have hpos : 0 < Module.finrank K V := by omega
    have : Nontrivial V := Module.finrank_pos_iff.mp hpos
    obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := commuting_common_eigenvector (n + 1) S hn hcomm
    let L : Submodule K V := K ∙ v₀
    have hL_rank : Module.finrank K L = 1 := finrank_span_singleton hv₀_ne
    have hL_inv : ∀ f ∈ S, ∀ v ∈ L, f v ∈ L := by
      intro f hf v hv
      rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      obtain ⟨μ, hμ⟩ := hv₀_eig f hf
      exact ⟨c * μ, by rw [map_smul, hμ, smul_smul]⟩
    let Q := V ⧸ L
    have hQ_rank : Module.finrank K Q = n := by
      have h := Submodule.finrank_quotient_add_finrank L
      change Module.finrank K Q + Module.finrank K L = Module.finrank K V at h
      rw [hn, hL_rank] at h
      omega
    let S_Q : Set (Module.End K Q) := { g | ∃ f ∈ S, ∃ hf : f ∈ S, g = quotientEnd f (hL_inv f hf) }
    have hcomm_Q : ∀ g₁ ∈ S_Q, ∀ g₂ ∈ S_Q, Commute g₁ g₂ := by
      rintro _ ⟨f₁, hf₁, _, rfl⟩ _ ⟨f₂, hf₂, _, rfl⟩
      refine LinearMap.ext fun x => Submodule.Quotient.induction_on L x fun v => ?_
      have hc := LinearMap.congr_fun (hcomm f₁ hf₁ f₂ hf₂) v
      change L.mkQ ((f₁ * f₂) v) = L.mkQ ((f₂ * f₁) v)
      rw [hc]
    obtain ⟨WQ, hWQ0, hWQt, hWQmono, hWQrank, hWQinv⟩ := ih S_Q hQ_rank hcomm_Q
    let W : Fin (Module.finrank K V + 1) → Submodule K V := fun i =>
      if hi : i.val = 0 then ⊥
      else (WQ ⟨i.val - 1, by omega⟩).comap L.mkQ
    refine ⟨W, by simp [W], ?_, ?_, ?_, ?_⟩
    · simp only [W, show Module.finrank K V ≠ 0 by omega, ↓reduceDIte]
      have heq : (⟨Module.finrank K V - 1, by omega⟩ : Fin (Module.finrank K Q + 1)) =
          ⟨Module.finrank K Q, Nat.lt_succ_self _⟩ :=
        Fin.ext (by change Module.finrank K V - 1 = Module.finrank K Q; rw [hn, hQ_rank]; omega)
      rw [heq, hWQt, Submodule.comap_top]
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.lt_def] at hij
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := by omega
        simp only [W, ↓reduceDIte, hj0]
        rw [bot_lt_iff_ne_bot]
        intro hbot
        have hv0_mem : v₀ ∈ (WQ ⟨j - 1, by omega⟩).comap L.mkQ := by
          rw [Submodule.mem_comap, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)]
          exact Submodule.zero_mem _
        rw [hbot] at hv0_mem
        exact hv₀_ne hv0_mem
      · have hj0 : j ≠ 0 := by omega
        simp only [W, hi0, hj0, ↓reduceDIte]
        have hlt_Q : (⟨i - 1, by omega⟩ : Fin (Module.finrank K Q + 1)) <
            ⟨j - 1, by omega⟩ := by simp; omega
        rw [Submodule.comap_lt_comap_iff_of_surjective L.mkQ_surjective]
        exact hWQmono hlt_Q
    · intro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · simp [W, hi0]
      · have hW : W ⟨i, hi⟩ = (WQ ⟨i - 1, by omega⟩).comap L.mkQ := by simp [W, hi0]
        rw [hW, finrank_comap_mkQ, hWQrank ⟨i - 1, by omega⟩, hL_rank]
        dsimp
        omega
    · intro f hf ⟨i, hi⟩ v hv
      by_cases hi0 : i = 0
      · simp only [W, hi0, ↓reduceDIte, Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
      · simp only [W, hi0, ↓reduceDIte, Submodule.mem_comap, Submodule.mkQ_apply] at hv ⊢
        exact hWQinv (quotientEnd f (hL_inv f hf)) ⟨f, hf, hf, rfl⟩ ⟨i - 1, by omega⟩ _ hv

private lemma sum_eigenvectors_eq_zero {K G V ι : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : G →* Module.End K V) :
    ∀ (m : ℕ) (s : Finset ι) (χ : ι → (G → K)) (w : ι → V),
      s.card = m →
      Set.InjOn χ s →
      (∀ i ∈ s, ∀ g : G, ρ g (w i) = χ i g • w i) →
      (∑ i ∈ s, w i) = 0 →
      ∀ i ∈ s, w i = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro s χ w hm hinj heig hsum i₀ hi₀
    by_cases hcard1 : s.card ≤ 1
    · have hs : s = {i₀} := Finset.card_le_one.mp hcard1 |> fun h => by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => h j hj i₀ hi₀, fun hj => hj ▸ hi₀⟩
      rw [hs, Finset.sum_singleton] at hsum
      exact hsum
    · have hgt1 : 1 < s.card := by omega
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt1
      classical
      obtain ⟨i₁, hi₁, hne⟩ : ∃ i₁ ∈ s, i₁ ≠ i₀ :=
        if ha0 : a = i₀ then ⟨b, hb, fun h => hab (ha0.trans h.symm)⟩
        else ⟨a, ha, ha0⟩
      have hne_χ : χ i₀ ≠ χ i₁ := fun h => hne (hinj hi₀ hi₁ h).symm
      obtain ⟨g₀, hg₀⟩ : ∃ g₀, χ i₀ g₀ ≠ χ i₁ g₀ := by
        by_contra hall
        push Not at hall
        exact hne_χ (funext hall)
      have h1 : (∑ j ∈ s, χ j g₀ • w j) = 0 := by
        have hmap := congrArg (ρ g₀) hsum
        simp only [map_sum, map_zero] at hmap
        rw [Finset.sum_congr rfl (fun j hj => heig j hj g₀)] at hmap
        exact hmap
      have h2 : (∑ j ∈ s, χ i₀ g₀ • w j) = 0 := by
        rw [← Finset.smul_sum, hsum, smul_zero]
      have hdiff : (∑ j ∈ s.erase i₀, (χ j g₀ - χ i₀ g₀) • w j) = 0 := by
        have hsub := congrArg₂ (· - ·) h1 h2
        simp only [sub_zero, ← Finset.sum_sub_distrib, ← sub_smul] at hsub
        rw [← Finset.add_sum_erase s _ hi₀, sub_self, zero_smul, zero_add] at hsub
        exact hsub
      have hcard_lt : (s.erase i₀).card < m := by
        rw [← hm]
        exact Finset.card_erase_lt_of_mem hi₀
      have hdiff_all := ih (s.erase i₀).card hcard_lt (s.erase i₀) χ
        (fun j => (χ j g₀ - χ i₀ g₀) • w j) rfl
        (hinj.mono (Finset.erase_subset _ _))
        (fun j hj g => by
          rw [map_smul, heig j (Finset.mem_of_mem_erase hj) g, smul_comm])
        hdiff
      have hi₁_mem : i₁ ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hne, hi₁⟩
      have hwi₁ := hdiff_all i₁ hi₁_mem
      simp only [smul_eq_zero, sub_eq_zero] at hwi₁
      rcases hwi₁ with heq | hwi₁_zero
      · exact absurd heq.symm hg₀
      · have hsum_erase : (∑ j ∈ s.erase i₁, w j) = 0 := by
          rw [← Finset.add_sum_erase s w hi₁, hwi₁_zero, zero_add] at hsum
          exact hsum
        have hcard_lt1 : (s.erase i₁).card < m := by
          rw [← hm]
          exact Finset.card_erase_lt_of_mem hi₁
        exact ih (s.erase i₁).card hcard_lt1 (s.erase i₁) χ w rfl
          (hinj.mono (Finset.erase_subset _ _))
          (fun j hj g => heig j (Finset.mem_of_mem_erase hj) g)
          hsum_erase i₀ (Finset.mem_erase.mpr ⟨hne.symm, hi₀⟩)

private lemma linearIndependent_of_distinct_chars {K G V ι : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] (ρ : G →* Module.End K V)
    {s : Finset ι} (χ : ι → (G → K)) (w : ι → V)
    (hinj : Set.InjOn χ s)
    (heig : ∀ i ∈ s, ∀ g : G, ρ g (w i) = χ i g • w i)
    (hnz : ∀ i ∈ s, w i ≠ 0) :
    LinearIndependent K (fun i : s => w i.1) := by
  rw [linearIndependent_iff']
  intro t c hsum i hi
  have hzero := sum_eigenvectors_eq_zero ρ t.card t (fun j : s => χ j.1) (fun j => c j • w j.1) rfl
    (fun ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab => Subtype.ext (hinj ha hb hab))
    (fun ⟨j, hj⟩ _ g => by rw [map_smul, heig j hj g, smul_comm])
    (by simpa [Finset.sum_coe_sort] using hsum) i hi
  simp only [smul_eq_zero] at hzero
  exact hzero.resolve_right (hnz i.1 i.2)

/-- **Lie-Kolchin Theorem (Common Eigenvector)**: Let `G` be a solvable group acting
on a nontrivial finite-dimensional space `V` over an algebraically closed field `K`
via `ρ : G →* Module.End K V`. If every subgroup in the derived series of `G` has
no proper finite-index subgroups, then `G` admits a nonzero common eigenvector. -/
theorem lie_kolchin_common_eigenvector {K G V : Type*} [Field K] [IsAlgClosed K]
    [Group G] [Group.IsSolvable G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (ρ : G →* Module.End K V)
    (hconn : ∀ (k : ℕ) (H : Subgroup (Subgroup.derivedSeries G k)), H.FiniteIndex → H = ⊤) :
    ∃ v : V, v ≠ 0 ∧ ∀ g : G, ∃ c : K, ρ g v = c • v := by
  have haux : ∀ (m k : ℕ), Subgroup.derivedSeries G (k + m) = ⊥ →
      ∃ v : V, v ≠ 0 ∧ ∀ g ∈ Subgroup.derivedSeries G k, ∃ c : K, ρ g v = c • v := by
    intro m
    induction m with
    | zero =>
      intro k hbot
      have hk : Subgroup.derivedSeries G k = ⊥ := by simpa using hbot
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      refine ⟨v, hv, fun g hg => ?_⟩
      rw [hk, Subgroup.mem_bot] at hg
      subst hg
      exact ⟨1, by simp⟩
    | succ m ih =>
      intro k hder
      have hder' : Subgroup.derivedSeries G ((k + 1) + m) = ⊥ := by rwa [add_right_comm]
      obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := ih (k + 1) hder'
      let H := Subgroup.derivedSeries G k
      let N := Subgroup.derivedSeries G (k + 1)
      have hNH : N ≤ H := Subgroup.derivedSeries_antitone G (Nat.le_succ k)
      have hN_norm : ∀ (h : H) (n : N), h.1 * n.1 * h.1⁻¹ ∈ N := by
        intro h n
        have hcomm_mem : h.1 * n.1 * h.1⁻¹ * n.1⁻¹ ∈ N := by
          change h.1 * n.1 * h.1⁻¹ * n.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
          rw [Subgroup.derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator h.2 (hNH n.2)
        have hmul : (h.1 * n.1 * h.1⁻¹ * n.1⁻¹) * n.1 = h.1 * n.1 * h.1⁻¹ := by group
        rw [← hmul]
        exact N.mul_mem hcomm_mem n.2
      let χ₀ : N → K := fun n => Classical.choose (hv₀_eig n.1 n.2)
      have hχ₀ : ∀ n : N, ρ n.1 v₀ = χ₀ n • v₀ := fun n => Classical.choose_spec (hv₀_eig n.1 n.2)
      let Vχ : Submodule K V :=
        { carrier := { w : V | ∀ n : N, ρ n.1 w = χ₀ n • w }
          zero_mem' := fun n => by simp
          add_mem' := fun hw₁ hw₂ n => by
            dsimp at hw₁ hw₂ ⊢
            rw [map_add, hw₁ n, hw₂ n, smul_add]
          smul_mem' := fun c w hw n => by
            dsimp at hw ⊢
            rw [map_smul, hw n, smul_comm] }
      have hVχ_ne : Vχ ≠ ⊥ := by
        intro hbot
        have hv0_mem : v₀ ∈ Vχ := hχ₀
        rw [hbot, Submodule.mem_bot] at hv0_mem
        exact hv₀_ne hv0_mem
      -- Weight-space conjugation by `H`
      let conjChar : H → (N → K) → (N → K) := fun h χ n =>
        χ ⟨h.1⁻¹ * n.1 * h.1, by
          have := hN_norm h⁻¹ n
          simpa using this⟩
      have hconj_mem : ∀ (h : H) (χ : N → K) (w : V),
          (∀ n : N, ρ n.1 w = χ n • w) →
          ∀ n : N, ρ n.1 (ρ h.1 w) = conjChar h χ n • (ρ h.1 w) := by
        intro h χ w hw n
        let n' : N := ⟨h.1⁻¹ * n.1 * h.1, by
          have := hN_norm h⁻¹ n
          simpa using this⟩
        have hmul : n.1 * h.1 = h.1 * n'.1 := by
          change n.1 * h.1 = h.1 * (h.1⁻¹ * n.1 * h.1)
          group
        have h1 := LinearMap.congr_fun (congrArg ρ hmul |> fun e => by simpa [map_mul] using e) w
        -- Actually: `ρ n.1 (ρ h.1 w) = ρ (n.1 * h.1) w = ρ (h.1 * n'.1) w = ρ h.1 (ρ n'.1 w)`
        calc ρ n.1 (ρ h.1 w)
            = (ρ n.1 * ρ h.1) w := rfl
          _ = ρ (n.1 * h.1) w := by rw [← map_mul]
          _ = ρ (h.1 * n'.1) w := by rw [hmul]
          _ = ρ h.1 (ρ n'.1 w) := by rw [map_mul]; rfl
          _ = ρ h.1 (χ n' • w) := by rw [hw n']
          _ = conjChar h χ n • (ρ h.1 w) := by rw [map_smul]
      -- Stabilizer `H₀` of `χ₀` has finite index in `H`
      let H₀ : Subgroup H :=
        { carrier := { h : H | conjChar h χ₀ = χ₀ }
          one_mem' := by ext n; simp [conjChar]
          mul_mem' := fun {a b} ha hb => by
            ext n
            dsimp [conjChar] at ha hb ⊢
            have ha' := congrFun ha n
            have hb' := congrFun hb ⟨a.1⁻¹ * n.1 * a.1, by
              have := hN_norm a⁻¹ n
              simpa using this⟩
            dsimp [conjChar] at ha' hb'
            rw [← ha', ← hb']
            congr 1; ext; group
          inv_mem' := fun {a} ha => by
            ext n
            dsimp [conjChar] at ha ⊢
            have ha' := congrFun ha ⟨a.1 * n.1 * a.1⁻¹, by
              have := hN_norm a n
              simpa using this⟩
            dsimp [conjChar] at ha'
            calc χ₀ ⟨(a⁻¹).1⁻¹ * n.1 * (a⁻¹).1, _⟩
                = χ₀ ⟨a.1 * n.1 * a.1⁻¹, _⟩ := by
                    congr 1; ext; simp only [Subgroup.coe_inv, inv_inv]
              _ = χ₀ ⟨a.1⁻¹ * (a.1 * n.1 * a.1⁻¹) * a.1, _⟩ := ha'.symm
              _ = χ₀ n := by congr 2; group }
      have hH₀_fin : H₀.FiniteIndex := by
        -- Orbit of `χ₀` under `H` has size ≤ `finrank K V`
        have horb_finite : (Set.range (fun h : H => conjChar h χ₀)).Finite := by
          by_contra hinf
          -- Pick `d + 1` distinct elements in the orbit
          let d := Module.finrank K V
          have hex_fin : ∃ s : Finset (N → K),
              ↑s ⊆ Set.range (fun h : H => conjChar h χ₀) ∧ s.card = d + 1 :=
            Set.Infinite.exists_subset_card_eq hinf (d + 1)
          rcases hex_fin with ⟨s, hs_sub, hs_card⟩
          have hpick : ∀ χ' ∈ s, ∃ w : V, w ≠ 0 ∧ ∀ n : N, ρ n.1 w = χ' n • w := by
            intro χ' hχ'
            rcases hs_sub hχ' with ⟨h, rfl⟩
            refine ⟨ρ h.1 v₀, ?_, hconj_mem h χ₀ v₀ hχ₀⟩
            intro h0
            have h0' := congrArg (ρ h.1⁻¹) h0
            rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self,
              map_zero] at h0'
            exact hv₀_ne h0'
          choose w hw_ne hw_eig using fun χ' : s => hpick χ'.1 χ'.2
          have hli' : LinearIndependent K (fun i : (Finset.univ : Finset s) => w i.1) :=
            linearIndependent_of_distinct_chars (ρ.comp N.subtype) (fun χ' : s => χ'.1) w
              (fun a _ b _ hab => Subtype.ext hab)
              (fun a _ n => hw_eig a n)
              (fun a _ => hw_ne a)
          have hli : LinearIndependent K w :=
            hli'.comp (fun a : s => ⟨a, Finset.mem_univ a⟩) (fun a b h => congrArg Subtype.val h)
          have hle := hli.fintype_card_le_finrank
          simp only [Fintype.card_coe, hs_card, d] at hle
          omega
        have : Finite (Set.range (fun h : H => conjChar h χ₀)) := horb_finite.to_subtype
        let q : H ⧸ H₀ → Set.range (fun h : H => conjChar h χ₀) :=
          Quotient.lift (fun h : H => ⟨conjChar h χ₀, h, rfl⟩) fun a b hab => by
            replace hab : a⁻¹ * b ∈ H₀ := QuotientGroup.leftRel_apply.mp hab
            ext n
            dsimp [H₀, conjChar] at hab ⊢
            have hab' := congrFun hab ⟨a.1⁻¹ * n.1 * a.1, by
              have := hN_norm a⁻¹ n
              simpa using this⟩
            dsimp [conjChar] at hab'
            calc χ₀ ⟨a.1⁻¹ * n.1 * a.1, _⟩
                = χ₀ ⟨(a⁻¹ * b).1⁻¹ * (a.1⁻¹ * n.1 * a.1) * (a⁻¹ * b).1, _⟩ := hab'.symm
              _ = χ₀ ⟨b.1⁻¹ * n.1 * b.1, _⟩ := by
                    congr 1; ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
        have hq_inj : Function.Injective q := by
          intro x y hxy
          induction x using Quotient.inductionOn with | h a =>
          induction y using Quotient.inductionOn with | h b =>
          apply Quotient.sound'
          rw [QuotientGroup.leftRel_apply]
          ext n
          have hxy' := congrFun (congrArg Subtype.val hxy) ⟨a.1 * n.1 * a.1⁻¹, by
            have := hN_norm a n
            simpa using this⟩
          dsimp [q, conjChar] at hxy' ⊢
          calc χ₀ ⟨(a⁻¹ * b).1⁻¹ * n.1 * (a⁻¹ * b).1, _⟩
              = χ₀ ⟨b.1⁻¹ * (a.1 * n.1 * a.1⁻¹) * b.1, _⟩ := by
                  congr 1; ext; simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group
            _ = χ₀ ⟨a.1⁻¹ * (a.1 * n.1 * a.1⁻¹) * a.1, _⟩ := hxy'.symm
            _ = χ₀ n := by congr 1; ext; group
        have : Finite (H ⧸ H₀) := Finite.of_injective q hq_inj
        exact ⟨Nat.card_pos.ne'⟩
      have hH₀_top : H₀ = ⊤ := hconn k H₀ hH₀_fin
      -- Therefore `H` preserves `Vχ`
      have hVχ_inv : ∀ h : H, ∀ w ∈ Vχ, ρ h.1 w ∈ Vχ := by
        intro h w hw n
        have hh0 : h ∈ H₀ := hH₀_top.symm ▸ Subgroup.mem_top h
        have hconj := hconj_mem h χ₀ w hw n
        have heq := congrFun hh0 n
        dsimp [conjChar] at heq
        rw [hconj]
        congr 1
      -- Restrict `H` to `Vχ` and show `[H, H]` acts trivially on `Vχ`
      let ρ_Vχ : H →* Module.End K Vχ :=
        { toFun := fun h => restrictEnd (ρ h.1) (hVχ_inv h)
          map_one' := by ext ⟨w, _⟩; simp [restrictEnd]
          map_mul' := fun a b => by ext ⟨w, _⟩; simp [restrictEnd, map_mul] }
      have : Nontrivial Vχ := Submodule.nontrivial_iff_ne_bot.mpr hVχ_ne
      let dχ := Module.finrank K Vχ
      have hdχ_pos : 0 < dχ := Module.finrank_pos
      -- `χ₀` is a monoid homomorphism `N →* Kˣ` (since `Vχ` is nontrivial)
      have hχ₀_mul : ∀ n₁ n₂ : N, χ₀ (n₁ * n₂) = χ₀ n₁ * χ₀ n₂ := by
        obtain ⟨⟨w, hw⟩, hw_ne⟩ := exists_ne (0 : Vχ)
        have hw_ne' : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
        intro n₁ n₂
        have h1 : ρ (n₁ * n₂).1 w = χ₀ (n₁ * n₂) • w := hw (n₁ * n₂)
        have h2 : ρ (n₁ * n₂).1 w = (χ₀ n₁ * χ₀ n₂) • w := by
          change ρ (n₁.1 * n₂.1) w = _
          rw [map_mul, mul_apply_eq_comp, hw n₂, map_smul, hw n₁, smul_smul, mul_comm]
        exact smul_left_injective K hw_ne' (h1.symm.trans h2)
      have hχ₀_one : χ₀ 1 = 1 := by
        obtain ⟨⟨w, hw⟩, hw_ne⟩ := exists_ne (0 : Vχ)
        have hw_ne' : w ≠ 0 := fun h => hw_ne (Subtype.ext h)
        have h1 : ρ (1 : N).1 w = χ₀ 1 • w := hw 1
        have h2 : ρ (1 : N).1 w = (1 : K) • w := by simp
        exact smul_left_injective K hw_ne' (h1.symm.trans h2)
      -- For `h₁, h₂ : H`, `det (ρ_Vχ ⁅h₁, h₂⁆) = 1`, so `(χ₀ ⁅h₁, h₂⁆) ^ dχ = 1`
      have hcomm_pow : ∀ h₁ h₂ : H,
          (χ₀ ⟨h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹, by
            change h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
            rw [Subgroup.derivedSeries_succ]
            exact Subgroup.commutator_mem_commutator h₁.2 h₂.2⟩) ^ dχ = 1 := by
        intro h₁ h₂
        let c_el : N := ⟨h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹, by
          change h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
          rw [Subgroup.derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator h₁.2 h₂.2⟩
        have hact : ρ_Vχ ⟨c_el.1, hNH c_el.2⟩ = χ₀ c_el • 1 := by
          ext ⟨w, hw⟩
          exact hw c_el
        have hdet1 : LinearMap.det (ρ_Vχ ⟨c_el.1, hNH c_el.2⟩) = 1 := by
          have hc_eq : (⟨c_el.1, hNH c_el.2⟩ : H) = h₁ * h₂ * h₁⁻¹ * h₂⁻¹ := by
            ext; rfl
          rw [hc_eq]
          simp only [map_mul]
          have hd1 : LinearMap.det (ρ_Vχ h₁) * LinearMap.det (ρ_Vχ h₁⁻¹) = 1 := by
            rw [← map_mul LinearMap.det, ← map_mul, mul_inv_cancel, map_one, map_one]
          have hd2 : LinearMap.det (ρ_Vχ h₂) * LinearMap.det (ρ_Vχ h₂⁻¹) = 1 := by
            rw [← map_mul LinearMap.det, ← map_mul, mul_inv_cancel, map_one, map_one]
          calc LinearMap.det (ρ_Vχ h₁) * LinearMap.det (ρ_Vχ h₂) *
                LinearMap.det (ρ_Vχ h₁⁻¹) * LinearMap.det (ρ_Vχ h₂⁻¹)
              = (LinearMap.det (ρ_Vχ h₁) * LinearMap.det (ρ_Vχ h₁⁻¹)) *
                (LinearMap.det (ρ_Vχ h₂) * LinearMap.det (ρ_Vχ h₂⁻¹)) := by ring
            _ = 1 * 1 := by rw [hd1, hd2]
            _ = 1 := mul_one 1
        rw [hact, LinearMap.det_smul, map_one LinearMap.det, mul_one] at hdet1
        exact hdet1
      -- Fix `h₂ : H`; `h₁ ↦ χ₀ ⁅h₁, h₂⁆` is a homomorphism `H →* Kˣ` with finite image
      have hcomm_triv : ∀ h₁ h₂ : H,
          χ₀ ⟨h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹, by
            change h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
            rw [Subgroup.derivedSeries_succ]
            exact Subgroup.commutator_mem_commutator h₁.2 h₂.2⟩ = 1 := by
        intro h₁ h₂
        let φ_hom : H →* Kˣ :=
          { toFun := fun a =>
              { val := χ₀ ⟨a.1 * h₂.1 * a.1⁻¹ * h₂.1⁻¹, by
                  change a.1 * h₂.1 * a.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
                  rw [Subgroup.derivedSeries_succ]
                  exact Subgroup.commutator_mem_commutator a.2 h₂.2⟩
                inv := χ₀ ⟨h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹, by
                  change h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
                  rw [Subgroup.derivedSeries_succ]
                  exact Subgroup.commutator_mem_commutator h₂.2 a.2⟩
                val_inv := by
                  rw [← hχ₀_mul, ← hχ₀_one]
                  congr 1; ext; simp; group
                inv_val := by
                  rw [← hχ₀_mul, ← hχ₀_one]
                  congr 1; ext; simp; group }
            map_one' := by ext; dsimp; rw [← hχ₀_one]; congr 1; ext; simp
            map_mul' := fun a b => by
              ext
              dsimp
              let cb : N := ⟨b.1 * h₂.1 * b.1⁻¹ * h₂.1⁻¹, by
                change b.1 * h₂.1 * b.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
                rw [Subgroup.derivedSeries_succ]
                exact Subgroup.commutator_mem_commutator b.2 h₂.2⟩
              let ca : N := ⟨a.1 * h₂.1 * a.1⁻¹ * h₂.1⁻¹, by
                change a.1 * h₂.1 * a.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
                rw [Subgroup.derivedSeries_succ]
                exact Subgroup.commutator_mem_commutator a.2 h₂.2⟩
              have heq_conj : χ₀ ⟨a.1 * cb.1 * a.1⁻¹, hN_norm a cb⟩ = χ₀ cb := by
                have hconj := congrFun (hH₀_top.symm ▸ Subgroup.mem_top a⁻¹ : a⁻¹ ∈ H₀) cb
                simpa [conjChar] using hconj
              have hprod_eq : (⟨(a * b).1 * h₂.1 * (a * b).1⁻¹ * h₂.1⁻¹, by
                  change (a * b).1 * h₂.1 * (a * b).1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
                  rw [Subgroup.derivedSeries_succ]
                  exact Subgroup.commutator_mem_commutator (a * b).2 h₂.2⟩ : N) =
                  ⟨a.1 * cb.1 * a.1⁻¹, hN_norm a cb⟩ * ca := by
                ext; simp [cb, ca]; group
              simp only [Subgroup.coe_mul] at hprod_eq
              change χ₀ _ = χ₀ ca * χ₀ cb
              rw [hprod_eq, hχ₀_mul, heq_conj, mul_comm] }
        have hker_fin : φ_hom.ker.FiniteIndex := by
          have : NeZero dχ := ⟨hdχ_pos.ne'⟩
          have : Finite (rootsOfUnity dχ K) := inferInstance
          let ψ : H ⧸ φ_hom.ker → rootsOfUnity dχ K :=
            Quotient.lift (fun a => ⟨φ_hom a, by
              rw [mem_rootsOfUnity]
              ext
              exact hcomm_pow a h₂⟩) fun a b hab => by
              replace hab : a⁻¹ * b ∈ φ_hom.ker := QuotientGroup.leftRel_apply.mp hab
              have h1 := φ_hom.mem_ker.mp hab
              rw [map_mul, map_inv] at h1
              exact Subtype.ext (inv_mul_eq_one.mp h1)
          have hψ_inj : Function.Injective ψ := by
            intro x y hxy
            induction x using Quotient.inductionOn with | h a =>
            induction y using Quotient.inductionOn with | h b =>
            apply Quotient.sound'
            rw [QuotientGroup.leftRel_apply, MonoidHom.mem_ker, map_mul, map_inv]
            have hxy' := congrArg Units.val (congrArg Subtype.val hxy)
            dsimp [ψ] at hxy'
            have hxy'' : φ_hom a = φ_hom b := Units.ext hxy'
            rw [hxy'', inv_mul_cancel]
          have : Finite (H ⧸ φ_hom.ker) := Finite.of_injective ψ hψ_inj
          exact ⟨Nat.card_pos.ne'⟩
        have hker_top : φ_hom.ker = ⊤ := hconn k φ_hom.ker hker_fin
        have hmem : h₁ ∈ φ_hom.ker := hker_top.symm ▸ trivial
        exact congrArg Units.val (φ_hom.mem_ker.mp hmem)
      -- Therefore `ρ_Vχ` has commuting image on `Vχ`
      have hcomm_Vχ : ∀ f ∈ Set.range ρ_Vχ, ∀ g ∈ Set.range ρ_Vχ, Commute f g := by
        rintro _ ⟨h₁, rfl⟩ _ ⟨h₂, rfl⟩
        ext ⟨w, hw⟩
        have hcw := hcomm_triv h₁ h₂
        let c_el : N := ⟨h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹, by
          change h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹ ∈ Subgroup.derivedSeries G (k + 1)
          rw [Subgroup.derivedSeries_succ]
          exact Subgroup.commutator_mem_commutator h₁.2 h₂.2⟩
        have hact : ρ c_el.1 w = w := by
          rw [hw c_el, hcw, one_smul]
        have hmul : h₁.1 * h₂.1 = c_el.1 * (h₂.1 * h₁.1) := by
          change h₁.1 * h₂.1 = (h₁.1 * h₂.1 * h₁.1⁻¹ * h₂.1⁻¹) * (h₂.1 * h₁.1)
          group
        have hw' : ρ (h₂ * h₁).1 w ∈ Vχ := hVχ_inv (h₂ * h₁) w hw
        simp only [mul_apply_eq_comp, ρ_Vχ, restrictEnd, MonoidHom.coe_mk, OneHom.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [← mul_apply_eq_comp, ← map_mul, hmul, map_mul, mul_apply_eq_comp]
        change (ρ c_el.1) (ρ (h₂ * h₁).1 w) = _
        rw [hw' c_el, hcw, one_smul, Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
      obtain ⟨⟨v, hv_Vχ⟩, hv_ne, hv_eig⟩ :=
        commuting_common_eigenvector (Module.finrank K Vχ) (Set.range ρ_Vχ) rfl hcomm_Vχ
      refine ⟨v, fun h0 => hv_ne (Subtype.ext h0), fun g hg => ?_⟩
      obtain ⟨c, hc⟩ := hv_eig (ρ_Vχ ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
      exact ⟨c, congrArg Subtype.val hc⟩
  obtain ⟨m, hm⟩ := Group.IsSolvable.solvable (G := G)
  obtain ⟨v, hv_ne, hv_eig⟩ := haux m 0 (by simpa [zero_add] using hm)
  exact ⟨v, hv_ne, fun g => hv_eig g (by simp [Subgroup.derivedSeries_zero])⟩

/-- **Lie-Kolchin Triangularization Theorem**: A solvable group `G` acting on a
finite-dimensional space `V` over an algebraically closed field `K` whose
derived-series subgroups have no proper finite-index subgroups admits a complete
`G`-invariant flag. -/
theorem lie_kolchin_triangularizable {K G : Type*} [Field K] [IsAlgClosed K]
    [Group G] [Group.IsSolvable G]
    (hconn : ∀ (k : ℕ) (H : Subgroup (Subgroup.derivedSeries G k)), H.FiniteIndex → H = ⊤) :
    ∀ (n : ℕ) {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      (ρ : G →* Module.End K V),
      Module.finrank K V = n →
      HasInvariantFlag (Set.range ρ) := by
  intro n
  induction n with
  | zero =>
    intro V _ _ _ ρ hn
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    refine ⟨fun _ => ⊥, rfl, Subsingleton.elim ⊥ ⊤, fun ⟨i, hi⟩ ⟨j, hj⟩ hij => by omega,
      fun ⟨i, hi⟩ => by simp [show i = 0 by omega],
      fun f _ _ v hv => by simp [Subsingleton.elim (f v) 0]⟩
  | succ n ih =>
    intro V _ _ _ ρ hn
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hn]; omega)
    obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := lie_kolchin_common_eigenvector ρ hconn
    let L : Submodule K V := K ∙ v₀
    have hL_rank : Module.finrank K L = 1 := finrank_span_singleton hv₀_ne
    have hL_inv : ∀ g : G, ∀ v ∈ L, ρ g v ∈ L := by
      intro g v hv
      rw [Submodule.mem_span_singleton] at hv ⊢
      rcases hv with ⟨c, rfl⟩
      obtain ⟨μ, hμ⟩ := hv₀_eig g
      exact ⟨c * μ, by rw [map_smul, hμ, smul_smul]⟩
    let Q := V ⧸ L
    have hQ_rank : Module.finrank K Q = n := by
      have h := Submodule.finrank_quotient_add_finrank L
      change Module.finrank K Q + Module.finrank K L = Module.finrank K V at h
      rw [hn, hL_rank] at h
      omega
    let ρ_Q : G →* Module.End K Q :=
      { toFun := fun g => quotientEnd (ρ g) (hL_inv g)
        map_one' := by
          refine LinearMap.ext fun x => Submodule.Quotient.induction_on L x fun v => ?_
          simp [quotientEnd_mk]
        map_mul' := fun g₁ g₂ => by
          refine LinearMap.ext fun x => Submodule.Quotient.induction_on L x fun v => ?_
          simp [quotientEnd_mk, map_mul] }
    obtain ⟨WQ, hWQ0, hWQt, hWQmono, hWQrank, hWQinv⟩ := ih ρ_Q hQ_rank
    let W : Fin (Module.finrank K V + 1) → Submodule K V := fun i =>
      if hi : i.val = 0 then ⊥
      else (WQ ⟨i.val - 1, by omega⟩).comap L.mkQ
    refine ⟨W, by simp [W], ?_, ?_, ?_, ?_⟩
    · simp only [W, show Module.finrank K V ≠ 0 by omega, ↓reduceDIte]
      have heq : (⟨Module.finrank K V - 1, by omega⟩ : Fin (Module.finrank K Q + 1)) =
          ⟨Module.finrank K Q, Nat.lt_succ_self _⟩ :=
        Fin.ext (by change Module.finrank K V - 1 = Module.finrank K Q; rw [hn, hQ_rank]; omega)
      rw [heq, hWQt, Submodule.comap_top]
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hij
      simp only [Fin.lt_def] at hij
      by_cases hi0 : i = 0
      · subst hi0
        have hj0 : j ≠ 0 := by omega
        simp only [W, ↓reduceDIte, hj0]
        rw [bot_lt_iff_ne_bot]
        intro hbot
        have hv0_mem : v₀ ∈ (WQ ⟨j - 1, by omega⟩).comap L.mkQ := by
          rw [Submodule.mem_comap, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.mem_span_singleton_self v₀)]
          exact Submodule.zero_mem _
        rw [hbot] at hv0_mem
        exact hv₀_ne hv0_mem
      · have hj0 : j ≠ 0 := by omega
        simp only [W, hi0, hj0, ↓reduceDIte]
        have hlt_Q : (⟨i - 1, by omega⟩ : Fin (Module.finrank K Q + 1)) <
            ⟨j - 1, by omega⟩ := by simp; omega
        rw [Submodule.comap_lt_comap_iff_of_surjective L.mkQ_surjective]
        exact hWQmono hlt_Q
    · intro ⟨i, hi⟩
      by_cases hi0 : i = 0
      · simp [W, hi0]
      · have hW : W ⟨i, hi⟩ = (WQ ⟨i - 1, by omega⟩).comap L.mkQ := by simp [W, hi0]
        rw [hW, finrank_comap_mkQ, hWQrank ⟨i - 1, by omega⟩, hL_rank]
        dsimp
        omega
    · rintro _ ⟨g, rfl⟩ ⟨i, hi⟩ v hv
      by_cases hi0 : i = 0
      · simp only [W, hi0, ↓reduceDIte, Submodule.mem_bot] at hv ⊢
        rw [hv, map_zero]
      · simp only [W, hi0, ↓reduceDIte, Submodule.mem_comap, Submodule.mkQ_apply] at hv ⊢
        exact hWQinv (ρ_Q g) ⟨g, rfl⟩ ⟨i - 1, by omega⟩ _ hv

end CommutingAndSolvable

end LieKolchin
