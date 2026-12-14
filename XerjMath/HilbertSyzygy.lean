/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Finsupp.WellFounded

/-!
# Hilbert's Syzygy Theorem (Q779220)

Every finitely generated module `M` over the polynomial ring `k[x_1, ..., x_n]` (over a field `k`)
admits a finite free resolution of length at most `n`:
`0 → F_n → F_{n-1} → ... → F_0 → M → 0`.

We formalize this via Schreyer's theorem on Gröbner bases of submodules of free `R`-modules
`Fin r → MvPolynomial (Fin n) K`, using `IsNoetherianRing (MvPolynomial (Fin n) K)` and
well-founded module monomial orders.
-/

@[expose] public section

namespace HilbertSyzygy

universe u v w

open MvPolynomial

/-! ## Finite free resolutions -/

def HasFiniteFreeResolutionAux (R : Type u) [CommRing R] :
    ∀ (M : Type u) [AddCommGroup M] [Module R M], ℕ → Prop
  | M, _, _, 0 => ∃ r : ℕ, Nonempty ((Fin r → R) ≃ₗ[R] M)
  | M, _, _, n + 1 =>
    ∃ (r : ℕ) (ε : (Fin r → R) →ₗ[R] M),
      Function.Surjective ε ∧ HasFiniteFreeResolutionAux R (LinearMap.ker ε) n

/-- A module `M` over `R` has a finite free resolution of length at most `n` if:
- for `n = 0`, `M` is finitely generated and free (`(Fin r → R) ≃ₗ[R] M`),
- for `n + 1`, there is a surjection `(Fin r → R) →ₗ[R] M` whose kernel has a finite free
  resolution of length at most `n`. -/
def HasFiniteFreeResolution (R : Type u) [CommRing R]
    (M : Type v) [AddCommGroup M] [Module R M] : ℕ → Prop
  | 0 => ∃ r : ℕ, Nonempty ((Fin r → R) ≃ₗ[R] M)
  | n + 1 =>
    ∃ (r : ℕ) (ε : (Fin r → R) →ₗ[R] M),
      Function.Surjective ε ∧ HasFiniteFreeResolutionAux R (LinearMap.ker ε) n

private lemma hasFiniteFreeResolutionAux_equiv {R : Type u} [CommRing R]
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : ∀ {n : ℕ},
    HasFiniteFreeResolutionAux R M n → HasFiniteFreeResolutionAux R N n
  | 0, ⟨r, ⟨f⟩⟩ => ⟨r, ⟨f.trans e⟩⟩
  | n + 1, ⟨r, ε, hε, hker⟩ => by
    refine ⟨r, e.toLinearMap.comp ε, e.surjective.comp hε, ?_⟩
    have hkerEq : LinearMap.ker ε = LinearMap.ker (e.toLinearMap.comp ε) := by
      ext x; simp [LinearMap.mem_ker]
    exact hasFiniteFreeResolutionAux_equiv (LinearEquiv.ofEq _ _ hkerEq) hker

private lemma hasFiniteFreeResolution_equiv {R : Type u} [CommRing R]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) : ∀ {n : ℕ}, HasFiniteFreeResolution R M n → HasFiniteFreeResolution R N n
  | 0, ⟨r, ⟨f⟩⟩ => ⟨r, ⟨f.trans e⟩⟩
  | n + 1, ⟨r, ε, hε, hker⟩ => by
    refine ⟨r, e.toLinearMap.comp ε, e.surjective.comp hε, ?_⟩
    have hkerEq : LinearMap.ker ε = LinearMap.ker (e.toLinearMap.comp ε) := by
      ext x; simp [LinearMap.mem_ker]
    exact hasFiniteFreeResolutionAux_equiv (LinearEquiv.ofEq _ _ hkerEq) hker

private lemma hasFiniteFreeResolutionAux_step {R : Type u} [CommRing R] :
    ∀ (k : ℕ) (M : Type u) [AddCommGroup M] [Module R M],
      HasFiniteFreeResolutionAux R M k → HasFiniteFreeResolutionAux R M (k + 1)
  | 0, M, _, _, ⟨r, ⟨f⟩⟩ => by
    refine ⟨r, f.toLinearMap, f.surjective, 0, ⟨?_⟩⟩
    refine LinearEquiv.ofBijective (0 : (Fin 0 → R) →ₗ[R] LinearMap.ker f.toLinearMap) ?_
    constructor
    · intro x y _; ext i; exact Fin.elim0 i
    · rintro ⟨x, hx⟩
      refine ⟨0, Subtype.ext ?_⟩
      rw [LinearMap.mem_ker] at hx
      exact (f.injective (hx.trans (map_zero f).symm)).symm
  | k + 1, M, _, _, ⟨r, ε, hε, hker⟩ =>
    ⟨r, ε, hε, hasFiniteFreeResolutionAux_step k (LinearMap.ker ε) hker⟩

/-- Monotonicity of finite free resolution length (same-universe helper). -/
private lemma hasFiniteFreeResolutionAux_mono {R : Type u} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M] {m n : ℕ} (hmn : m ≤ n) :
    HasFiniteFreeResolutionAux R M m → HasFiniteFreeResolutionAux R M n := by
  induction hmn with
  | refl => exact id
  | @step k _ ih => exact fun hm => hasFiniteFreeResolutionAux_step k M (ih hm)

/-- Monotonicity of finite free resolution length: a resolution of length `≤ m` gives one of
length `≤ n` for any `m ≤ n`. -/
theorem HasFiniteFreeResolution.mono {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {m n : ℕ} (hmn : m ≤ n) :
    HasFiniteFreeResolution R M m → HasFiniteFreeResolution R M n := by
  induction hmn with
  | refl => exact id
  | @step k _ ih =>
    intro hm
    have hk := ih hm
    clear hm ih
    cases k with
    | zero =>
      obtain ⟨r, ⟨f⟩⟩ := hk
      refine ⟨r, f.toLinearMap, f.surjective, 0, ⟨?_⟩⟩
      refine LinearEquiv.ofBijective (0 : (Fin 0 → R) →ₗ[R] LinearMap.ker f.toLinearMap) ?_
      constructor
      · intro x y _; ext i; exact Fin.elim0 i
      · rintro ⟨x, hx⟩
        refine ⟨0, Subtype.ext ?_⟩
        rw [LinearMap.mem_ker] at hx
        exact (f.injective (hx.trans (map_zero f).symm)).symm
    | succ k =>
      obtain ⟨r, ε, hε, hker⟩ := hk
      exact ⟨r, ε, hε, hasFiniteFreeResolutionAux_mono (Nat.le_succ k) hker⟩

private lemma exists_exact_free_resolution_aux {R : Type u} [CommRing R]
    {M : Type u} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFiniteFreeResolutionAux R M n) :
    ∃ (ranks : Fin (n + 1) → ℕ)
      (ε : (Fin (ranks 0) → R) →ₗ[R] M)
      (d : (i : Fin n) → (Fin (ranks i.succ) → R) →ₗ[R] (Fin (ranks i.castSucc) → R)),
      Function.Surjective ε ∧
      (n = 0 → Function.Injective ε) ∧
      (∀ hn : 0 < n, LinearMap.ker ε = LinearMap.range (d ⟨0, hn⟩)) ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        LinearMap.ker (d ⟨i, Nat.lt_of_succ_lt hi⟩) = LinearMap.range (d ⟨i + 1, hi⟩)) ∧
      (∀ hn : 0 < n, Function.Injective (d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  induction n generalizing M with
  | zero =>
    obtain ⟨r, ⟨f⟩⟩ := h
    exact ⟨fun _ => r, f.toLinearMap, fun i => Fin.elim0 i, f.surjective,
      fun _ => f.injective, fun hn => absurd hn (Nat.lt_irrefl 0),
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun hn => absurd hn (Nat.lt_irrefl 0)⟩
  | succ n ih =>
    obtain ⟨r₀, ε₀, hε₀, hker⟩ := h
    obtain ⟨ranks', ε', d', hε'surj, hε'inj, hker0', hexact', hinj'⟩ := ih hker
    let ranks : Fin (n + 2) → ℕ := Fin.cons r₀ ranks'
    let inc : LinearMap.ker ε₀ →ₗ[R] (Fin r₀ → R) := (LinearMap.ker ε₀).subtype
    let d₀ : (Fin (ranks' 0) → R) →ₗ[R] (Fin r₀ → R) := inc.comp ε'
    let d : (i : Fin (n + 1)) → (Fin (ranks i.succ) → R) →ₗ[R] (Fin (ranks i.castSucc) → R) :=
      Fin.cons d₀ d'
    refine ⟨ranks, ε₀, d, hε₀, fun h0 => absurd h0 (Nat.succ_ne_zero n), ?_, ?_, ?_⟩
    · intro _
      ext x
      dsimp only [d, ranks, Fin.cons_zero]
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hε'surj ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      · rintro ⟨y, rfl⟩
        exact (ε' y).2
    · intro i hi
      cases i with
      | zero =>
        have hn : 0 < n := Nat.lt_of_succ_lt_succ hi
        change LinearMap.ker d₀ = LinearMap.range (d' ⟨0, hn⟩)
        have hker_d0 : LinearMap.ker d₀ = LinearMap.ker ε' := by
          ext x
          simp [d₀, inc, LinearMap.mem_ker]
        rw [hker_d0]
        exact hker0' hn
      | succ i =>
        have hi' : i + 1 < n := Nat.lt_of_succ_lt_succ hi
        exact hexact' i hi'
    · intro _
      cases n with
      | zero =>
        change Function.Injective d₀
        exact Subtype.val_injective.comp (hε'inj rfl)
      | succ k =>
        exact hinj' (Nat.succ_pos k)

/-- Unpacking `HasFiniteFreeResolution R M n` into an explicit exact sequence of finitely
generated free `R`-modules `0 → F_n → ... → F_0 → M → 0`. -/
theorem exists_exact_free_resolution {R : Type u} [CommRing R]
    {M : Type v} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFiniteFreeResolution R M n) :
    ∃ (ranks : Fin (n + 1) → ℕ)
      (ε : (Fin (ranks 0) → R) →ₗ[R] M)
      (d : (i : Fin n) → (Fin (ranks i.succ) → R) →ₗ[R] (Fin (ranks i.castSucc) → R)),
      Function.Surjective ε ∧
      (n = 0 → Function.Injective ε) ∧
      (∀ hn : 0 < n, LinearMap.ker ε = LinearMap.range (d ⟨0, hn⟩)) ∧
      (∀ (i : ℕ) (hi : i + 1 < n),
        LinearMap.ker (d ⟨i, Nat.lt_of_succ_lt hi⟩) = LinearMap.range (d ⟨i + 1, hi⟩)) ∧
      (∀ hn : 0 < n, Function.Injective (d ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩)) := by
  cases n with
  | zero =>
    obtain ⟨r, ⟨f⟩⟩ := h
    exact ⟨fun _ => r, f.toLinearMap, fun i => Fin.elim0 i, f.surjective,
      fun _ => f.injective, fun hn => absurd hn (Nat.lt_irrefl 0),
      fun _ hi => absurd hi (Nat.not_lt_zero _), fun hn => absurd hn (Nat.lt_irrefl 0)⟩
  | succ n =>
    obtain ⟨r₀, ε₀, hε₀, hker⟩ := h
    obtain ⟨ranks', ε', d', hε'surj, hε'inj, hker0', hexact', hinj'⟩ :=
      exists_exact_free_resolution_aux hker
    let ranks : Fin (n + 2) → ℕ := Fin.cons r₀ ranks'
    let inc : LinearMap.ker ε₀ →ₗ[R] (Fin r₀ → R) := (LinearMap.ker ε₀).subtype
    let d₀ : (Fin (ranks' 0) → R) →ₗ[R] (Fin r₀ → R) := inc.comp ε'
    let d : (i : Fin (n + 1)) → (Fin (ranks i.succ) → R) →ₗ[R] (Fin (ranks i.castSucc) → R) :=
      Fin.cons d₀ d'
    refine ⟨ranks, ε₀, d, hε₀, fun h0 => absurd h0 (Nat.succ_ne_zero n), ?_, ?_, ?_⟩
    · intro _
      ext x
      dsimp only [d, ranks, Fin.cons_zero]
      constructor
      · intro hx
        obtain ⟨y, hy⟩ := hε'surj ⟨x, hx⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      · rintro ⟨y, rfl⟩
        exact (ε' y).2
    · intro i hi
      cases i with
      | zero =>
        have hn : 0 < n := Nat.lt_of_succ_lt_succ hi
        change LinearMap.ker d₀ = LinearMap.range (d' ⟨0, hn⟩)
        have hker_d0 : LinearMap.ker d₀ = LinearMap.ker ε' := by
          ext x
          simp [d₀, inc, LinearMap.mem_ker]
        rw [hker_d0]
        exact hker0' hn
      | succ i =>
        have hi' : i + 1 < n := Nat.lt_of_succ_lt_succ hi
        exact hexact' i hi'
    · intro _
      cases n with
      | zero =>
        change Function.Injective d₀
        exact Subtype.val_injective.comp (hε'inj rfl)
      | succ k =>
        exact hinj' (Nat.succ_pos k)

/-! ## Monomial module orders -/

section MonomialModule

variable {n r : ℕ} {K : Type*} [Field K]

/-- Coefficient of `(m, a)` in `f : Fin r → MvPolynomial (Fin n) K`. -/
noncomputable def termCoeff (f : Fin r → MvPolynomial (Fin n) K)
    (p : (Fin n →₀ ℕ) × Fin r) : K :=
  (f p.2).coeff p.1

/-- Support of `f : Fin r → MvPolynomial (Fin n) K` as a finite set of `(monomial, component)`. -/
noncomputable def modSupport (f : Fin r → MvPolynomial (Fin n) K) :
    Finset ((Fin n →₀ ℕ) × Fin r) := by
  classical
  exact Finset.univ.biUnion fun a =>
    (f a).support.map ⟨fun m => (m, a), fun _ _ h => (Prod.ext_iff.mp h).1⟩

private lemma mem_modSupport_iff (f : Fin r → MvPolynomial (Fin n) K)
    (p : (Fin n →₀ ℕ) × Fin r) :
    p ∈ modSupport f ↔ termCoeff f p ≠ 0 := by
  classical
  simp only [modSupport, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
    true_and, MvPolynomial.mem_support_iff, termCoeff]
  constructor
  · rintro ⟨a, m, hm, rfl⟩; exact hm
  · intro hp; exact ⟨p.2, p.1, hp, rfl⟩

lemma modSupport_eq_empty_iff (f : Fin r → MvPolynomial (Fin n) K) :
    modSupport f = ∅ ↔ f = 0 := by
  constructor
  · intro h
    ext a m
    by_contra hc
    have hmem : (m, a) ∈ modSupport f := (mem_modSupport_iff f (m, a)).mpr hc
    rw [h] at hmem
    exact Finset.notMem_empty _ hmem
  · rintro rfl
    ext p
    simp [mem_modSupport_iff, termCoeff]

private lemma termCoeff_zero (p : (Fin n →₀ ℕ) × Fin r) :
    termCoeff (0 : Fin r → MvPolynomial (Fin n) K) p = 0 := by
  simp [termCoeff]

private lemma termCoeff_add (f g : Fin r → MvPolynomial (Fin n) K)
    (p : (Fin n →₀ ℕ) × Fin r) :
    termCoeff (f + g) p = termCoeff f p + termCoeff g p := by
  simp [termCoeff]

private lemma termCoeff_sub (f g : Fin r → MvPolynomial (Fin n) K)
    (p : (Fin n →₀ ℕ) × Fin r) :
    termCoeff (f - g) p = termCoeff f p - termCoeff g p := by
  simp [termCoeff]

private lemma termCoeff_monomial_smul (u : Fin n →₀ ℕ) (c : K)
    (f : Fin r → MvPolynomial (Fin n) K) (p : (Fin n →₀ ℕ) × Fin r) :
    termCoeff ((MvPolynomial.monomial u c) • f) p =
      if u ≤ p.1 then c * termCoeff f (p.1 - u, p.2) else 0 := by
  classical
  simp only [termCoeff, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_monomial_mul']

/-- A well-founded module monomial order on `(Fin n →₀ ℕ) × Fin r`. -/
structure ModOrder (n r : ℕ) where
  /-- Strict comparison on module monomials. -/
  lt : (Fin n →₀ ℕ) × Fin r → (Fin n →₀ ℕ) × Fin r → Prop
  /-- Strict total order property. -/
  isStrictTotalOrder : IsStrictTotalOrder ((Fin n →₀ ℕ) × Fin r) lt
  /-- Well-foundedness of `lt`. -/
  wf : WellFounded lt
  /-- Compatibility with monomial translation. -/
  add_left : ∀ u p₁ p₂, lt p₁ p₂ → lt (u + p₁.1, p₁.2) (u + p₂.1, p₂.2)

private lemma modOrder_irrefl (O : ModOrder n r) (p : (Fin n →₀ ℕ) × Fin r) : ¬O.lt p p :=
  O.isStrictTotalOrder.irrefl p

private lemma modOrder_trans (O : ModOrder n r) {p₁ p₂ p₃ : (Fin n →₀ ℕ) × Fin r} :
    O.lt p₁ p₂ → O.lt p₂ p₃ → O.lt p₁ p₃ :=
  O.isStrictTotalOrder.trans p₁ p₂ p₃

private lemma modOrder_trichotomous (O : ModOrder n r) (p₁ p₂ : (Fin n →₀ ℕ) × Fin r) :
    O.lt p₁ p₂ ∨ p₁ = p₂ ∨ O.lt p₂ p₁ := by
  by_cases h1 : O.lt p₁ p₂
  · exact Or.inl h1
  · by_cases h2 : O.lt p₂ p₁
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl (O.isStrictTotalOrder.trichotomous p₁ p₂ h1 h2))

/-- Non-strict order associated to `O`. -/
def ModOrder.le (O : ModOrder n r) (p₁ p₂ : (Fin n →₀ ℕ) × Fin r) : Prop :=
  O.lt p₁ p₂ ∨ p₁ = p₂

lemma ModOrder.le_refl (O : ModOrder n r) (p : (Fin n →₀ ℕ) × Fin r) : O.le p p :=
  Or.inr rfl

lemma ModOrder.le_trans (O : ModOrder n r) {p₁ p₂ p₃ : (Fin n →₀ ℕ) × Fin r}
    (h₁ : O.le p₁ p₂) (h₂ : O.le p₂ p₃) : O.le p₁ p₃ := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact Or.inl (modOrder_trans O h₁ h₂)
    · exact Or.inl h₁
  · exact h₂

private lemma ModOrder.lt_of_lt_of_le (O : ModOrder n r) {p₁ p₂ p₃ : (Fin n →₀ ℕ) × Fin r}
    (h₁ : O.lt p₁ p₂) (h₂ : O.le p₂ p₃) : O.lt p₁ p₃ := by
  rcases h₂ with h₂ | rfl
  · exact modOrder_trans O h₁ h₂
  · exact h₁

private lemma ModOrder.lt_of_le_of_lt (O : ModOrder n r) {p₁ p₂ p₃ : (Fin n →₀ ℕ) × Fin r}
    (h₁ : O.le p₁ p₂) (h₂ : O.lt p₂ p₃) : O.lt p₁ p₃ := by
  rcases h₁ with h₁ | rfl
  · exact modOrder_trans O h₁ h₂
  · exact h₂

lemma ModOrder.le_antisymm (O : ModOrder n r) {p₁ p₂ : (Fin n →₀ ℕ) × Fin r}
    (h₁ : O.le p₁ p₂) (h₂ : O.le p₂ p₁) : p₁ = p₂ := by
  rcases h₁ with h₁ | rfl
  · rcases h₂ with h₂ | rfl
    · exact absurd (modOrder_trans O h₁ h₂) (modOrder_irrefl O _)
    · rfl
  · rfl

lemma ModOrder.not_lt_of_le (O : ModOrder n r) {p₁ p₂ : (Fin n →₀ ℕ) × Fin r}
    (h : O.le p₁ p₂) : ¬O.lt p₂ p₁ := by
  rcases h with h | rfl
  · intro h2; exact modOrder_irrefl O _ (modOrder_trans O h h2)
  · exact modOrder_irrefl O _

@[instance_reducible]
noncomputable def modLinearOrder (O : ModOrder n r) :
    LinearOrder ((Fin n →₀ ℕ) × Fin r) := by
  classical
  exact {
    lt := O.lt
    le := O.le
    le_refl := ModOrder.le_refl O
    le_trans := fun _ _ _ => ModOrder.le_trans O
    le_antisymm := fun a b hab hba => by
      rcases hab with hab | rfl
      · exact absurd hba (fun h => ModOrder.not_lt_of_le O (Or.inl hab) (h.elim id (fun heq => by subst heq; exact hab)))
      · rfl
    le_total := fun a b => by
      rcases modOrder_trichotomous O a b with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl h)
    lt_iff_le_not_ge := fun a b => by
      constructor
      · intro hab
        refine ⟨Or.inl hab, fun hba => ?_⟩
        rcases hba with hba | rfl
        · exact ModOrder.not_lt_of_le O (Or.inl hab) hba
        · exact modOrder_irrefl O _ hab
      · rintro ⟨hab | rfl, hba⟩
        · exact hab
        · exact absurd (ModOrder.le_refl O a) hba
    min := fun a b => if O.le a b then a else b
    max := fun a b => if O.le a b then b else a
    min_def := fun _ _ => rfl
    max_def := fun _ _ => rfl
    toDecidableLE := Classical.decRel _
    toDecidableLT := Classical.decRel _
    toDecidableEq := Classical.decEq _ }

/-- Maximum element of a nonempty finite set with respect to `O`. -/
noncomputable def finsetMax (O : ModOrder n r) (s : Finset ((Fin n →₀ ℕ) × Fin r))
    (hs : s.Nonempty) : (Fin n →₀ ℕ) × Fin r :=
  @Finset.max' _ (modLinearOrder O) s hs

lemma finsetMax_mem (O : ModOrder n r) {s : Finset ((Fin n →₀ ℕ) × Fin r)}
    (hs : s.Nonempty) : finsetMax O s hs ∈ s :=
  @Finset.max'_mem _ (modLinearOrder O) s hs

lemma le_finsetMax (O : ModOrder n r) {s : Finset ((Fin n →₀ ℕ) × Fin r)}
    (hs : s.Nonempty) {p : (Fin n →₀ ℕ) × Fin r} (hp : p ∈ s) :
    O.le p (finsetMax O s hs) :=
  @Finset.le_max' _ (modLinearOrder O) s p hp

/-- Leading term of a nonzero element `f : Fin r → MvPolynomial (Fin n) K`. -/
noncomputable def leadTerm (O : ModOrder n r) {f : Fin r → MvPolynomial (Fin n) K}
    (hf : f ≠ 0) : (Fin n →₀ ℕ) × Fin r :=
  finsetMax O (modSupport f)
    (Finset.ne_empty_iff_nonempty.mp (mt (modSupport_eq_empty_iff f).mp hf))

private lemma leadTerm_mem (O : ModOrder n r) {f : Fin r → MvPolynomial (Fin n) K}
    (hf : f ≠ 0) : leadTerm O hf ∈ modSupport f :=
  finsetMax_mem O _

private lemma termCoeff_leadTerm_ne_zero (O : ModOrder n r) {f : Fin r → MvPolynomial (Fin n) K}
    (hf : f ≠ 0) : termCoeff f (leadTerm O hf) ≠ 0 :=
  (mem_modSupport_iff f _).mp (leadTerm_mem O hf)

private lemma le_leadTerm (O : ModOrder n r) {f : Fin r → MvPolynomial (Fin n) K}
    (hf : f ≠ 0) {p : (Fin n →₀ ℕ) × Fin r} (hp : p ∈ modSupport f) :
    O.le p (leadTerm O hf) :=
  le_finsetMax O _ hp

private lemma lt_leadTerm_of_ne (O : ModOrder n r) {f : Fin r → MvPolynomial (Fin n) K}
    (hf : f ≠ 0) {p : (Fin n →₀ ℕ) × Fin r} (hp : p ∈ modSupport f) (hne : p ≠ leadTerm O hf) :
    O.lt p (leadTerm O hf) := by
  rcases le_leadTerm O hf hp with h | h
  · exact h
  · exact absurd h hne

private lemma eq_zero_of_all_lt (O : ModOrder n r) {f : Fin r → MvPolynomial (Fin n) K}
    {bound : (Fin n →₀ ℕ) × Fin r}
    (h : ∀ p, ¬O.lt p bound → termCoeff f p = 0) :
    f = 0 ∨ ∃ hf : f ≠ 0, O.lt (leadTerm O hf) bound := by
  by_cases hf : f = 0
  · exact Or.inl hf
  · refine Or.inr ⟨hf, ?_⟩
    by_contra hlt
    exact termCoeff_leadTerm_ne_zero O hf (h _ hlt)

/-! ## Initial lex order and Schreyer order -/

/-- Lexicographic strict comparison on `Fin n →₀ ℕ` with `0 > 1 > ... > n - 1`. -/
def lexLt (u v : Fin n →₀ ℕ) : Prop :=
  ∃ c : Fin n, (∀ c' : Fin n, c' < c → u c' = v c') ∧ u c < v c

private lemma lexLt_irrefl (u : Fin n →₀ ℕ) : ¬lexLt u u := by
  rintro ⟨c, _, hc⟩; exact Nat.lt_irrefl _ hc

private lemma lexLt_trans {u v w : Fin n →₀ ℕ} (huv : lexLt u v) (hvw : lexLt v w) :
    lexLt u w := by
  obtain ⟨c₁, h₁, hc₁⟩ := huv
  obtain ⟨c₂, h₂, hc₂⟩ := hvw
  rcases lt_trichotomy c₁ c₂ with h | rfl | h
  · refine ⟨c₁, fun c' hc' => (h₁ c' hc').trans (h₂ c' (hc'.trans h)), ?_⟩
    rw [← h₂ c₁ h]; exact hc₁
  · exact ⟨c₁, fun c' hc' => (h₁ c' hc').trans (h₂ c' hc'), hc₁.trans hc₂⟩
  · refine ⟨c₂, fun c' hc' => (h₁ c' (hc'.trans h)).trans (h₂ c' hc'), ?_⟩
    rw [h₁ c₂ h]; exact hc₂

private lemma lexLt_trichotomous (u v : Fin n →₀ ℕ) : lexLt u v ∨ u = v ∨ lexLt v u := by
  by_cases huv : u = v
  · exact Or.inr (Or.inl huv)
  · have hne : (Finset.univ.filter fun c : Fin n => u c ≠ v c).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply huv
      ext c
      by_contra hne'
      have : c ∈ Finset.univ.filter fun c : Fin n => u c ≠ v c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, hne'⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    let c₀ := (Finset.univ.filter fun c : Fin n => u c ≠ v c).min' hne
    have hc₀_mem := Finset.min'_mem _ hne
    have hc₀_ne : u c₀ ≠ v c₀ := (Finset.mem_filter.mp hc₀_mem).2
    have hlt_eq : ∀ c' < c₀, u c' = v c' := by
      intro c' hc'
      by_contra hc'_ne
      have := Finset.min'_le (Finset.univ.filter fun c : Fin n => u c ≠ v c) c'
        (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'_ne⟩)
      exact absurd hc' (not_lt.mpr this)
    rcases lt_trichotomy (u c₀) (v c₀) with h | h | h
    · exact Or.inl ⟨c₀, hlt_eq, h⟩
    · exact absurd h hc₀_ne
    · exact Or.inr (Or.inr ⟨c₀, fun c' hc' => (hlt_eq c' hc').symm, h⟩)

private lemma lexLt_add_left (w u v : Fin n →₀ ℕ) (h : lexLt u v) : lexLt (w + u) (w + v) := by
  obtain ⟨c, heq, hlt⟩ := h
  refine ⟨c, fun c' hc' => ?_, ?_⟩
  · simp [Finsupp.add_apply, heq c' hc']
  · simp [Finsupp.add_apply]; omega

private lemma lexLt_wf (n : ℕ) : WellFounded (lexLt (n := n)) := by
  have himg : Subrelation (lexLt (n := n))
      (InvImage (· < ·) (fun u : Fin n →₀ ℕ => toLex (fun i : Fin n => u i))) := by
    rintro u v ⟨c, heq, hlt⟩
    exact ⟨c, heq, hlt⟩
  exact himg.wf (InvImage.wf _ (wellFounded_lt (α := Lex (Fin n → ℕ))))

/-- Position-over-lex order on `(Fin n →₀ ℕ) × Fin r`. -/
def posOverLexOrder (n r : ℕ) : ModOrder n r where
  lt p₁ p₂ := p₁.2 < p₂.2 ∨ (p₁.2 = p₂.2 ∧ lexLt p₁.1 p₂.1)
  isStrictTotalOrder := {
    irrefl := fun p h => by
      rcases h with h | ⟨_, h⟩
      · exact lt_irrefl _ h
      · exact lexLt_irrefl _ h
    trans := fun p₁ p₂ p₃ h₁ h₂ => by
      rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
      · exact Or.inl (lt_trans h₁ h₂)
      · exact Or.inl (e₂ ▸ h₁)
      · exact Or.inl (e₁.symm ▸ h₂)
      · exact Or.inr ⟨e₁.trans e₂, lexLt_trans h₁ h₂⟩
    trichotomous := fun p₁ p₂ h12 h21 => by
      rcases lt_trichotomy p₁.2 p₂.2 with h | he | h
      · exact absurd (Or.inl h) h12
      · rcases lexLt_trichotomous p₁.1 p₂.1 with hl | hel | hl
        · exact absurd (Or.inr ⟨he, hl⟩) h12
        · exact Prod.ext hel he
        · exact absurd (Or.inr ⟨he.symm, hl⟩) h21
      · exact absurd (Or.inl h) h21 }
  wf := by
    have himg : Subrelation (fun p₁ p₂ : (Fin n →₀ ℕ) × Fin r =>
        p₁.2 < p₂.2 ∨ (p₁.2 = p₂.2 ∧ lexLt p₁.1 p₂.1))
        (InvImage (Prod.Lex (· < ·) lexLt) (fun p => (p.2, p.1))) := by
      rintro ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ (h | ⟨rfl, h⟩)
      · exact Prod.Lex.left _ _ h
      · exact Prod.Lex.right _ h
    exact himg.wf (InvImage.wf _ (WellFounded.prod_lex (Finite.wellFounded_of_trans_of_irrefl _) (lexLt_wf n)))
  add_left := fun u p₁ p₂ h => by
    rcases h with h | ⟨e, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, lexLt_add_left u _ _ h⟩

/-- Schreyer monomial order on `(Fin n →₀ ℕ) × Fin s` induced by `O`, leading monomials `m`,
and leading components `a`. -/
def schreyerOrder (O : ModOrder n r) {s : ℕ}
    (m : Fin s → (Fin n →₀ ℕ)) (a : Fin s → Fin r) : ModOrder n s where
  lt p₁ p₂ := O.lt (p₁.1 + m p₁.2, a p₁.2) (p₂.1 + m p₂.2, a p₂.2) ∨
    ((p₁.1 + m p₁.2, a p₁.2) = (p₂.1 + m p₂.2, a p₂.2) ∧ p₂.2 < p₁.2)
  isStrictTotalOrder := {
    irrefl := fun p h => by
      rcases h with h | ⟨_, h⟩
      · exact modOrder_irrefl O _ h
      · exact lt_irrefl _ h
    trans := fun p₁ p₂ p₃ h₁ h₂ => by
      rcases h₁ with h₁ | ⟨e₁, h₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, h₂⟩
      · exact Or.inl (modOrder_trans O h₁ h₂)
      · exact Or.inl (e₂ ▸ h₁)
      · exact Or.inl (e₁.symm ▸ h₂)
      · exact Or.inr ⟨e₁.trans e₂, lt_trans h₂ h₁⟩
    trichotomous := fun p₁ p₂ h12 h21 => by
      rcases modOrder_trichotomous O (p₁.1 + m p₁.2, a p₁.2) (p₂.1 + m p₂.2, a p₂.2) with h | he | h
      · exact absurd (Or.inl h) h12
      · rcases lt_trichotomy p₂.2 p₁.2 with hl | hel | hl
        · exact absurd (Or.inr ⟨he, hl⟩) h12
        · have he1 : p₁.1 + m p₁.2 = p₂.1 + m p₂.2 := (Prod.ext_iff.mp he).1
          rw [hel] at he1
          exact Prod.ext (add_right_cancel he1) hel.symm
        · exact absurd (Or.inr ⟨he.symm, hl⟩) h21
      · exact absurd (Or.inl h) h21 }
  wf := by
    have himg : Subrelation (fun p₁ p₂ : (Fin n →₀ ℕ) × Fin s =>
        O.lt (p₁.1 + m p₁.2, a p₁.2) (p₂.1 + m p₂.2, a p₂.2) ∨
          ((p₁.1 + m p₁.2, a p₁.2) = (p₂.1 + m p₂.2, a p₂.2) ∧ p₂.2 < p₁.2))
        (InvImage (Prod.Lex O.lt (fun x y : OrderDual (Fin s) => x < y))
          (fun p => ((p.1 + m p.2, a p.2), OrderDual.toDual p.2))) := by
      rintro p₁ p₂ (h | ⟨he, h⟩)
      · exact Prod.Lex.left _ _ h
      · change Prod.Lex O.lt _ ((p₁.1 + m p₁.2, a p₁.2), OrderDual.toDual p₁.2)
          ((p₂.1 + m p₂.2, a p₂.2), OrderDual.toDual p₂.2)
        rw [he]
        exact Prod.Lex.right _ h
    exact himg.wf (InvImage.wf _ (WellFounded.prod_lex O.wf (Finite.wellFounded_of_trans_of_irrefl _)))
  add_left := fun u p₁ p₂ h => by
    rcases h with h | ⟨he, h⟩
    · refine Or.inl ?_
      simpa only [add_assoc] using O.add_left u _ _ h
    · refine Or.inr ⟨?_, h⟩
      have h1 : p₁.1 + m p₁.2 = p₂.1 + m p₂.2 := (Prod.ext_iff.mp he).1
      have h2 : a p₁.2 = a p₂.2 := (Prod.ext_iff.mp he).2
      exact Prod.ext (by simp only [add_assoc, h1]) h2

/-! ## Division algorithm and Gröbner bases -/

/-- A Gröbner basis of a submodule `N ⊆ (Fin r → MvPolynomial (Fin n) K)` with respect to `O`
is a finite family `g : Fin s → (Fin r → MvPolynomial (Fin n) K)` of nonzero elements of `N`
whose leading terms divide the leading term of every nonzero element of `N`. -/
def IsGroebnerBasis (O : ModOrder n r)
    (N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K))
    {s : ℕ} (g : Fin s → (Fin r → MvPolynomial (Fin n) K)) : Prop :=
  (∀ i, g i ∈ N) ∧
  (∃ hg : ∀ i, g i ≠ 0,
    ∀ h ∈ N, ∀ hh : h ≠ 0,
      ∃ i, (leadTerm O (hg i)).2 = (leadTerm O hh).2 ∧ (leadTerm O (hg i)).1 ≤ (leadTerm O hh).1)

private lemma termCoeff_monomial_smul_of_le (O : ModOrder n r)
    (u : Fin n →₀ ℕ) (c : K) {f : Fin r → MvPolynomial (Fin n) K} (hf : f ≠ 0) :
    ∀ p, termCoeff ((MvPolynomial.monomial u c) • f) p ≠ 0 →
      O.le p (u + (leadTerm O hf).1, (leadTerm O hf).2) := by
  intro p hp
  rw [termCoeff_monomial_smul] at hp
  split_ifs at hp with hu
  · have hmem : (p.1 - u, p.2) ∈ modSupport f :=
      (mem_modSupport_iff f _).mpr (fun h0 => hp (by simp [h0]))
    have hle := le_leadTerm O hf hmem
    rcases hle with hlt | heq
    · refine Or.inl ?_
      have h1 := O.add_left u (p.1 - u, p.2) (leadTerm O hf) hlt
      simpa only [add_tsub_cancel_of_le hu] using h1
    · have h1 := congrArg Prod.fst heq
      have h2 := congrArg Prod.snd heq
      dsimp at h1 h2
      exact Or.inr (Prod.ext (by rw [← h1, add_tsub_cancel_of_le hu]) h2)
  · exact absurd rfl hp

private lemma div_of_groebnerBasis (O : ModOrder n r)
    {N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)}
    {s : ℕ} {g : Fin s → (Fin r → MvPolynomial (Fin n) K)}
    (hgb : IsGroebnerBasis O N g) (hg : ∀ i, g i ≠ 0) :
    ∀ f ∈ N, ∀ hf : f ≠ 0,
      ∃ q : Fin s → MvPolynomial (Fin n) K,
        f = ∑ i, q i • g i ∧
        ∀ i u, u ∈ (q i).support →
          O.le (u + (leadTerm O (hg i)).1, (leadTerm O (hg i)).2) (leadTerm O hf) := by
  have hmain : ∀ p : (Fin n →₀ ℕ) × Fin r,
      ∀ f ∈ N, ∀ hf : f ≠ 0, leadTerm O hf = p →
        ∃ q : Fin s → MvPolynomial (Fin n) K,
          f = ∑ i, q i • g i ∧
          ∀ i u, u ∈ (q i).support →
            O.le (u + (leadTerm O (hg i)).1, (leadTerm O (hg i)).2) p := by
    intro p
    induction p using O.wf.induction with
    | h p ih =>
      intro f hfN hf hp
      obtain ⟨hN, _, hdiv⟩ := hgb
      obtain ⟨i₀, ha_eq, hm_le⟩ := hdiv f hfN hf
      rw [hp] at ha_eq hm_le
      let u₀ : Fin n →₀ ℕ := p.1 - (leadTerm O (hg i₀)).1
      have hu₀ : u₀ + (leadTerm O (hg i₀)).1 = p.1 := tsub_add_cancel_of_le hm_le
      let c₀ : K := termCoeff f p / termCoeff (g i₀) (leadTerm O (hg i₀))
      let f' := f - (MvPolynomial.monomial u₀ c₀) • g i₀
      have hf'N : f' ∈ N := N.sub_mem hfN (N.smul_mem _ (hN i₀))
      have hf'_lt : f' = 0 ∨ ∃ hf' : f' ≠ 0, O.lt (leadTerm O hf') p := by
        apply eq_zero_of_all_lt O
        intro x hx
        rw [termCoeff_sub]
        by_cases hxp : x = p
        · rw [hxp]
          have h1 : termCoeff ((MvPolynomial.monomial u₀ c₀) • g i₀) p =
              c₀ * termCoeff (g i₀) (leadTerm O (hg i₀)) := by
            rw [termCoeff_monomial_smul]
            split_ifs with hle
            · have h1 : (p.1 - u₀, p.2) = leadTerm O (hg i₀) :=
                Prod.ext (tsub_eq_of_eq_add_rev hu₀.symm) ha_eq.symm
              exact congrArg (fun q => c₀ * termCoeff (g i₀) q) h1
            · exact absurd (tsub_le_self : u₀ ≤ p.1) hle
          rw [h1, div_mul_cancel₀ _ (termCoeff_leadTerm_ne_zero O (hg i₀)), sub_self]
        · have hfx : termCoeff f x = 0 := by
            by_contra hne
            have hle := le_leadTerm O hf ((mem_modSupport_iff f x).mpr hne)
            rw [hp] at hle
            rcases hle with hlt | heq
            · exact hx hlt
            · exact hxp heq
          have hgx : termCoeff ((MvPolynomial.monomial u₀ c₀) • g i₀) x = 0 := by
            by_contra hne
            have hle := termCoeff_monomial_smul_of_le O u₀ c₀ (hg i₀) x hne
            have hbound : (u₀ + (leadTerm O (hg i₀)).1, (leadTerm O (hg i₀)).2) = p :=
              Prod.ext hu₀ ha_eq
            rw [hbound] at hle
            rcases hle with hlt | heq
            · exact hx hlt
            · exact hxp heq
          rw [hfx, hgx, sub_zero]
      rcases hf'_lt with hf'0 | ⟨hf', hlt⟩
      · refine ⟨Pi.single i₀ (MvPolynomial.monomial u₀ c₀), ?_, ?_⟩
        · simp
          exact sub_eq_zero.mp hf'0
        · intro i u hu
          classical
          by_cases hi : i = i₀
          · subst hi
            simp only [Pi.single_eq_same, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hu
            split_ifs at hu with hu_eq
            · subst hu_eq
              exact Or.inr (Prod.ext hu₀ ha_eq)
            · exact absurd rfl hu
          · simp only [Pi.single_eq_of_ne hi, MvPolynomial.support_zero, Finset.notMem_empty] at hu
      · obtain ⟨q', hq'eq, hq'deg⟩ := ih (leadTerm O hf') hlt f' hf'N hf' rfl
        refine ⟨q' + Pi.single i₀ (MvPolynomial.monomial u₀ c₀), ?_, ?_⟩
        · simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hq'eq]
          rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
            (fun h => absurd (Finset.mem_univ _) h)]
          simp [f']
        · intro i u hu
          classical
          have hu' : u ∈ (q' i).support ∨
              u ∈ (Pi.single (M := fun _ : Fin s => MvPolynomial (Fin n) K) i₀
                (MvPolynomial.monomial u₀ c₀) i).support := by
            rw [Pi.add_apply] at hu
            exact Finset.mem_union.mp (Finsupp.support_add hu)
          rcases hu' with hu1 | hu2
          · exact Or.inl (O.lt_of_le_of_lt (hq'deg i u hu1) hlt)
          · by_cases hi : i = i₀
            · subst hi
              simp only [Pi.single_eq_same, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hu2
              split_ifs at hu2 with hu_eq
              · subst hu_eq; exact Or.inr (Prod.ext hu₀ ha_eq)
              · exact absurd rfl hu2
            · simp only [Pi.single_eq_of_ne hi, MvPolynomial.support_zero, Finset.notMem_empty] at hu2
  exact fun f hfN hf => hmain (leadTerm O hf) f hfN hf rfl

private lemma span_eq_of_groebnerBasis (O : ModOrder n r)
    {N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)}
    {s : ℕ} {g : Fin s → (Fin r → MvPolynomial (Fin n) K)}
    (hgb : IsGroebnerBasis O N g) :
    Submodule.span (MvPolynomial (Fin n) K) (Set.range g) = N := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hgb.1 i
  · intro f hfN
    by_cases hf : f = 0
    · subst hf; exact Submodule.zero_mem _
    · obtain ⟨hg, _⟩ := hgb.2
      obtain ⟨q, hq, _⟩ := div_of_groebnerBasis O hgb hg f hfN hf
      rw [hq]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_groebnerBasis (O : ModOrder n r)
    (N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)) :
    ∃ (s : ℕ) (g : Fin s → (Fin r → MvPolynomial (Fin n) K)), IsGroebnerBasis O N g := by
  classical
  let mon (p : (Fin n →₀ ℕ) × Fin r) : Fin r → MvPolynomial (Fin n) K :=
    fun a => if a = p.2 then MvPolynomial.monomial p.1 1 else 0
  let S : Set (Fin r → MvPolynomial (Fin n) K) :=
    {x | ∃ (h : Fin r → MvPolynomial (Fin n) K) (hh : h ∈ N) (hne : h ≠ 0),
      x = mon (leadTerm O hne)}
  let M : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K) :=
    Submodule.span (MvPolynomial (Fin n) K) S
  have hnoeth : IsNoetherian (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K) :=
    isNoetherian_pi
  have hfg : M.FG := IsNoetherian.noetherian M
  obtain ⟨T, hT⟩ := hfg
  have hTsub : ∀ t : T, ∃ U : Finset (Fin r → MvPolynomial (Fin n) K),
      (↑U : Set (Fin r → MvPolynomial (Fin n) K)) ⊆ S ∧
      t.1 ∈ Submodule.span (MvPolynomial (Fin n) K) (U : Set (Fin r → MvPolynomial (Fin n) K)) := by
    intro t
    have hM : t.1 ∈ Submodule.span (MvPolynomial (Fin n) K) S := by
      change t.1 ∈ M
      rw [← hT]
      exact Submodule.subset_span t.2
    exact Submodule.mem_span_finite_of_mem_span hM
  choose U hUS hUt using hTsub
  let T' : Finset (Fin r → MvPolynomial (Fin n) K) := T.attach.biUnion U
  have hT'sub : (↑T' : Set (Fin r → MvPolynomial (Fin n) K)) ⊆ S := by
    intro x hx
    simp only [T', Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.mem_iUnion,
      Subtype.exists] at hx
    obtain ⟨t, ht, _, hxt⟩ := hx
    exact hUS ⟨t, ht⟩ hxt
  have hT'span : Submodule.span (MvPolynomial (Fin n) K) (T' : Set (Fin r → MvPolynomial (Fin n) K)) = M := by
    apply le_antisymm
    · rw [Submodule.span_le]
      exact hT'sub.trans Submodule.subset_span
    · rw [← hT, Submodule.span_le]
      intro t ht
      exact Submodule.span_mono (Finset.subset_biUnion_of_mem U (Finset.mem_attach T ⟨t, ht⟩)) (hUt ⟨t, ht⟩)
  let e := T'.equivFin
  have hchoose : ∀ i : Fin T'.card, ∃ h : Fin r → MvPolynomial (Fin n) K,
      ∃ (_ : h ∈ N) (hne : h ≠ 0), (e.symm i).1 = mon (leadTerm O hne) :=
    fun i => hT'sub (e.symm i).2
  choose g hgN hgne hgeq using hchoose
  refine ⟨T'.card, g, hgN, hgne, ?_⟩
  intro h hhN hhne
  have hmon_mem : mon (leadTerm O hhne) ∈ M :=
    Submodule.subset_span ⟨h, hhN, hhne, rfl⟩
  rw [← hT'span] at hmon_mem
  have hrange : Set.range (fun i : Fin T'.card => mon (leadTerm O (hgne i))) =
      (T' : Set (Fin r → MvPolynomial (Fin n) K)) := by
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; rw [← hgeq i]; exact (e.symm i).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by rw [← hgeq]; simp⟩
  have hmem_span : mon (leadTerm O hhne) ∈
      Submodule.span (MvPolynomial (Fin n) K) (Set.range fun i : Fin T'.card => mon (leadTerm O (hgne i))) := by
    rw [hrange]; exact hmon_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  obtain ⟨q, hq⟩ := hmem_span
  have hcoeff1 : termCoeff (mon (leadTerm O hhne)) (leadTerm O hhne) = 1 := by
    simp [mon, termCoeff, MvPolynomial.coeff_monomial]
  have hcoeff_sum : termCoeff (∑ i, q i • mon (leadTerm O (hgne i))) (leadTerm O hhne) =
      ∑ i, termCoeff (q i • mon (leadTerm O (hgne i))) (leadTerm O hhne) := by
    simp [termCoeff, Finset.sum_apply]
  rw [← hq, hcoeff_sum] at hcoeff1
  have hne_term : ∃ i, termCoeff (q i • mon (leadTerm O (hgne i))) (leadTerm O hhne) ≠ 0 := by
    by_contra hall
    push Not at hall
    simp [hall] at hcoeff1
  obtain ⟨i, hi⟩ := hne_term
  refine ⟨i, ?_, ?_⟩
  · by_contra hne_a
    apply hi
    simp [mon, termCoeff, Pi.smul_apply, smul_eq_mul, Ne.symm hne_a]
  · by_contra hnot_le
    apply hi
    simp only [mon, termCoeff, Pi.smul_apply, smul_eq_mul, mul_ite, mul_zero]
    split_ifs with ha
    · rw [MvPolynomial.coeff_mul_monomial']
      simp [hnot_le]
    · rfl

private lemma exists_minimal_sorted_groebnerBasis (O : ModOrder n r)
    (N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)) :
    ∃ (s : ℕ) (g : Fin s → (Fin r → MvPolynomial (Fin n) K)) (hg : ∀ i, g i ≠ 0),
      IsGroebnerBasis O N g ∧
      (∀ i j : Fin s, i ≠ j → (leadTerm O (hg i)).2 = (leadTerm O (hg j)).2 →
        ¬((leadTerm O (hg j)).1 ≤ (leadTerm O (hg i)).1)) ∧
      (∀ i j : Fin s, i < j → ¬lexLt (leadTerm O (hg i)).1 (leadTerm O (hg j)).1) := by
  classical
  obtain ⟨s₀, g₀, hgb₀⟩ := exists_groebnerBasis O N
  -- First, find a minimal subset I ⊆ Finset.univ of Fin s₀ that is still a Gröbner basis
  have hmin : ∃ I : Finset (Fin s₀),
      (∃ hg₀ : ∀ i, g₀ i ≠ 0,
        (∀ h ∈ N, ∀ hh : h ≠ 0, ∃ i ∈ I,
          (leadTerm O (hg₀ i)).2 = (leadTerm O hh).2 ∧
          (leadTerm O (hg₀ i)).1 ≤ (leadTerm O hh).1) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
          (leadTerm O (hg₀ i)).2 = (leadTerm O (hg₀ j)).2 →
          ¬((leadTerm O (hg₀ j)).1 ≤ (leadTerm O (hg₀ i)).1))) := by
    obtain ⟨hg₀, hdiv₀⟩ := hgb₀.2
    have hP : ∀ I : Finset (Fin s₀),
        (∀ h ∈ N, ∀ hh : h ≠ 0, ∃ i ∈ I,
          (leadTerm O (hg₀ i)).2 = (leadTerm O hh).2 ∧
          (leadTerm O (hg₀ i)).1 ≤ (leadTerm O hh).1) →
        ∃ J ⊆ I,
          (∀ h ∈ N, ∀ hh : h ≠ 0, ∃ i ∈ J,
            (leadTerm O (hg₀ i)).2 = (leadTerm O hh).2 ∧
            (leadTerm O (hg₀ i)).1 ≤ (leadTerm O hh).1) ∧
          (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
            (leadTerm O (hg₀ i)).2 = (leadTerm O (hg₀ j)).2 →
            ¬((leadTerm O (hg₀ j)).1 ≤ (leadTerm O (hg₀ i)).1)) := by
      intro I
      induction I using Finset.strongInduction with
      | H I ih =>
        intro hI
        by_cases hred : ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
            (leadTerm O (hg₀ i)).2 = (leadTerm O (hg₀ j)).2 ∧
            (leadTerm O (hg₀ j)).1 ≤ (leadTerm O (hg₀ i)).1
        · obtain ⟨i, hi, j, hj, hij, ha, hle⟩ := hred
          have hsub : I.erase i ⊂ I := Finset.erase_ssubset hi
          have hI' : ∀ h ∈ N, ∀ hh : h ≠ 0, ∃ k ∈ I.erase i,
              (leadTerm O (hg₀ k)).2 = (leadTerm O hh).2 ∧
              (leadTerm O (hg₀ k)).1 ≤ (leadTerm O hh).1 := by
            intro h hhN hhne
            obtain ⟨k, hk, hka, hkm⟩ := hI h hhN hhne
            by_cases hki : k = i
            · subst hki
              exact ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hj⟩, ha.symm.trans hka, hle.trans hkm⟩
            · exact ⟨k, Finset.mem_erase.mpr ⟨hki, hk⟩, hka, hkm⟩
          obtain ⟨J, hJI', hJ1, hJ2⟩ := ih (I.erase i) hsub hI'
          exact ⟨J, hJI'.trans (Finset.erase_subset _ _), hJ1, hJ2⟩
        · push Not at hred
          exact ⟨I, Finset.Subset.rfl, hI, hred⟩
    obtain ⟨J, _, hJ1, hJ2⟩ := hP Finset.univ (fun h hhN hhne => by
      obtain ⟨i, hi1, hi2⟩ := hdiv₀ h hhN hhne
      exact ⟨i, Finset.mem_univ i, hi1, hi2⟩)
    exact ⟨J, hg₀, hJ1, hJ2⟩
  obtain ⟨I, hg₀, hIdiv, hImin⟩ := hmin
  -- Sort I in decreasing lex order on leadTerm
  let L : List (Fin s₀) := I.toList.mergeSort (fun i j =>
    decide (¬lexLt (leadTerm O (hg₀ i)).1 (leadTerm O (hg₀ j)).1))
  have hL_nodup : L.Nodup :=
    (List.Perm.nodup_iff (List.mergeSort_perm _ _)).mpr I.nodup_toList
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ I := fun x => by
    rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList]
  have hL_sorted : L.Pairwise (fun i j => ¬lexLt (leadTerm O (hg₀ i)).1 (leadTerm O (hg₀ j)).1) := by
    have htrans : ∀ a b c : Fin s₀,
        ¬lexLt (leadTerm O (hg₀ a)).1 (leadTerm O (hg₀ b)).1 →
        ¬lexLt (leadTerm O (hg₀ b)).1 (leadTerm O (hg₀ c)).1 →
        ¬lexLt (leadTerm O (hg₀ a)).1 (leadTerm O (hg₀ c)).1 := by
      intro a b c hab hbc hac
      rcases lexLt_trichotomous (leadTerm O (hg₀ b)).1 (leadTerm O (hg₀ a)).1 with h | h | h
      · exact hbc (lexLt_trans h hac)
      · exact hbc (h ▸ hac)
      · exact hab h
    have htotal : ∀ a b : Fin s₀,
        ¬lexLt (leadTerm O (hg₀ a)).1 (leadTerm O (hg₀ b)).1 ∨
        ¬lexLt (leadTerm O (hg₀ b)).1 (leadTerm O (hg₀ a)).1 := by
      intro a b
      rcases lexLt_trichotomous (leadTerm O (hg₀ a)).1 (leadTerm O (hg₀ b)).1 with h | h | h
      · exact Or.inr (fun h' => lexLt_irrefl _ (lexLt_trans h h'))
      · exact Or.inl (h ▸ lexLt_irrefl _)
      · exact Or.inl (fun h' => lexLt_irrefl _ (lexLt_trans h' h))
    have hp := List.pairwise_mergeSort (l := I.toList)
      (le := fun i j => decide (¬lexLt (leadTerm O (hg₀ i)).1 (leadTerm O (hg₀ j)).1))
      (fun _ _ _ => by simp only [decide_eq_true_eq]; exact htrans _ _ _)
      (fun _ _ => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact htotal _ _)
    simpa only [decide_eq_true_eq] using hp
  let g : Fin L.length → (Fin r → MvPolynomial (Fin n) K) := fun i => g₀ (L[i])
  have hg : ∀ i, g i ≠ 0 := fun i => hg₀ (L[i])
  have hlt_congr : ∀ {f₁ f₂ : Fin r → MvPolynomial (Fin n) K} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0),
      f₁ = f₂ → leadTerm O hf₁ = leadTerm O hf₂ := by
    rintro f₁ f₂ hf₁ hf₂ rfl; rfl
  refine ⟨L.length, g, hg, ⟨fun i => hgb₀.1 (L[i]), hg, ?_⟩, ?_, ?_⟩
  · intro h hhN hhne
    obtain ⟨k, hkI, hka, hkm⟩ := hIdiv h hhN hhne
    obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp ((hL_mem k).mpr hkI)
    have hgi : g ⟨i, hi.1⟩ = g₀ k := congrArg g₀ hi.2
    have hlt_eq := hlt_congr (hg ⟨i, hi.1⟩) (hg₀ k) hgi
    refine ⟨⟨i, hi.1⟩, ?_, ?_⟩
    · rw [hlt_eq]; exact hka
    · rw [hlt_eq]; exact hkm
  · intro i j hij ha hle
    have hne : L[i] ≠ L[j] := fun heq => hij (Fin.ext (hL_nodup.getElem_inj_iff.mp heq))
    exact hImin L[i] ((hL_mem _).mp (List.getElem_mem _))
      L[j] ((hL_mem _).mp (List.getElem_mem _)) hne ha hle
  · intro i j hij
    exact List.pairwise_iff_getElem.mp hL_sorted i.1 j.1 i.2 j.2 hij

/-! ## Schreyer's theorem and Hilbert's syzygy theorem -/

private lemma syzygy_cancel_witness (O : ModOrder n r)
    {s : ℕ} {g : Fin s → (Fin r → MvPolynomial (Fin n) K)} (hg : ∀ i, g i ≠ 0)
    {q : Fin s → MvPolynomial (Fin n) K} (hq : q ≠ 0)
    (hsum : ∑ i, q i • g i = 0) :
    let m : Fin s → (Fin n →₀ ℕ) := fun i => (leadTerm O (hg i)).1
    let a : Fin s → Fin r := fun i => (leadTerm O (hg i)).2
    let O' := schreyerOrder O m a
    let ui := leadTerm O' hq
    ∃ j : Fin s, ui.2 < j ∧ a j = a ui.2 ∧ m j ≤ ui.1 + m ui.2 := by
  classical
  intro m a O' ui
  let target : (Fin n →₀ ℕ) × Fin r := (ui.1 + m ui.2, a ui.2)
  have hterm_eq : ∀ i x, x ∈ Finset.antidiagonal target.1 →
      (q i).coeff x.1 ≠ 0 → (g i target.2).coeff x.2 ≠ 0 →
      x.2 = m i ∧ a i = target.2 ∧ x.1 + m i = target.1 ∧ (i = ui.2 → x.1 = ui.1) := by
    intro i x hx hqx hgx
    have hxsum : x.1 + x.2 = target.1 := Finset.mem_antidiagonal.mp hx
    have hq_le : O'.le (x.1, i) ui := le_leadTerm O' hq ((mem_modSupport_iff q (x.1, i)).mpr hqx)
    have hg_le : O.le (x.2, target.2) (m i, a i) :=
      le_leadTerm O (hg i) ((mem_modSupport_iff (g i) (x.2, target.2)).mpr hgx)
    have hg_add : O.le target (x.1 + m i, a i) := by
      rcases hg_le with hlt | heq
      · refine Or.inl ?_
        have h1 := O.add_left x.1 (x.2, target.2) (m i, a i) hlt
        rw [hxsum] at h1
        exact h1
      · have h1 : x.2 = m i := (Prod.ext_iff.mp heq).1
        have h2 : target.2 = a i := (Prod.ext_iff.mp heq).2
        exact Or.inr (Prod.ext (by rw [← hxsum, h1]) h2)
    have hq_proj : O.le (x.1 + m i, a i) target := by
      rcases hq_le with (hlt | ⟨heq, _⟩) | heq
      · exact Or.inl hlt
      · exact Or.inr heq
      · have hp1 : x.1 = ui.1 := (Prod.ext_iff.mp heq).1
        have hp2 : i = ui.2 := (Prod.ext_iff.mp heq).2
        exact Or.inr (by rw [hp1, hp2])
    have heq_target : (x.1 + m i, a i) = target :=
      ModOrder.le_antisymm O hq_proj hg_add
    have ha_eq : a i = target.2 := (Prod.ext_iff.mp heq_target).2
    have hm_eq : x.1 + m i = target.1 := (Prod.ext_iff.mp heq_target).1
    have hx2_eq : x.2 = m i := by
      have h1 : x.1 + x.2 = x.1 + m i := hxsum.trans hm_eq.symm
      exact add_left_cancel h1
    refine ⟨hx2_eq, ha_eq, hm_eq, fun hi => ?_⟩
    subst hi
    exact add_right_cancel (hm_eq.trans rfl)
  have htarget_self : termCoeff (q ui.2 • g ui.2) target ≠ 0 := by
    have hmem : (ui.1, m ui.2) ∈ Finset.antidiagonal target.1 := Finset.mem_antidiagonal.mpr rfl
    simp only [termCoeff, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (ui.1, m ui.2)]
    · exact mul_ne_zero (termCoeff_leadTerm_ne_zero O' hq) (termCoeff_leadTerm_ne_zero O (hg ui.2))
    · intro x hx hne
      by_contra hprod
      rcases mul_ne_zero_iff.mp hprod with ⟨hqx, hgx⟩
      obtain ⟨hx2, _, _, hx1⟩ := hterm_eq ui.2 x hx hqx hgx
      exact hne (Prod.ext (hx1 rfl) hx2)
    · intro hnot
      exact absurd hmem hnot
  have hsum_zero : ∑ i : Fin s, termCoeff (q i • g i) target = 0 := by
    have h0 := congrArg (fun f => termCoeff f target) hsum
    simpa [termCoeff, Finset.sum_apply] using h0
  have hexists_other : ∃ j : Fin s, j ≠ ui.2 ∧ termCoeff (q j • g j) target ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i : Fin s, termCoeff (q i • g i) target = termCoeff (q ui.2 • g ui.2) target :=
      Finset.sum_eq_single ui.2 (fun j _ hj => hall j hj) (fun h => absurd (Finset.mem_univ _) h)
    rw [h0] at hsum_zero
    exact htarget_self hsum_zero
  obtain ⟨j, hjne, hjcoeff⟩ := hexists_other
  simp only [termCoeff, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_mul] at hjcoeff
  obtain ⟨x, hx, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hjcoeff
  rcases mul_ne_zero_iff.mp hprod with ⟨hqx, hgx⟩
  obtain ⟨_, ha_eq, hm_eq, _⟩ := hterm_eq j x hx hqx hgx
  have hq_le : O'.le (x.1, j) ui := le_leadTerm O' hq ((mem_modSupport_iff q (x.1, j)).mpr hqx)
  have hlt_j : ui.2 < j := by
    rcases hq_le with (hlt | ⟨_, hlt⟩) | heq
    · have : (x.1 + m j, a j) = target := Prod.ext hm_eq ha_eq
      rw [this] at hlt
      exact absurd hlt (modOrder_irrefl O target)
    · exact hlt
    · exact absurd (congrArg Prod.snd heq) hjne
  have hle_m : m j ≤ ui.1 + m ui.2 := by
    have h1 : m j ≤ x.1 + m j := le_add_self
    rwa [hm_eq] at h1
  exact ⟨j, hlt_j, ha_eq, hle_m⟩

private lemma syzygy_pair_mem_ker (O : ModOrder n r)
    {N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K)}
    {s : ℕ} {g : Fin s → (Fin r → MvPolynomial (Fin n) K)}
    (hgb : IsGroebnerBasis O N g) (hg : ∀ i, g i ≠ 0)
    (i j : Fin s) (hij : i < j)
    (ha : (leadTerm O (hg i)).2 = (leadTerm O (hg j)).2) :
    let m : Fin s → (Fin n →₀ ℕ) := fun k => (leadTerm O (hg k)).1
    let a : Fin s → Fin r := fun k => (leadTerm O (hg k)).2
    let O' := schreyerOrder O m a
    ∃ S : Fin s → MvPolynomial (Fin n) K,
      ∑ k, S k • g k = 0 ∧
      ∃ hS : S ≠ 0, leadTerm O' hS = (m i ⊔ m j - m i, i) := by
  classical
  intro m a O'
  let lcm := m i ⊔ m j
  let u_i := lcm - m i
  let u_j := lcm - m j
  have hu_i : u_i + m i = lcm := tsub_add_cancel_of_le le_sup_left
  have hu_j : u_j + m j = lcm := tsub_add_cancel_of_le le_sup_right
  let c_i := termCoeff (g i) (m i, a i)
  let c_j := termCoeff (g j) (m j, a j)
  have hci : c_i ≠ 0 := termCoeff_leadTerm_ne_zero O (hg i)
  have hcj : c_j ≠ 0 := termCoeff_leadTerm_ne_zero O (hg j)
  let f₀ := (MvPolynomial.monomial u_i (1 : K)) • g i - (MvPolynomial.monomial u_j (c_i / c_j)) • g j
  have hf₀N : f₀ ∈ N := N.sub_mem (N.smul_mem _ (hgb.1 i)) (N.smul_mem _ (hgb.1 j))
  have hf₀_lt : f₀ = 0 ∨ ∃ hf₀ : f₀ ≠ 0, O.lt (leadTerm O hf₀) (lcm, a i) := by
    apply eq_zero_of_all_lt O
    intro x hx
    rw [termCoeff_sub]
    by_cases hxt : x = (lcm, a i)
    · subst hxt
      have h1 : termCoeff ((MvPolynomial.monomial u_i (1 : K)) • g i) (lcm, a i) = c_i := by
        rw [termCoeff_monomial_smul]
        split_ifs with hle
        · rw [one_mul]
          exact congrArg (termCoeff (g i)) (Prod.ext (tsub_eq_of_eq_add_rev hu_i.symm) rfl)
        · exact absurd (tsub_le_self : u_i ≤ lcm) hle
      have h2 : termCoeff ((MvPolynomial.monomial u_j (c_i / c_j)) • g j) (lcm, a i) = c_i := by
        rw [termCoeff_monomial_smul]
        split_ifs with hle
        · have h2' : termCoeff (g j) (lcm - u_j, a i) = c_j :=
            congrArg (termCoeff (g j)) (Prod.ext (tsub_eq_of_eq_add_rev hu_j.symm) ha)
          rw [h2', div_mul_cancel₀ _ hcj]
        · exact absurd (tsub_le_self : u_j ≤ lcm) hle
      rw [h1, h2, sub_self]
    · have h1 : termCoeff ((MvPolynomial.monomial u_i (1 : K)) • g i) x = 0 := by
        by_contra hne
        have hle := termCoeff_monomial_smul_of_le O u_i 1 (hg i) x hne
        rw [show (u_i + (leadTerm O (hg i)).1, (leadTerm O (hg i)).2) = (lcm, a i) from
          Prod.ext hu_i rfl] at hle
        rcases hle with hlt | heq
        · exact hx hlt
        · exact hxt heq
      have h2 : termCoeff ((MvPolynomial.monomial u_j (c_i / c_j)) • g j) x = 0 := by
        by_contra hne
        have hle := termCoeff_monomial_smul_of_le O u_j (c_i / c_j) (hg j) x hne
        rw [show (u_j + (leadTerm O (hg j)).1, (leadTerm O (hg j)).2) = (lcm, a i) from
          Prod.ext hu_j ha.symm] at hle
        rcases hle with hlt | heq
        · exact hx hlt
        · exact hxt heq
      rw [h1, h2, sub_zero]
  have hq_exists : ∃ q : Fin s → MvPolynomial (Fin n) K,
      f₀ = ∑ k, q k • g k ∧
      ∀ k u, u ∈ (q k).support → O.lt (u + m k, a k) (lcm, a i) := by
    rcases hf₀_lt with hf₀0 | ⟨hf₀, hlt⟩
    · refine ⟨0, ?_, fun k u hu => by simp at hu⟩
      simp [hf₀0]
    · obtain ⟨q, hq, hqdeg⟩ := div_of_groebnerBasis O hgb hg f₀ hf₀N hf₀
      exact ⟨q, hq, fun k u hu => O.lt_of_le_of_lt (hqdeg k u hu) hlt⟩
  -- Wait: O.lt_of_lt_of_le takes lt first, then le! Let's fix that below.
  obtain ⟨q, hqeq, hqlt⟩ := hq_exists
  let S : Fin s → MvPolynomial (Fin n) K :=
    Pi.single i (MvPolynomial.monomial u_i 1) - Pi.single j (MvPolynomial.monomial u_j (c_i / c_j)) - q
  have hS_sum : ∑ k, S k • g k = 0 := by
    simp only [S, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, ← hqeq]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [f₀]
  have hS_coeff_ui : termCoeff S (u_i, i) = 1 := by
    have hq_ui : (q i).coeff u_i = 0 := by
      by_contra hne
      have hlt := hqlt i u_i (MvPolynomial.mem_support_iff.mpr hne)
      rw [hu_i] at hlt
      exact modOrder_irrefl O _ hlt
    simp [S, termCoeff, hij.ne', hq_ui]
  have hS_ne : S ≠ 0 := by
    intro h0
    rw [h0, termCoeff_zero] at hS_coeff_ui
    exact one_ne_zero hS_coeff_ui.symm
  refine ⟨S, hS_sum, hS_ne, ?_⟩
  -- Show leadTerm O' hS_ne = (u_i, i)
  have hle : O'.le (u_i, i) (leadTerm O' hS_ne) :=
    le_leadTerm O' hS_ne ((mem_modSupport_iff S (u_i, i)).mpr (by rw [hS_coeff_ui]; exact one_ne_zero))
  have hge : O'.le (leadTerm O' hS_ne) (u_i, i) := by
    have hmem := leadTerm_mem O' hS_ne
    rw [mem_modSupport_iff] at hmem
    by_cases heq : leadTerm O' hS_ne = (u_i, i)
    · exact Or.inr heq
    · refine Or.inl ?_
      let p := leadTerm O' hS_ne
      change O'.lt p (u_i, i)
      have hp_ne : p ≠ (u_i, i) := heq
      have hp_mem : termCoeff S p ≠ 0 := hmem
      simp only [S, termCoeff, Pi.sub_apply] at hp_mem
      change (Pi.single (M := fun _ : Fin s => MvPolynomial (Fin n) K) i
          (MvPolynomial.monomial u_i (1 : K)) p.2).coeff p.1 -
        (Pi.single (M := fun _ : Fin s => MvPolynomial (Fin n) K) j
          (MvPolynomial.monomial u_j (c_i / c_j)) p.2).coeff p.1 -
        (q p.2).coeff p.1 ≠ 0 at hp_mem
      have hnot_i : (Pi.single (M := fun _ : Fin s => MvPolynomial (Fin n) K) i
          (MvPolynomial.monomial u_i (1 : K)) p.2).coeff p.1 = 0 := by
        by_cases hpi : p.2 = i
        · rw [hpi, Pi.single_eq_same, MvPolynomial.coeff_monomial]
          split_ifs with hpu
          · exact absurd (Prod.ext hpu.symm hpi) hp_ne
          · rfl
        · simp [Pi.single_eq_of_ne hpi]
      rw [hnot_i, zero_sub] at hp_mem
      by_cases hpj : p = (u_j, j)
      · rw [hpj]
        refine Or.inr ⟨Prod.ext (hu_j.trans hu_i.symm) ha.symm, hij⟩
      · have hnot_j : (Pi.single (M := fun _ : Fin s => MvPolynomial (Fin n) K) j
            (MvPolynomial.monomial u_j (c_i / c_j)) p.2).coeff p.1 = 0 := by
          by_cases hpj2 : p.2 = j
          · rw [hpj2, Pi.single_eq_same, MvPolynomial.coeff_monomial]
            split_ifs with hpu
            · exact absurd (Prod.ext hpu.symm hpj2) hpj
            · rfl
          · simp [Pi.single_eq_of_ne hpj2]
        simp [hnot_j] at hp_mem
        have hlt := hqlt p.2 p.1 (MvPolynomial.mem_support_iff.mpr hp_mem)
        rw [← hu_i] at hlt
        exact Or.inl hlt
  rcases hle with h1 | h1
  · rcases hge with h2 | h2
    · exact absurd (modOrder_trans O' h1 h2) (modOrder_irrefl O' _)
    · exact h2
  · exact h1.symm

private lemma hasFiniteFreeResolution_of_groebnerBasis (n : ℕ) (hn : 0 < n) (K : Type*) [Field K] :
    ∀ (k : ℕ), ∀ (d : ℕ) (_hd : d ≤ n - 1) (_hk : k = n - 1 - d)
      {r : ℕ} (O : ModOrder n r)
      (N : Submodule (MvPolynomial (Fin n) K) (Fin r → MvPolynomial (Fin n) K))
      {s : ℕ} (g : Fin s → (Fin r → MvPolynomial (Fin n) K)) (hg : ∀ i, g i ≠ 0),
      IsGroebnerBasis O N g →
      (∀ i j : Fin s, i ≠ j → (leadTerm O (hg i)).2 = (leadTerm O (hg j)).2 →
        ¬((leadTerm O (hg j)).1 ≤ (leadTerm O (hg i)).1)) →
      (∀ i j : Fin s, i < j → ¬lexLt (leadTerm O (hg i)).1 (leadTerm O (hg j)).1) →
      (∀ i (c : Fin n), c.1 < d → (leadTerm O (hg i)).1 c = 0) →
      HasFiniteFreeResolutionAux (MvPolynomial (Fin n) K) N k := by
  intro k
  induction k with
  | zero =>
    intro d _hd _hk r O N s g hg hgb hmin _ hzero
    have hd_eq : d = n - 1 := by omega
    subst hd_eq
    let ε : (Fin s → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K] N :=
      LinearMap.codRestrict N (Fintype.linearCombination (MvPolynomial (Fin n) K) g)
        (fun q => by
          rw [Fintype.linearCombination_apply]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgb.1 i))
    have hsurj : Function.Surjective ε := by
      rintro ⟨x, hx⟩
      have hx_span : x ∈ Submodule.span (MvPolynomial (Fin n) K) (Set.range g) := by
        rw [span_eq_of_groebnerBasis O hgb]; exact hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
      obtain ⟨q, hq⟩ := hx_span
      refine ⟨q, Subtype.ext ?_⟩
      simpa [ε, Fintype.linearCombination_apply, smul_eq_mul] using hq
    have hinj : Function.Injective ε := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      by_contra hqne
      have hsum : ∑ i, q i • g i = 0 := by
        have h1 := congrArg Subtype.val hq
        simpa [ε, Fintype.linearCombination_apply] using h1
      obtain ⟨j, hlt, ha_eq, _⟩ := syzygy_cancel_witness O hg hqne hsum
      let ui := leadTerm (schreyerOrder O (fun i => (leadTerm O (hg i)).1)
        (fun i => (leadTerm O (hg i)).2)) hqne
      have hcmp : (leadTerm O (hg j)).1 ≤ (leadTerm O (hg ui.2)).1 ∨
          (leadTerm O (hg ui.2)).1 ≤ (leadTerm O (hg j)).1 := by
        let c_last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
        rcases le_total ((leadTerm O (hg j)).1 c_last) ((leadTerm O (hg ui.2)).1 c_last) with h | h
        · left; intro c
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt c.2) with hc | hc
          · rw [hzero j c hc, hzero ui.2 c hc]
          · have hc_eq : c = c_last := Fin.ext hc
            rw [hc_eq]; exact h
        · right; intro c
          rcases lt_or_eq_of_le (Nat.le_pred_of_lt c.2) with hc | hc
          · rw [hzero j c hc, hzero ui.2 c hc]
          · have hc_eq : c = c_last := Fin.ext hc
            rw [hc_eq]; exact h
      rcases hcmp with hle | hle
      · exact hmin ui.2 j hlt.ne ha_eq.symm hle
      · exact hmin j ui.2 hlt.ne' ha_eq hle
    exact ⟨s, ⟨LinearEquiv.ofBijective ε ⟨hinj, hsurj⟩⟩⟩
  | succ k ih =>
    intro d hd hk r O N s g hg hgb hmin hsort hzero
    have hd_lt : d < n - 1 := by omega
    let ε : (Fin s → MvPolynomial (Fin n) K) →ₗ[MvPolynomial (Fin n) K] N :=
      LinearMap.codRestrict N (Fintype.linearCombination (MvPolynomial (Fin n) K) g)
        (fun q => by
          rw [Fintype.linearCombination_apply]
          exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hgb.1 i))
    have hsurj : Function.Surjective ε := by
      rintro ⟨x, hx⟩
      have hx_span : x ∈ Submodule.span (MvPolynomial (Fin n) K) (Set.range g) := by
        rw [span_eq_of_groebnerBasis O hgb]; exact hx
      rw [Submodule.mem_span_range_iff_exists_fun] at hx_span
      obtain ⟨q, hq⟩ := hx_span
      refine ⟨q, Subtype.ext ?_⟩
      simpa [ε, Fintype.linearCombination_apply] using hq
    refine ⟨s, ε, hsurj, ?_⟩
    let O' := schreyerOrder O (fun i => (leadTerm O (hg i)).1) (fun i => (leadTerm O (hg i)).2)
    obtain ⟨s', g', hg', hgb', hmin', hsort'⟩ :=
      exists_minimal_sorted_groebnerBasis O' (LinearMap.ker ε)
    refine ih (d + 1) hd_lt (by omega) O' (LinearMap.ker ε) g' hg' hgb' hmin' hsort' ?_
    intro j c hc
    have hgj_mem : g' j ∈ LinearMap.ker ε := hgb'.1 j
    have hgj_sum : ∑ i, g' j i • g i = 0 := by
      have h1 := congrArg Subtype.val (LinearMap.mem_ker.mp hgj_mem)
      simpa [ε, Fintype.linearCombination_apply] using h1
    obtain ⟨i₂, hi_lt, ha_eq, hm_le⟩ := syzygy_cancel_witness O hg (hg' j) hgj_sum
    let ui := leadTerm O' (hg' j)
    obtain ⟨S, hS_sum, hS_ne, hS_lt⟩ := syzygy_pair_mem_ker O hgb hg ui.2 i₂ hi_lt ha_eq.symm
    have hS_mem : S ∈ LinearMap.ker ε := by
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      simpa [ε, Fintype.linearCombination_apply] using hS_sum
    obtain ⟨j₂, hj₂_a, hj₂_m⟩ := hgb'.2.2 S hS_mem hS_ne
    rw [hS_lt] at hj₂_a hj₂_m
    have hm_le' : ((leadTerm O (hg ui.2)).1 ⊔ (leadTerm O (hg i₂)).1 - (leadTerm O (hg ui.2)).1) ≤ ui.1 := by
      intro c'
      have h1 := hm_le c'
      rw [Finsupp.add_apply] at h1
      dsimp only [ui, O'] at h1 ⊢
      simp only [Finsupp.tsub_apply, Finsupp.sup_apply]
      omega
    have hj₂_eq : j₂ = j := by
      by_contra hne
      exact hmin' j j₂ (Ne.symm hne) hj₂_a.symm (hj₂_m.trans hm_le')
    rw [hj₂_eq] at hj₂_m
    have hle_diff : (leadTerm O' (hg' j)).1 ≤
        (leadTerm O (hg ui.2)).1 ⊔ (leadTerm O (hg i₂)).1 - (leadTerm O (hg ui.2)).1 := hj₂_m
    have hc_le : (leadTerm O (hg i₂)).1 c ≤ (leadTerm O (hg ui.2)).1 c := by
      by_cases hcd : c.1 < d
      · rw [hzero i₂ c hcd, hzero ui.2 c hcd]
      · have hcd_eq : c = ⟨d, by omega⟩ := Fin.ext (show c.1 = d by omega)
        by_contra hlt
        rw [not_le] at hlt
        rw [hcd_eq] at hlt
        apply hsort ui.2 i₂ hi_lt
        refine ⟨⟨d, by omega⟩, fun c' hc' => ?_, hlt⟩
        rw [hzero ui.2 c' hc', hzero i₂ c' hc']
    have h0 := hle_diff c
    simp only [Finsupp.tsub_apply, Finsupp.sup_apply] at h0
    omega

/-- **Hilbert's Syzygy Theorem** (`MvPolynomial (Fin n) K`):
Every finitely generated module `M` over the polynomial ring `K[x_1, ..., x_n]` over a field `K`
admits a finite free resolution of length at most `n`. -/
theorem hilbert_syzygy (K : Type*) [Field K] (n : ℕ)
    (M : Type*) [AddCommGroup M] [Module (MvPolynomial (Fin n) K) M]
    [Module.Finite (MvPolynomial (Fin n) K) M] :
    HasFiniteFreeResolution (MvPolynomial (Fin n) K) M n := by
  classical
  cases n with
  | zero =>
    let _ : Module K M := Module.compHom M (algebraMap K (MvPolynomial (Fin 0) K))
    have _ : IsScalarTower K (MvPolynomial (Fin 0) K) M :=
      ⟨fun c p m => by rw [Algebra.smul_def, mul_smul]; rfl⟩
    have _ : Module.Finite K (MvPolynomial (Fin 0) K) := by
      let e : MvPolynomial (Fin 0) K ≃ₗ[K] K :=
        (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toLinearEquiv
      exact Module.Finite.equiv e.symm
    have _ : Module.Finite K M := Module.Finite.trans (MvPolynomial (Fin 0) K) M
    let b := Module.finBasis K M
    let eR : (Fin (Module.finrank K M) → MvPolynomial (Fin 0) K) ≃ₗ[MvPolynomial (Fin 0) K] M := {
      toFun := fun f => ∑ i, f i • b i
      invFun := fun m i => MvPolynomial.C (b.repr m i)
      map_add' := fun f g => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f => by simp [smul_smul, Finset.smul_sum]
      left_inv := fun f => by
        refine funext fun i => ?_
        have h0 : ∀ p : MvPolynomial (Fin 0) K, p = MvPolynomial.C (MvPolynomial.constantCoeff p) :=
          fun p => ((MvPolynomial.isEmptyAlgEquiv K (Fin 0)).symm_apply_apply p).symm
        have hb : (∑ j, f j • b j) = ∑ j, (MvPolynomial.constantCoeff (f j)) • b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_lhs => rw [h0 (f j)]
          rfl
        dsimp only
        rw [hb, map_sum]
        simp [b.repr_self, Finsupp.single_apply]
        exact (h0 (f i)).symm
      right_inv := fun m => by
        conv_rhs => rw [← b.sum_repr m]
        refine Finset.sum_congr rfl fun i _ => ?_
        rfl }
    exact ⟨Module.finrank K M, ⟨eR⟩⟩
  | succ m =>
    obtain ⟨s₀, ε, hsurj⟩ := Module.Finite.exists_fin' (MvPolynomial (Fin (m + 1)) K) M
    refine ⟨s₀, ε, hsurj, ?_⟩
    let O := posOverLexOrder (m + 1) s₀
    obtain ⟨s, g, hg, hgb, hmin, hsort⟩ :=
      exists_minimal_sorted_groebnerBasis O (LinearMap.ker ε)
    exact hasFiniteFreeResolution_of_groebnerBasis (m + 1) (Nat.succ_pos m) K m 0
      (Nat.zero_le m) rfl O (LinearMap.ker ε) g hg hgb hmin hsort
      (fun _ _ hc => absurd hc (Nat.not_lt_zero _))

private lemma hasFiniteFreeResolutionAux_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : ∀ (k : ℕ) {M : Type u} {N : Type v} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module S N]
    (_φ : @LinearEquiv R R _ _ (RingHom.id R) (RingHom.id R) _ _ M N _ _ _ (Module.compHom N e.toRingHom)),
    @HasFiniteFreeResolutionAux R _ M _ _ k → HasFiniteFreeResolutionAux S N k
  | 0, M, N, _, _, _, _, φ, ⟨r, ⟨f⟩⟩ => by
    let _ : Module R N := Module.compHom N e.toRingHom
    refine ⟨r, ⟨{
      toFun := fun v => φ (f (fun i => e.symm (v i)))
      invFun := fun x i => e (f.symm (φ.symm x) i)
      map_add' := fun u v => by
        have hadd : (fun i => e.symm ((u + v) i)) =
            (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by ext i; simp [map_add]
        rw [hadd, f.map_add, φ.map_add]
      map_smul' := fun c v => by
        have hsmul : (fun i => e.symm ((c • v) i)) = e.symm c • (fun i => e.symm (v i)) := by
          ext i; simp [map_mul]
        rw [hsmul, f.map_smul, φ.map_smul]
        change e.toRingHom (e.symm c) • φ (f (fun i => e.symm (v i))) = _
        simp
      left_inv := fun v => by ext i; simp
      right_inv := fun x => by simp }⟩⟩
  | k + 1, M, N, _, _, _, _, φ, ⟨r, ε, hsurj, hker⟩ => by
    let _ : Module R N := Module.compHom N e.toRingHom
    let ε' : (Fin r → S) →ₗ[S] N := {
      toFun := fun v => φ (ε (fun i => e.symm (v i)))
      map_add' := fun u v => by
        have hadd : (fun i => e.symm ((u + v) i)) =
            (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by ext i; simp [map_add]
        rw [hadd, ε.map_add, φ.map_add]
      map_smul' := fun c v => by
        have hsmul : (fun i => e.symm ((c • v) i)) = e.symm c • (fun i => e.symm (v i)) := by
          ext i; simp [map_mul]
        rw [hsmul, ε.map_smul, φ.map_smul]
        change e.toRingHom (e.symm c) • φ (ε (fun i => e.symm (v i))) = _
        simp }
    have hsurj' : Function.Surjective ε' := fun x => by
      obtain ⟨v, hv⟩ := hsurj (φ.symm x)
      exact ⟨fun i => e (v i), by simp [ε', hv]⟩
    refine ⟨r, ε', hsurj', ?_⟩
    let _ : Module R (LinearMap.ker ε') := Module.compHom (LinearMap.ker ε') e.toRingHom
    let eqKer : LinearMap.ker ε ≃ₗ[R] LinearMap.ker ε' := {
      toFun := fun ⟨v, hv⟩ => ⟨fun i => e (v i), by simpa [ε', LinearMap.mem_ker] using hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨fun i => e.symm (v i), by simpa [ε', LinearMap.mem_ker] using hv⟩
      map_add' := fun _ _ => Subtype.ext (by ext i; simp)
      map_smul' := fun c ⟨v, hv⟩ => Subtype.ext (by
        ext i; change e (c * v i) = e c * e (v i); exact map_mul e c (v i))
      left_inv := fun ⟨v, _⟩ => Subtype.ext (by ext i; simp)
      right_inv := fun ⟨v, _⟩ => Subtype.ext (by ext i; simp) }
    exact hasFiniteFreeResolutionAux_ringEquiv e k eqKer hker

private lemma hasFiniteFreeResolution_ringEquiv {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) : ∀ (k : ℕ) {M : Type w} [AddCommGroup M] [Module S M],
    @HasFiniteFreeResolution R _ M _ (Module.compHom M e.toRingHom) k →
    HasFiniteFreeResolution S M k
  | 0, M, _, _, ⟨r, ⟨f⟩⟩ => by
    let _ : Module R M := Module.compHom M e.toRingHom
    refine ⟨r, ⟨{
      toFun := fun v => f (fun i => e.symm (v i))
      invFun := fun x i => e (f.symm x i)
      map_add' := fun u v => by
        have hadd : (fun i => e.symm ((u + v) i)) =
            (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by ext i; simp [map_add]
        rw [hadd, f.map_add]
      map_smul' := fun c v => by
        have hsmul : (fun i => e.symm ((c • v) i)) = e.symm c • (fun i => e.symm (v i)) := by
          ext i; simp [map_mul]
        rw [hsmul, f.map_smul]
        change e.toRingHom (e.symm c) • f (fun i => e.symm (v i)) = _
        simp
      left_inv := fun v => by ext i; simp
      right_inv := fun x => by simp }⟩⟩
  | k + 1, M, _, _, ⟨r, ε, hsurj, hker⟩ => by
    let _ : Module R M := Module.compHom M e.toRingHom
    let ε' : (Fin r → S) →ₗ[S] M := {
      toFun := fun v => ε (fun i => e.symm (v i))
      map_add' := fun u v => by
        have hadd : (fun i => e.symm ((u + v) i)) =
            (fun i => e.symm (u i)) + (fun i => e.symm (v i)) := by ext i; simp [map_add]
        rw [hadd, ε.map_add]
      map_smul' := fun c v => by
        have hsmul : (fun i => e.symm ((c • v) i)) = e.symm c • (fun i => e.symm (v i)) := by
          ext i; simp [map_mul]
        rw [hsmul, ε.map_smul]
        change e.toRingHom (e.symm c) • ε (fun i => e.symm (v i)) = _
        simp }
    have hsurj' : Function.Surjective ε' := fun x => by
      obtain ⟨v, hv⟩ := hsurj x
      exact ⟨fun i => e (v i), by simp [ε', hv]⟩
    refine ⟨r, ε', hsurj', ?_⟩
    let _ : Module R (LinearMap.ker ε') := Module.compHom (LinearMap.ker ε') e.toRingHom
    let eqKer : LinearMap.ker ε ≃ₗ[R] LinearMap.ker ε' := {
      toFun := fun ⟨v, hv⟩ => ⟨fun i => e (v i), by simpa [ε', LinearMap.mem_ker] using hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨fun i => e.symm (v i), by simpa [ε', LinearMap.mem_ker] using hv⟩
      map_add' := fun _ _ => Subtype.ext (by ext i; simp)
      map_smul' := fun c ⟨v, hv⟩ => Subtype.ext (by
        ext i; change e (c * v i) = e c * e (v i); exact map_mul e c (v i))
      left_inv := fun ⟨v, _⟩ => Subtype.ext (by ext i; simp)
      right_inv := fun ⟨v, _⟩ => Subtype.ext (by ext i; simp) }
    exact hasFiniteFreeResolutionAux_ringEquiv e k eqKer hker

/-- **Hilbert's Syzygy Theorem** for any finite variable set `σ`. -/
theorem hilbert_syzygy_of_fintype (K : Type*) [Field K] {σ : Type*} [Fintype σ]
    (M : Type*) [AddCommGroup M] [Module (MvPolynomial σ K) M]
    [Module.Finite (MvPolynomial σ K) M] :
    HasFiniteFreeResolution (MvPolynomial σ K) M (Fintype.card σ) := by
  classical
  let e : MvPolynomial (Fin (Fintype.card σ)) K ≃+* MvPolynomial σ K :=
    (MvPolynomial.renameEquiv K (Fintype.equivFin σ).symm).toRingEquiv
  let _ : Module (MvPolynomial (Fin (Fintype.card σ)) K) M := Module.compHom M e.toRingHom
  have _ : Module.Finite (MvPolynomial (Fin (Fintype.card σ)) K) M := by
    rw [Module.finite_def]
    obtain ⟨S, hS⟩ := ‹Module.Finite (MvPolynomial σ K) M›.fg_top
    refine ⟨S, eq_top_iff.mpr fun m _ => ?_⟩
    have hm : m ∈ Submodule.span (MvPolynomial σ K) (S : Set M) := hS.symm ▸ Submodule.mem_top
    rw [Submodule.mem_span_finset] at hm ⊢
    obtain ⟨f, hf, hfm⟩ := hm
    refine ⟨fun x => e.symm (f x), fun x hx => hf (by simpa using hx), ?_⟩
    have hsmul : ∀ x : M, e.symm (f x) • x = f x • x := fun x => by
      change e (e.symm (f x)) • x = f x • x
      rw [e.apply_symm_apply]
    simp only [hsmul, hfm]
  exact hasFiniteFreeResolution_ringEquiv e (Fintype.card σ) (hilbert_syzygy K (Fintype.card σ) M)

end MonomialModule

end HilbertSyzygy
