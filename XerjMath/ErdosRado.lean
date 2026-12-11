module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Sym.Sym2
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Ordinal.Basic

/-!
# The Erdős–Rado Theorem

This file formalizes the **Erdős–Rado partition theorem** (1956), generalizing Ramsey's theorem
to uncountable cardinals:

$$\left(\exp_r(\kappa)\right)^+ \to (\kappa^+)^{r+1}_\kappa$$

for every infinite cardinal `κ` and natural number `r`, where `exp_0(κ) = κ` and
`exp_{r+1}(κ) = 2 ^ exp_r(κ)`.

## Main results

* `ErdosRado.iterExp`: the iterated base-2 cardinal exponential `exp_r(κ)`.
* `ErdosRado.erdos_rado_finset`: for any `r : ℕ`, infinite cardinal `κ`, type `α` with
  `iterExp r κ < #α`, color type `γ` with `#γ ≤ κ`, and coloring `c : Finset α → γ`, there exist
  a color `i : γ` and a subset `H : Set α` with `κ < #H` such that `c s = i` for every
  `(r + 1)`-element subset `s ⊆ H`.
* `ErdosRado.erdos_rado_pairs`: the classic pairs case `(2 ^ κ)^+ → (κ^+)^2_κ` for symmetric
  colorings `c : α → α → γ`.
* `ErdosRado.erdos_rado_sym2`: the pairs case for unordered-pair colorings `c : Sym2 α → γ`.
* `ErdosRado.erdos_rado_graph`: every simple graph on a type of cardinality `> 2 ^ κ` contains a
  clique or independent set of cardinality `> κ`.
* `ErdosRado.erdos_rado_continuum`: `(2 ^ ℵ₀)^+ → (ℵ₁)^2_{ℵ₀}` (any countable coloring of pairs
  from a set of size `> 𝔠` has an uncountable monochromatic subset).
-/

public section

namespace ErdosRado

open Cardinal
open scoped Cardinal

universe u

/-- Iterated base-2 cardinal exponentiation: `iterExp 0 κ = κ` and
`iterExp (r + 1) κ = 2 ^ iterExp r κ`. -/
@[expose] def iterExp : ℕ → Cardinal.{u} → Cardinal.{u}
  | 0, κ => κ
  | r + 1, κ => 2 ^ iterExp r κ

@[simp]
theorem iterExp_zero (κ : Cardinal.{u}) : iterExp 0 κ = κ := rfl

@[simp]
theorem iterExp_succ (r : ℕ) (κ : Cardinal.{u}) :
    iterExp (r + 1) κ = 2 ^ iterExp r κ := rfl

private lemma le_iterExp (r : ℕ) (κ : Cardinal.{u}) : κ ≤ iterExp r κ := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (Cardinal.cantor (iterExp r κ)).le

private lemma aleph0_le_iterExp (r : ℕ) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    ℵ₀ ≤ iterExp r κ :=
  hκ.trans (le_iterExp r κ)

private lemma power_nat_le_self {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (n : ℕ) :
    μ ^ (n : Cardinal.{u}) ≤ μ := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, power_zero]
    exact one_le_aleph0.trans hμ
  | succ n ih =>
    rw [Nat.cast_succ, power_add, power_one]
    calc μ ^ (n : Cardinal.{u}) * μ ≤ μ * μ := mul_le_mul' ih le_rfl
      _ = μ := mul_eq_self hμ

private lemma two_power_mul_two_power {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    (2 : Cardinal.{u}) ^ μ * (2 : Cardinal.{u}) ^ μ = (2 : Cardinal.{u}) ^ μ :=
  mul_eq_self (hμ.trans (Cardinal.cantor μ).le)

private lemma two_power_add_two_power {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    (2 : Cardinal.{u}) ^ μ + (2 : Cardinal.{u}) ^ μ = (2 : Cardinal.{u}) ^ μ :=
  add_eq_self (hμ.trans (Cardinal.cantor μ).le)

private lemma two_power_power_self {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ((2 : Cardinal.{u}) ^ μ) ^ μ = (2 : Cardinal.{u}) ^ μ := by
  rw [← power_mul, mul_eq_self hμ]

private lemma two_power_ne_zero (μ : Cardinal.{u}) : (2 : Cardinal.{u}) ^ μ ≠ 0 :=
  ((by exact zero_le : (0 : Cardinal.{u}) ≤ μ).trans_lt (Cardinal.cantor μ)).ne'

private lemma power_le_two_power {a b μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ)
    (ha : a ≤ (2 : Cardinal.{u}) ^ μ) (hb : b ≤ μ) : a ^ b ≤ (2 : Cardinal.{u}) ^ μ := by
  calc a ^ b ≤ ((2 : Cardinal.{u}) ^ μ) ^ b := power_le_power_right ha
    _ ≤ ((2 : Cardinal.{u}) ^ μ) ^ μ := power_le_power_left (two_power_ne_zero μ) hb
    _ = (2 : Cardinal.{u}) ^ μ := two_power_power_self hμ

private lemma exists_option_surj {β δ : Type u} (h : #β ≤ #δ) :
    ∃ e : δ → Option β, ∀ b : β, ∃ d : δ, e d = some b := by
  classical
  obtain ⟨f⟩ := h
  refine ⟨fun d => if hd : ∃ b : β, f b = d then some (Classical.choose hd) else none, fun b => ?_⟩
  refine ⟨f b, ?_⟩
  have hd : ∃ b' : β, f b' = f b := ⟨b, rfl⟩
  simp only [hd, ↓reduceDIte]
  exact congrArg some (f.injective (Classical.choose_spec hd))

private lemma erdos_rado_base {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {α γ : Type u} (hα : κ < #α) (hγ : #γ ≤ κ) (c : Finset α → γ) :
    ∃ (i : γ) (H : Set α), κ < #H ∧
      ∀ s : Finset α, s.card = 1 → (↑s : Set α) ⊆ H → c s = i := by
  let φ : α → γ := fun x => c {x}
  have h_exists : ∃ i : γ, κ < #(φ ⁻¹' {i} : Set α) := by
    by_contra h_all
    push Not at h_all
    have huniv : (Set.univ : Set α) = ⋃ i : γ, φ ⁻¹' {i} := by
      ext x
      simp
    have hle : #α ≤ κ := by
      calc #α = #(Set.univ : Set α) := (mk_univ (α := α)).symm
        _ = #(⋃ i : γ, φ ⁻¹' {i}) := by rw [huniv]
        _ ≤ #γ * ⨆ i : γ, #(φ ⁻¹' {i} : Set α) := mk_iUnion_le _
        _ ≤ κ * κ := mul_le_mul' hγ (ciSup_le' h_all)
        _ = κ := mul_eq_self hκ
    exact not_lt_of_ge hle hα
  obtain ⟨i, hi⟩ := h_exists
  refine ⟨i, φ ⁻¹' {i}, hi, fun s hcard hsub => ?_⟩
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
  have hx : x ∈ φ ⁻¹' {i} := hsub (by simp)
  simpa [φ] using hx

/-- The closure-ramification step for the Erdős–Rado theorem: given a coloring `c : Finset α → γ`
with `#γ ≤ μ < 2 ^ μ < #α` (`ℵ₀ ≤ μ`), produces a well-ordered end-homogeneous subset of
cardinality `Order.succ μ` (hence `> μ`). -/
private lemma erdos_rado_step {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) (n : ℕ)
    {α γ : Type u} [DecidableEq α] (hα : 2 ^ μ < #α) (hγ : #γ ≤ μ) (c : Finset α → γ) :
    ∃ (ι : Type u) (_ : LinearOrder ι) (_ : WellFoundedLT ι) (x : ι → α) (z : α),
      μ < #ι ∧ Function.Injective x ∧
      ∀ (i : ι) (s : Finset ι), s.card = n + 1 → (∀ j ∈ s, j < i) →
        c (insert (x i) (s.image x)) = c (insert z (s.image x)) := by
  classical
  let ι : Type u := (Order.succ μ).out
  have hι_card : #ι = Order.succ μ := mk_out _
  obtain ⟨hLO, hWF, hord⟩ := Cardinal.exists_ord_eq_type_lt ι
  let _ : LinearOrder ι := hLO
  let _ : WellFoundedLT ι := hWF
  have hIio_le : ∀ i : ι, #(Set.Iio i) ≤ μ := by
    intro i
    have hlt : #(Set.Iio i) < #ι := by
      have h1 := Cardinal.card_typein_lt (r := (· < ·)) i hord
      rw [Ordinal.card_typein] at h1
      exact h1
    rw [hι_card] at hlt
    exact Order.lt_succ_iff.mp hlt
  let Matches (prev : Set α) (e : μ.out → Option prev)
      (f : (Fin (n + 1) → μ.out) → γ) (a : α) : Prop :=
    ∀ (t : Fin (n + 1) → μ.out) (v : Fin (n + 1) → prev),
      (∀ m, e (t m) = some (v m)) →
      c (insert a (Finset.univ.image fun m => (v m).1)) = f t
  let wit (prev : Set α)
      (p : (μ.out → Option prev) × ((Fin (n + 1) → μ.out) → γ)) : Set α :=
    if h : ∃ a : α, a ∉ prev ∧ Matches prev p.1 p.2 a
    then {Classical.choose h}
    else ∅
  let stepSet (prev : Set α) : Set α :=
    prev ∪ ⋃ p : (μ.out → Option prev) × ((Fin (n + 1) → μ.out) → γ), wit prev p
  have hstep_card : ∀ prev : Set α, #prev ≤ 2 ^ μ → #(stepSet prev) ≤ 2 ^ μ := by
    intro prev hprev
    have hopt : #(Option prev) ≤ 2 ^ μ := by
      rw [mk_option]
      calc #prev + 1 ≤ 2 ^ μ + 2 ^ μ :=
            add_le_add hprev (one_le_aleph0.trans (hμ.trans (Cardinal.cantor μ).le))
        _ = 2 ^ μ := two_power_add_two_power hμ
    have he_card : #(μ.out → Option prev) ≤ 2 ^ μ := by
      rw [mk_arrow, lift_id, lift_id, mk_out]
      exact power_le_two_power hμ hopt le_rfl
    have hfin_card : #(Fin (n + 1) → μ.out) ≤ μ := by
      rw [mk_arrow, mk_out, mk_fintype, Fintype.card_fin, lift_uzero, lift_natCast]
      exact power_nat_le_self hμ (n + 1)
    have hf_card : #((Fin (n + 1) → μ.out) → γ) ≤ 2 ^ μ := by
      rw [mk_arrow, lift_id, lift_id]
      exact power_le_two_power hμ (hγ.trans (Cardinal.cantor μ).le) hfin_card
    have hp_card : #((μ.out → Option prev) × ((Fin (n + 1) → μ.out) → γ)) ≤ 2 ^ μ := by
      rw [mk_prod, lift_id, lift_id]
      calc #(μ.out → Option prev) * #((Fin (n + 1) → μ.out) → γ)
          ≤ 2 ^ μ * 2 ^ μ := mul_le_mul' he_card hf_card
        _ = 2 ^ μ := two_power_mul_two_power hμ
    have hwit_le : ∀ p, #(wit prev p) ≤ 1 := by
      intro p
      dsimp only [wit]
      split_ifs
      · simp
      · simp
    have hunion_card :
        #(⋃ p : (μ.out → Option prev) × ((Fin (n + 1) → μ.out) → γ), wit prev p) ≤ 2 ^ μ := by
      calc _ ≤ #((μ.out → Option prev) × ((Fin (n + 1) → μ.out) → γ)) *
              ⨆ p, #(wit prev p) := mk_iUnion_le _
        _ ≤ 2 ^ μ * 1 := mul_le_mul' hp_card (ciSup_le' hwit_le)
        _ = 2 ^ μ := mul_one _
    calc #(stepSet prev)
        ≤ #prev + #(⋃ p, wit prev p) := mk_union_le _ _
      _ ≤ 2 ^ μ + 2 ^ μ := add_le_add hprev hunion_card
      _ = 2 ^ μ := two_power_add_two_power hμ
  let M : ι → Set α :=
    wellFounded_lt.fix fun i rec => stepSet (⋃ j : Set.Iio i, rec j.1 j.2)
  have hM_eq : ∀ i : ι, M i = stepSet (⋃ j : Set.Iio i, M j.1) := fun i =>
    wellFounded_lt.fix_eq _ i
  have hM_card : ∀ i : ι, #(M i) ≤ 2 ^ μ := by
    intro i
    refine WellFounded.induction wellFounded_lt (C := fun j => #(M j) ≤ 2 ^ μ) i fun i ih => ?_
    rw [hM_eq i]
    apply hstep_card
    calc #(⋃ j : Set.Iio i, M j.1)
        ≤ #(Set.Iio i) * ⨆ j : Set.Iio i, #(M j.1) := mk_iUnion_le _
      _ ≤ μ * 2 ^ μ := mul_le_mul' (hIio_le i) (ciSup_le' fun j => ih j.1 j.2)
      _ ≤ 2 ^ μ * 2 ^ μ := mul_le_mul' (Cardinal.cantor μ).le le_rfl
      _ = 2 ^ μ := two_power_mul_two_power hμ
  have hU_card : #(⋃ i : ι, M i) ≤ 2 ^ μ := by
    calc #(⋃ i : ι, M i)
        ≤ #ι * ⨆ i : ι, #(M i) := mk_iUnion_le _
      _ ≤ Order.succ μ * 2 ^ μ := by
          rw [hι_card]
          exact mul_le_mul' le_rfl (ciSup_le' hM_card)
      _ ≤ 2 ^ μ * 2 ^ μ :=
          mul_le_mul' (Order.succ_le_of_lt (Cardinal.cantor μ)) le_rfl
      _ = 2 ^ μ := two_power_mul_two_power hμ
  have hz_exists : ∃ z : α, z ∉ ⋃ i : ι, M i := by
    by_contra h_all
    push Not at h_all
    have huniv : (⋃ i : ι, M i) = Set.univ := Set.eq_univ_of_forall h_all
    have hle : #α ≤ 2 ^ μ := by
      rw [← mk_univ (α := α), ← huniv]
      exact hU_card
    exact not_lt_of_ge hle hα
  obtain ⟨z, hz⟩ := hz_exists
  let recPair : ∀ i : ι,
      { a : α // a ∈ M i ∧ a ∉ ⋃ j : Set.Iio i, M j.1 } :=
    wellFounded_lt.fix fun i rec =>
      let prev : Set α := ⋃ j : Set.Iio i, M j.1
      have hle_out : #(Set.Iio i) ≤ #μ.out := by
        rw [mk_out]
        exact hIio_le i
      let e₀ : μ.out → Option (Set.Iio i) := Classical.choose (exists_option_surj hle_out)
      let e : μ.out → Option prev := fun k =>
        (e₀ k).map fun j => ⟨(rec j.1 j.2).1, Set.mem_iUnion.mpr ⟨j, (rec j.1 j.2).2.1⟩⟩
      let f : (Fin (n + 1) → μ.out) → γ := fun t =>
        c (insert z (Finset.univ.image fun m =>
          match e (t m) with
          | some v => v.1
          | none => z))
      have hz_not_prev : z ∉ prev := fun h => by
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
        exact hz (Set.mem_iUnion.mpr ⟨j.1, hj⟩)
      have hz_match : Matches prev e f z := by
        intro t v hv
        dsimp only [f]
        congr 2
        ext m
        simp [hv]
      have hex : ∃ a : α, a ∉ prev ∧ Matches prev e f a := ⟨z, hz_not_prev, hz_match⟩
      let a := Classical.choose hex
      have ha_spec := Classical.choose_spec hex
      have ha_mem : a ∈ M i := by
        rw [hM_eq i]
        refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨(e, f), ?_⟩)
        dsimp only [wit]
        split_ifs with h'
        · rfl
        · exact (h' hex).elim
      ⟨a, ha_mem, ha_spec.1⟩
  let x : ι → α := fun i => (recPair i).1
  have hx_mem : ∀ i : ι, x i ∈ M i := fun i => (recPair i).2.1
  have hx_not_prev : ∀ i : ι, x i ∉ ⋃ j : Set.Iio i, M j.1 := fun i => (recPair i).2.2
  have hx_inj : Function.Injective x := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exfalso
      apply hx_not_prev j
      rw [← hij]
      exact Set.mem_iUnion.mpr ⟨⟨i, hlt⟩, hx_mem i⟩
    · exact heq
    · exfalso
      apply hx_not_prev i
      rw [hij]
      exact Set.mem_iUnion.mpr ⟨⟨j, hgt⟩, hx_mem j⟩
  have hx_hom : ∀ (i : ι) (s : Finset ι), s.card = n + 1 → (∀ j ∈ s, j < i) →
      c (insert (x i) (s.image x)) = c (insert z (s.image x)) := by
    intro i s hcard hs_lt
    have hrec_eq : recPair i =
        let prev : Set α := ⋃ j : Set.Iio i, M j.1
        have hle_out : #(Set.Iio i) ≤ #μ.out := by
          rw [mk_out]
          exact hIio_le i
        let e₀ : μ.out → Option (Set.Iio i) := Classical.choose (exists_option_surj hle_out)
        let e : μ.out → Option prev := fun k =>
          (e₀ k).map fun j => ⟨(recPair j.1).1, Set.mem_iUnion.mpr ⟨j, (recPair j.1).2.1⟩⟩
        let f : (Fin (n + 1) → μ.out) → γ := fun t =>
          c (insert z (Finset.univ.image fun m =>
            match e (t m) with
            | some v => v.1
            | none => z))
        have hz_not_prev : z ∉ prev := fun h => by
          obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
          exact hz (Set.mem_iUnion.mpr ⟨j.1, hj⟩)
        have hz_match : Matches prev e f z := by
          intro t v hv
          dsimp only [f]
          congr 2
          ext m
          simp [hv]
        have hex : ∃ a : α, a ∉ prev ∧ Matches prev e f a := ⟨z, hz_not_prev, hz_match⟩
        ⟨Classical.choose hex, by
          rw [hM_eq i]
          refine Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨(e, f), ?_⟩)
          dsimp only [wit]
          split_ifs with h'
          · rfl
          · exact (h' hex).elim, (Classical.choose_spec hex).1⟩ :=
      wellFounded_lt.fix_eq _ i
    set prev : Set α := ⋃ j : Set.Iio i, M j.1
    have hle_out : #(Set.Iio i) ≤ #μ.out := by
      rw [mk_out]
      exact hIio_le i
    set e₀ : μ.out → Option (Set.Iio i) := Classical.choose (exists_option_surj hle_out)
    have he₀_surj : ∀ j : Set.Iio i, ∃ k : μ.out, e₀ k = some j :=
      Classical.choose_spec (exists_option_surj hle_out)
    set e : μ.out → Option prev := fun k =>
      (e₀ k).map fun j => ⟨x j.1, Set.mem_iUnion.mpr ⟨j, hx_mem j.1⟩⟩
    set f : (Fin (n + 1) → μ.out) → γ := fun t =>
      c (insert z (Finset.univ.image fun m =>
        match e (t m) with
        | some v => v.1
        | none => z))
    have hz_not_prev : z ∉ prev := fun h => by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
      exact hz (Set.mem_iUnion.mpr ⟨j.1, hj⟩)
    have hz_match : Matches prev e f z := by
      intro t v hv
      dsimp only [f]
      congr 2
      ext m
      simp [hv]
    have hex : ∃ a : α, a ∉ prev ∧ Matches prev e f a := ⟨z, hz_not_prev, hz_match⟩
    have hxi_eq : x i = Classical.choose hex := congrArg Subtype.val hrec_eq
    have hxi_match : Matches prev e f (x i) := by
      rw [hxi_eq]
      exact (Classical.choose_spec hex).2
    let eqv : s ≃ Fin (n + 1) := s.equivFinOfCardEq hcard
    let u : Fin (n + 1) → Set.Iio i := fun m => ⟨(eqv.symm m).1, hs_lt _ (eqv.symm m).2⟩
    let t : Fin (n + 1) → μ.out := fun m => Classical.choose (he₀_surj (u m))
    let v : Fin (n + 1) → prev := fun m => ⟨x (u m).1, Set.mem_iUnion.mpr ⟨u m, hx_mem (u m).1⟩⟩
    have hv : ∀ m, e (t m) = some (v m) := by
      intro m
      dsimp only [e, t, v]
      rw [Classical.choose_spec (he₀_surj (u m))]
      rfl
    have himg : (Finset.univ.image fun m => (v m).1) = s.image x := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨(eqv.symm m).1, (eqv.symm m).2, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        refine ⟨eqv ⟨j, hj⟩, ?_⟩
        simp [v, u]
    have h1 := hxi_match t v hv
    have h2 := hz_match t v hv
    rw [himg] at h1 h2
    exact h1.trans h2.symm
  refine ⟨ι, hLO, hWF, x, z, ?_, hx_inj, hx_hom⟩
  rw [hι_card]
  exact Order.lt_succ μ

/-- **The Erdős–Rado theorem** (general `(r + 1)`-tuples form):
for any natural number `r`, infinite cardinal `κ`, type `α` with `iterExp r κ < #α`,
color type `γ` with `#γ ≤ κ`, and coloring `c : Finset α → γ`, there exist a color `i : γ`
and a subset `H : Set α` with `κ < #H` such that `c s = i` for every `(r + 1)`-element
subset `s ⊆ H`. -/
theorem erdos_rado_finset (r : ℕ) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {α γ : Type u} (hα : iterExp r κ < #α) (hγ : #γ ≤ κ) (c : Finset α → γ) :
    ∃ (i : γ) (H : Set α), κ < #H ∧
      ∀ s : Finset α, s.card = r + 1 → (↑s : Set α) ⊆ H → c s = i := by
  induction r generalizing α with
  | zero =>
    exact erdos_rado_base hκ hα hγ c
  | succ r ih =>
    classical
    have hμ : ℵ₀ ≤ iterExp r κ := aleph0_le_iterExp r hκ
    have hγ_le : #γ ≤ iterExp r κ := hγ.trans (le_iterExp r κ)
    obtain ⟨ι, hLO, hWF, x, z, hι_gt, hx_inj, hx_hom⟩ :=
      erdos_rado_step hμ r hα hγ_le c
    let _ : LinearOrder ι := hLO
    let _ : WellFoundedLT ι := hWF
    let c' : Finset ι → γ := fun s => c (insert z (s.image x))
    obtain ⟨col, H₀, hH₀_card, hH₀_hom⟩ := ih hι_gt c'
    refine ⟨col, x '' H₀, ?_, ?_⟩
    · rw [Cardinal.mk_image_eq hx_inj]
      exact hH₀_card
    · intro T hT_card hT_sub
      have hT_mem : ∀ y ∈ T, ∃ j ∈ H₀, x j = y := fun y hy => hT_sub hy
      let S : Finset ι := T.attach.image fun y => Classical.choose (hT_mem y.1 y.2)
      have hS_sub : (↑S : Set ι) ⊆ H₀ := by
        intro j hj
        simp only [Finset.mem_coe, S, Finset.mem_image, Finset.mem_attach, true_and,
          Subtype.exists] at hj
        obtain ⟨y, hy, rfl⟩ := hj
        exact (Classical.choose_spec (hT_mem y hy)).1
      have hS_image : S.image x = T := by
        ext y
        simp only [Finset.mem_image, S, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨_, ⟨y', hy', rfl⟩, rfl⟩
          rw [(Classical.choose_spec (hT_mem y' hy')).2]
          exact hy'
        · intro hy
          exact ⟨Classical.choose (hT_mem y hy), ⟨y, hy, rfl⟩,
            (Classical.choose_spec (hT_mem y hy)).2⟩
      have hS_card : S.card = r + 2 := by
        rw [← Finset.card_image_of_injective S hx_inj, hS_image, hT_card]
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let m : ι := S.max' hS_ne
      have hm_mem : m ∈ S := Finset.max'_mem S hS_ne
      let S' : Finset ι := S.erase m
      have hS'_card : S'.card = r + 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hS_card]
        omega
      have hS'_lt : ∀ j ∈ S', j < m := by
        intro j hj
        have hne : j ≠ m := Finset.ne_of_mem_erase hj
        have hle : j ≤ m := Finset.le_max' S j (Finset.mem_of_mem_erase hj)
        exact lt_of_le_of_ne hle hne
      have hS'_sub : (↑S' : Set ι) ⊆ H₀ := by
        intro j hj
        exact hS_sub (Finset.mem_of_mem_erase hj)
      have hT_eq : T = insert (x m) (S'.image x) := by
        rw [← hS_image, ← Finset.image_insert, Finset.insert_erase hm_mem]
      rw [hT_eq, hx_hom m S' hS'_card hS'_lt]
      exact hH₀_hom S' hS'_card hS'_sub

/-- **The Erdős–Rado theorem (pairs case, `(2 ^ κ)^+ → (κ^+)^2_κ`)**:
for any infinite cardinal `κ`, type `α` with `2 ^ κ < #α`, color type `γ` with `#γ ≤ κ`,
and symmetric coloring `c : α → α → γ`, there exist a color `i : γ` and a subset `H : Set α`
with `κ < #H` such that `c x y = i` for all distinct `x, y ∈ H`. -/
theorem erdos_rado_pairs {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {α γ : Type u} (hα : 2 ^ κ < #α) (hγ : #γ ≤ κ)
    (c : α → α → γ) (hc : ∀ x y, c x y = c y x) :
    ∃ (i : γ) (H : Set α), κ < #H ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c x y = i := by
  classical
  by_cases hγ_ne : Nonempty γ
  · let default : γ := Classical.arbitrary γ
    let c' : Finset α → γ := fun s =>
      if h : ∃ p : α × α, p.1 ≠ p.2 ∧ s = {p.1, p.2}
      then c (Classical.choose h).1 (Classical.choose h).2
      else default
    have hα' : iterExp 1 κ < #α := by simpa [iterExp] using hα
    obtain ⟨i, H, hH_card, hH_hom⟩ := erdos_rado_finset 1 hκ hα' hγ c'
    refine ⟨i, H, hH_card, fun x hx y hy hxy => ?_⟩
    have hcard : ({x, y} : Finset α).card = 2 := Finset.card_pair hxy
    have hsub : (↑({x, y} : Finset α) : Set α) ⊆ H := by
      intro z hz
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl <;> assumption
    have hhom := hH_hom {x, y} hcard hsub
    have hex : ∃ p : α × α, p.1 ≠ p.2 ∧ ({x, y} : Finset α) = {p.1, p.2} := ⟨(x, y), hxy, rfl⟩
    simp only [c', hex, ↓reduceDIte] at hhom
    let a := (Classical.choose hex).1
    let b := (Classical.choose hex).2
    have hhom' : c a b = i := hhom
    have hne' : a ≠ b := (Classical.choose_spec hex).1
    have heq' : ({x, y} : Finset α) = {a, b} := (Classical.choose_spec hex).2
    have ha : a ∈ ({x, y} : Finset α) := by rw [heq']; simp
    have hb : b ∈ ({x, y} : Finset α) := by rw [heq']; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2
    · exact (hne' (h1.trans h2.symm)).elim
    · rw [h1, h2] at hhom'; exact hhom'
    · rw [h1, h2, hc] at hhom'; exact hhom'
    · exact (hne' (h1.trans h2.symm)).elim
  · exfalso
    have hα_ne : Nonempty α := by
      rw [← Cardinal.mk_ne_zero_iff]
      exact ((by exact zero_le : (0 : Cardinal.{u}) ≤ 2 ^ κ).trans_lt hα).ne'
    have x := Classical.arbitrary α
    exact hγ_ne ⟨c x x⟩

/-- **The Erdős–Rado theorem (unordered pairs `Sym2` form)**:
for any infinite cardinal `κ`, type `α` with `2 ^ κ < #α`, color type `γ` with `#γ ≤ κ`,
and coloring `c : Sym2 α → γ`, there exist a color `i : γ` and a subset `H : Set α` with
`κ < #H` such that `c s(x, y) = i` for all distinct `x, y ∈ H`. -/
theorem erdos_rado_sym2 {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {α γ : Type u} (hα : 2 ^ κ < #α) (hγ : #γ ≤ κ) (c : Sym2 α → γ) :
    ∃ (i : γ) (H : Set α), κ < #H ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c s(x, y) = i :=
  erdos_rado_pairs hκ hα hγ (fun x y => c s(x, y)) (fun x y => by rw [Sym2.eq_swap])

/-- **Graph-theoretic Erdős–Rado theorem**: every simple graph on a type `α` with `2 ^ κ < #α`
(for infinite `κ`) contains either a clique or an independent set of cardinality `> κ`. -/
theorem erdos_rado_graph {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    {α : Type u} (hα : 2 ^ κ < #α) (G : SimpleGraph α) :
    ∃ H : Set α, κ < #H ∧ (G.IsClique H ∨ G.IsIndepSet H) := by
  classical
  have hbool : #(ULift.{u} Bool) ≤ κ := by
    rw [mk_uLift, mk_fintype, Fintype.card_bool, lift_natCast]
    exact (natCast_lt_aleph0 (n := 2)).le.trans hκ
  let c : α → α → ULift.{u} Bool := fun x y => ULift.up (decide (G.Adj x y))
  have hc : ∀ x y, c x y = c y x := fun x y => by
    simp only [c, ULift.up.injEq, decide_eq_decide]
    exact G.adj_comm x y
  obtain ⟨⟨b⟩, H, hH_card, hH_hom⟩ := erdos_rado_pairs hκ hα hbool c hc
  refine ⟨H, hH_card, ?_⟩
  cases b with
  | true =>
    left
    intro x hx y hy hxy
    have := hH_hom x hx y hy hxy
    simpa [c] using this
  | false =>
    right
    intro x hx y hy hxy
    have := hH_hom x hx y hy hxy
    simpa [c] using this

/-- **Continuum specialization of the Erdős–Rado theorem (`𝔠⁺ → (ℵ₁)²_{ℵ₀}`)**:
for any countable coloring of pairs from a type of cardinality strictly greater than the continuum
`𝔠 = 2 ^ ℵ₀`, there exists an uncountable monochromatic subset. -/
theorem erdos_rado_continuum {α γ : Type u} (hα : Cardinal.continuum < #α)
    (hγ : #γ ≤ ℵ₀) (c : α → α → γ) (hc : ∀ x y, c x y = c y x) :
    ∃ (i : γ) (H : Set α), ℵ₀ < #H ∧
      ∀ x ∈ H, ∀ y ∈ H, x ≠ y → c x y = i := by
  rw [Cardinal.continuum] at hα
  exact erdos_rado_pairs le_rfl hα hγ c hc

end ErdosRado

end
