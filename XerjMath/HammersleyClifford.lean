module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The Hammersley–Clifford Theorem

This file formalizes the **Hammersley–Clifford theorem** (1971) for finite Markov random fields /
undirected graphical models: a strictly positive probability distribution `P : (V → A) → ℝ` on
configurations of a finite undirected graph `G : SimpleGraph V` satisfies the **pairwise Markov
property** with respect to `G` if and only if it is a **Gibbs distribution** factorizing as a
product of positive potential functions over the cliques of `G`.

## Main results

* `HammersleyClifford.IsPairwiseMarkov`: pairwise Markov property for `P : (V → A) → ℝ` with
  respect to `G : SimpleGraph V`: for every non-adjacent pair `u ≠ v` (`¬ G.Adj u v`),
  `P x * P (update (update x u a) v b) = P (update x u a) * P (update x v b)`.
* `HammersleyClifford.IsGibbs`: Gibbs factorization `P x = ∏ C ∈ cliques G, ψ C x` where each
  `ψ C` is strictly positive and depends only on the restriction of `x` to `C`.
* `HammersleyClifford.IsLogGibbs`: additive log-potential factorization over cliques of `G`.
* `HammersleyClifford.isPairwiseMarkov_of_isGibbs`: every Gibbs distribution satisfies the
  pairwise Markov property.
* `HammersleyClifford.isGibbs_of_isPairwiseMarkov`: every strictly positive distribution
  satisfying the pairwise Markov property is a Gibbs distribution (proved via Möbius inversion
  on `Finset V` relative to a fixed reference configuration `x₀`).
* `HammersleyClifford.hammersley_clifford`: **Hammersley–Clifford theorem**:
  `IsPairwiseMarkov G P ↔ IsGibbs G P` (for strictly positive `P`).
* `HammersleyClifford.hammersley_clifford_log`: additive log-potential form.
-/

public section

namespace HammersleyClifford

open Finset Function

variable {V A : Type*} [Fintype V] [DecidableEq V]

/-- The **pairwise Markov property** for a function `P : (V → A) → ℝ` with respect to a graph `G`:
for any two distinct non-adjacent vertices `u ≠ v` (`¬ G.Adj u v`), any configuration `x`, and any
values `a, b : A`, `P x * P (update (update x u a) v b) = P (update x u a) * P (update x v b)`. -/
@[expose] def IsPairwiseMarkov (G : SimpleGraph V) (P : (V → A) → ℝ) : Prop :=
  ∀ (u v : V), u ≠ v → ¬G.Adj u v → ∀ (x : V → A) (a b : A),
    P x * P (update (update x u a) v b) = P (update x u a) * P (update x v b)

/-- A function `P : (V → A) → ℝ` is a **Gibbs distribution** with respect to `G` if it factorizes
as a product of strictly positive clique potentials `ψ C`, each depending only on `x|_C`. -/
@[expose] def IsGibbs (G : SimpleGraph V) [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    (P : (V → A) → ℝ) : Prop :=
  ∃ ψ : Finset V → (V → A) → ℝ,
    (∀ C x, 0 < ψ C x) ∧
    (∀ C x y, (∀ w ∈ C, x w = y w) → ψ C x = ψ C y) ∧
    (∀ x, P x = ∏ C ∈ Finset.univ.filter (fun C : Finset V => G.IsClique (C : Set V)), ψ C x)

/-- Additive (log-potential) Gibbs factorization over the cliques of `G`. -/
@[expose] def IsLogGibbs (G : SimpleGraph V)
    [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    (f : (V → A) → ℝ) : Prop :=
  ∃ φ : Finset V → (V → A) → ℝ,
    (∀ C x y, (∀ w ∈ C, x w = y w) → φ C x = φ C y) ∧
    (∀ x, f x = ∑ C ∈ Finset.univ.filter (fun C : Finset V => G.IsClique (C : Set V)), φ C x)

/-- Easy direction: every Gibbs distribution with respect to `G` satisfies the pairwise Markov
property with respect to `G`. -/
theorem isPairwiseMarkov_of_isGibbs {G : SimpleGraph V}
    [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    {P : (V → A) → ℝ} (hG : IsGibbs G P) :
    IsPairwiseMarkov G P := by
  obtain ⟨ψ, _, hloc, hprod⟩ := hG
  intro u v huv hadj x a b
  rw [hprod x, hprod (update (update x u a) v b), hprod (update x u a), hprod (update x v b),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun C hC => ?_
  have hclq : G.IsClique (C : Set V) := (Finset.mem_filter.mp hC).2
  by_cases hu : u ∈ C
  · have hv : v ∉ C := fun hv => hadj (hclq hu hv huv)
    have h1 : ψ C x = ψ C (update x v b) := hloc C _ _ fun w hw => by
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [update, hne]
    have h2 : ψ C (update (update x u a) v b) = ψ C (update x u a) := hloc C _ _ fun w hw => by
      have hne : w ≠ v := fun h => hv (h ▸ hw)
      simp [update, hne]
    rw [h1, h2, mul_comm]
  · have h1 : ψ C x = ψ C (update x u a) := hloc C _ _ fun w hw => by
      have hne : w ≠ u := fun h => hu (h ▸ hw)
      simp [update, hne]
    have h2 : ψ C (update (update x u a) v b) = ψ C (update x v b) := hloc C _ _ fun w hw => by
      have hne : w ≠ u := fun h => hu (h ▸ hw)
      by_cases hwv : w = v
      · subst hwv; simp [update]
      · simp [update, hne, hwv]
    rw [h1, h2]

/-- Masked configuration agreeing with `x` on `S` and with reference state `x₀` outside `S`. -/
private def mask (x₀ : V → A) (S : Finset V) (x : V → A) : V → A :=
  fun w => if w ∈ S then x w else x₀ w

omit [Fintype V] in
private lemma alternating_sum_powerset (T : Finset V) :
    ∑ R ∈ T.powerset, (-1 : ℝ) ^ R.card = if T = ∅ then 1 else 0 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hcard : ∀ R ∈ T.powerset, (insert a R).card = R.card + 1 := fun R hR =>
          Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp hR h)
        have hsum : ∑ R ∈ T.powerset, (-1 : ℝ) ^ (insert a R).card =
            -∑ R ∈ T.powerset, (-1 : ℝ) ^ R.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun R hR => ?_
          rw [hcard R hR, pow_succ]
          ring
        rw [hsum, add_neg_cancel]
        simp [(Finset.insert_nonempty a T).ne_empty]
      · intro R₁ hR₁ R₂ hR₂ heq
        have h1 : a ∉ R₁ := fun h => ha (Finset.mem_powerset.mp hR₁ h)
        have h2 : a ∉ R₂ := fun h => ha (Finset.mem_powerset.mp hR₂ h)
        have := congrArg (fun s => s.erase a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    · rw [Finset.disjoint_left]
      intro R hR hmem
      rw [Finset.mem_image] at hmem
      obtain ⟨R', _, rfl⟩ := hmem
      exact ha (Finset.mem_powerset.mp hR (Finset.mem_insert_self a R'))

/-- Möbius inversion on `Finset V`: for any `g : Finset V → ℝ`,
`∑ C : Finset V, ∑ S ∈ C.powerset, (-1)^(C.card - S.card) * g S = g Finset.univ`. -/
private lemma mobius_inversion_finset (g : Finset V → ℝ) :
    ∑ C : Finset V, ∑ S ∈ C.powerset, (-1 : ℝ) ^ (C.card - S.card) * g S = g Finset.univ := by
  have hswap :
      ∑ C : Finset V, ∑ S ∈ C.powerset, (-1 : ℝ) ^ (C.card - S.card) * g S =
        ∑ S : Finset V, (∑ C ∈ Finset.univ.filter (fun C : Finset V => S ⊆ C),
          (-1 : ℝ) ^ (C.card - S.card)) * g S := by
    have h1 : ∀ C : Finset V,
        ∑ S ∈ C.powerset, (-1 : ℝ) ^ (C.card - S.card) * g S =
          ∑ S : Finset V, if S ⊆ C then (-1 : ℝ) ^ (C.card - S.card) * g S else 0 := by
      intro C
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hinner : ∀ S : Finset V,
      ∑ C ∈ Finset.univ.filter (fun C : Finset V => S ⊆ C), (-1 : ℝ) ^ (C.card - S.card) =
        if S = Finset.univ then 1 else 0 := by
    intro S
    have hbij : Finset.univ.filter (fun C : Finset V => S ⊆ C) =
        Sᶜ.powerset.image (fun R => S ∪ R) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powerset]
      constructor
      · intro hSC
        refine ⟨C \ S, fun w hw => ?_, Finset.union_sdiff_of_subset hSC⟩
        rw [Finset.mem_compl]
        exact (Finset.mem_sdiff.mp hw).2
      · rintro ⟨R, _, rfl⟩
        exact Finset.subset_union_left
    rw [hbij, Finset.sum_image]
    · have hcard : ∀ R ∈ Sᶜ.powerset, (S ∪ R).card - S.card = R.card := by
        intro R hR
        have hdisj : Disjoint S R := by
          rw [Finset.disjoint_left]
          intro w hwS hwR
          exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hR hwR)) hwS
        rw [Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]
      have hsum : ∑ R ∈ Sᶜ.powerset, (-1 : ℝ) ^ ((S ∪ R).card - S.card) =
          ∑ R ∈ Sᶜ.powerset, (-1 : ℝ) ^ R.card :=
        Finset.sum_congr rfl fun R hR => by rw [hcard R hR]
      rw [hsum, alternating_sum_powerset]
      by_cases hS : S = Finset.univ
      · subst hS; simp
      · have hne : Sᶜ ≠ ∅ := by
          intro h0
          apply hS
          ext w
          simp only [Finset.mem_univ, iff_true]
          by_contra hw
          have : w ∈ Sᶜ := Finset.mem_compl.mpr hw
          rw [h0] at this
          exact Finset.notMem_empty w this
        simp [hS, hne]
    · intro R₁ hR₁ R₂ hR₂ heq
      have hdisj₁ : Disjoint S R₁ := by
        rw [Finset.disjoint_left]
        intro w hwS hwR
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hR₁ hwR)) hwS
      have hdisj₂ : Disjoint S R₂ := by
        rw [Finset.disjoint_left]
        intro w hwS hwR
        exact (Finset.mem_compl.mp (Finset.mem_powerset.mp hR₂ hwR)) hwS
      have := congrArg (fun C => C \ S) heq
      simpa [Finset.union_sdiff_cancel_left hdisj₁, Finset.union_sdiff_cancel_left hdisj₂] using this
  simp_rw [hinner]
  simp

/-- Additive log-potential form of the hard direction: if `f : (V → A) → ℝ` satisfies the additive
pairwise Markov identity on non-adjacent pairs of `G`, then `f` is a sum of clique potentials. -/
theorem isLogGibbs_of_additive_markov [Nonempty A] {G : SimpleGraph V}
    [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    {f : (V → A) → ℝ}
    (hM : ∀ (u v : V), u ≠ v → ¬G.Adj u v → ∀ (x : V → A) (a b : A),
      f x + f (update (update x u a) v b) = f (update x u a) + f (update x v b)) :
    IsLogGibbs G f := by
  let x₀ : V → A := fun _ => Classical.arbitrary A
  let φ : Finset V → (V → A) → ℝ := fun C x =>
    ∑ S ∈ C.powerset, (-1 : ℝ) ^ (C.card - S.card) * f (mask x₀ S x)
  have hloc : ∀ C x y, (∀ w ∈ C, x w = y w) → φ C x = φ C y := by
    intro C x y hxy
    refine Finset.sum_congr rfl fun S hS => ?_
    congr 2
    funext w
    dsimp only [mask]
    split_ifs with hw
    · exact hxy w (Finset.mem_powerset.mp hS hw)
    · rfl
  have hvanish : ∀ C : Finset V, ¬G.IsClique (C : Set V) → ∀ x, φ C x = 0 := by
    intro C hnc x
    -- Pick two distinct non-adjacent vertices `u, v ∈ C`
    have hex : ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ ¬G.Adj u v := by
      by_contra hall
      push Not at hall
      apply hnc
      intro u hu v hv huv
      exact hall u hu v hv huv
    obtain ⟨u, huC, v, hvC, huv, hadj⟩ := hex
    let D : Finset V := (C.erase u).erase v
    have huD : u ∉ D := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
    have hvD : v ∉ D := Finset.notMem_erase v _
    have hC_eq : C = insert u (insert v D) := by
      have hv_er : v ∈ C.erase u := Finset.mem_erase.mpr ⟨huv.symm, hvC⟩
      rw [Finset.insert_erase hv_er, Finset.insert_erase huC]
    have hC_card : C.card = D.card + 2 := by
      have hv_in : u ∉ insert v D := by simp [huv, huD]
      rw [hC_eq, Finset.card_insert_of_notMem hv_in, Finset.card_insert_of_notMem hvD]
    -- Split `C.powerset` into 4 disjoint copies of `D.powerset`
    have hpow : ∑ S ∈ C.powerset, (-1 : ℝ) ^ (C.card - S.card) * f (mask x₀ S x) =
        ∑ T ∈ D.powerset, (-1 : ℝ) ^ (D.card - T.card) *
          (f (mask x₀ T x) + f (mask x₀ (insert u (insert v T)) x) -
           f (mask x₀ (insert u T) x) - f (mask x₀ (insert v T) x)) := by
      have hsplit1 : C.powerset = (insert v D).powerset ∪ (insert v D).powerset.image (insert u) := by
        rw [hC_eq, Finset.powerset_insert]
      have hdisj1 : Disjoint (insert v D).powerset ((insert v D).powerset.image (insert u)) := by
        rw [Finset.disjoint_left]
        intro S hS hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨S', _, rfl⟩ := hmem
        have hu_mem : u ∈ insert v D := Finset.mem_powerset.mp hS (Finset.mem_insert_self u S')
        simp [huv, huD] at hu_mem
      have hinj_u : Set.InjOn (insert u) ((insert v D).powerset : Set (Finset V)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : u ∉ S₁ := fun h => by
          have := Finset.mem_powerset.mp hS₁ h; simp [huv, huD] at this
        have h2 : u ∉ S₂ := fun h => by
          have := Finset.mem_powerset.mp hS₂ h; simp [huv, huD] at this
        have := congrArg (fun s => s.erase u) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      have hsplit2 : (insert v D).powerset = D.powerset ∪ D.powerset.image (insert v) :=
        Finset.powerset_insert D v
      have hdisj2 : Disjoint D.powerset (D.powerset.image (insert v)) := by
        rw [Finset.disjoint_left]
        intro S hS hmem
        rw [Finset.mem_image] at hmem
        obtain ⟨S', _, rfl⟩ := hmem
        exact hvD (Finset.mem_powerset.mp hS (Finset.mem_insert_self v S'))
      have hinj_v : Set.InjOn (insert v) (D.powerset : Set (Finset V)) := by
        intro S₁ hS₁ S₂ hS₂ heq
        have h1 : v ∉ S₁ := fun h => hvD (Finset.mem_powerset.mp hS₁ h)
        have h2 : v ∉ S₂ := fun h => hvD (Finset.mem_powerset.mp hS₂ h)
        have := congrArg (fun s => s.erase v) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_image hinj_u,
        hsplit2, Finset.sum_union hdisj2, Finset.sum_image hinj_v,
        Finset.sum_union hdisj2, Finset.sum_image hinj_v]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hTD : T ⊆ D := Finset.mem_powerset.mp hT
      have hT_le : T.card ≤ D.card := Finset.card_le_card hTD
      have huT : u ∉ T := fun h => huD (hTD h)
      have hvT : v ∉ T := fun h => hvD (hTD h)
      have hu_ivT : u ∉ insert v T := by simp [huv, huT]
      have hc1 : C.card - T.card = (D.card - T.card) + 2 := by omega
      have hc2 : C.card - (insert v T).card = (D.card - T.card) + 1 := by
        rw [Finset.card_insert_of_notMem hvT]; omega
      have hc3 : C.card - (insert u T).card = (D.card - T.card) + 1 := by
        rw [Finset.card_insert_of_notMem huT]; omega
      have hc4 : C.card - (insert u (insert v T)).card = D.card - T.card := by
        rw [Finset.card_insert_of_notMem hu_ivT, Finset.card_insert_of_notMem hvT]; omega
      rw [hc1, hc2, hc3, hc4, pow_add, pow_add]
      norm_num
      ring
    dsimp only [φ]
    rw [hpow]
    refine Finset.sum_eq_zero fun T _ => ?_
    let y : V → A := mask x₀ T x
    have hu_eq : mask x₀ (insert u T) x = update y u (x u) := by
      funext w
      by_cases hwu : w = u
      · subst hwu; simp [mask, update]
      · simp [mask, y, update, hwu]
    have hv_eq : mask x₀ (insert v T) x = update y v (x v) := by
      funext w
      by_cases hwv : w = v
      · subst hwv; simp [mask, update]
      · simp [mask, y, update, hwv]
    have huv_eq : mask x₀ (insert u (insert v T)) x = update (update y u (x u)) v (x v) := by
      funext w
      by_cases hwv : w = v
      · subst hwv; simp [mask, update]
      · by_cases hwu : w = u
        · subst hwu; simp [mask, update, hwv]
        · simp [mask, y, update, hwu, hwv]
    have hmarkov := hM u v huv hadj y (x u) (x v)
    rw [hu_eq, hv_eq, huv_eq]
    have hzero : f y + f (update (update y u (x u)) v (x v)) -
        f (update y u (x u)) - f (update y v (x v)) = 0 := by linarith
    rw [hzero, mul_zero]
  refine ⟨φ, hloc, fun x => ?_⟩
  have hmob := mobius_inversion_finset (fun S => f (mask x₀ S x))
  have huniv_mask : mask x₀ Finset.univ x = x := by
    funext w; simp [mask]
  rw [huniv_mask] at hmob
  rw [← hmob]
  symm
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun C _ => ?_
  split_ifs with hC
  · rfl
  · exact (hvanish C hC x).symm

/-- Hard direction: every strictly positive distribution satisfying the pairwise Markov property
with respect to `G` is a Gibbs distribution over the cliques of `G`. -/
theorem isGibbs_of_isPairwiseMarkov [Nonempty A] {G : SimpleGraph V}
    [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    {P : (V → A) → ℝ} (hpos : ∀ x, 0 < P x) (hM : IsPairwiseMarkov G P) :
    IsGibbs G P := by
  have hlogM : ∀ (u v : V), u ≠ v → ¬G.Adj u v → ∀ (x : V → A) (a b : A),
      Real.log (P x) + Real.log (P (update (update x u a) v b)) =
        Real.log (P (update x u a)) + Real.log (P (update x v b)) := by
    intro u v huv hadj x a b
    rw [← Real.log_mul (hpos _).ne' (hpos _).ne', ← Real.log_mul (hpos _).ne' (hpos _).ne',
      hM u v huv hadj x a b]
  obtain ⟨φ, hloc, hsum⟩ := isLogGibbs_of_additive_markov hlogM
  refine ⟨fun C x => Real.exp (φ C x), fun C x => Real.exp_pos _,
    fun C x y hxy => congrArg Real.exp (hloc C x y hxy), fun x => ?_⟩
  rw [← Real.exp_sum, ← hsum x, Real.exp_log (hpos x)]

/-- **The Hammersley–Clifford theorem** (1971):
for a finite undirected graph `G : SimpleGraph V`, nonempty state space `A`, and strictly positive
distribution `P : (V → A) → ℝ`, `P` satisfies the pairwise Markov property with respect to `G`
if and only if `P` is a Gibbs distribution over the cliques of `G`. -/
theorem hammersley_clifford [Nonempty A] (G : SimpleGraph V)
    [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    {P : (V → A) → ℝ} (hpos : ∀ x, 0 < P x) :
    IsPairwiseMarkov G P ↔ IsGibbs G P :=
  ⟨isGibbs_of_isPairwiseMarkov hpos, isPairwiseMarkov_of_isGibbs⟩

/-- **Hammersley–Clifford theorem (additive log-potential form)**:
for a strictly positive `P`, `IsPairwiseMarkov G P ↔ IsLogGibbs G (fun x => Real.log (P x))`. -/
theorem hammersley_clifford_log [Nonempty A] (G : SimpleGraph V)
    [DecidablePred fun C : Finset V => G.IsClique (C : Set V)]
    {P : (V → A) → ℝ} (hpos : ∀ x, 0 < P x) :
    IsPairwiseMarkov G P ↔ IsLogGibbs G (fun x => Real.log (P x)) := by
  rw [hammersley_clifford G hpos]
  constructor
  · rintro ⟨ψ, hψ_pos, hloc, hprod⟩
    refine ⟨fun C x => Real.log (ψ C x), fun C x y hxy => congrArg Real.log (hloc C x y hxy),
      fun x => ?_⟩
    dsimp only
    rw [hprod x, Real.log_prod fun C _ => (hψ_pos C x).ne']
  · rintro ⟨φ, hloc, hsum⟩
    refine ⟨fun C x => Real.exp (φ C x), fun C x => Real.exp_pos _,
      fun C x y hxy => congrArg Real.exp (hloc C x y hxy), fun x => ?_⟩
    rw [← Real.exp_sum, ← hsum x, Real.exp_log (hpos x)]

end HammersleyClifford

end
