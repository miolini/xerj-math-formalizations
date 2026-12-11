module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Kövari–Sós–Turán Theorem

This file formalizes the **Kövari–Sós–Turán theorem** in extremal graph theory:

* `KovariSosTuran.IsKstFree`: `G` contains no copy of the complete bipartite graph `K_{s, t}`.
* `KovariSosTuran.kovari_sos_turan_double_counting`: for a finite `K_{s, t}`-free graph `G`
  on `n` vertices (`1 ≤ s`, `1 ≤ t`),
  `∑ v, Nat.choose (G.degree v) s ≤ (t - 1) * Nat.choose n s`.
* `KovariSosTuran.kovari_sos_turan`: the **Kövari–Sós–Turán bound**:
  `(2 * G.edgeFinset.card : ℝ) ≤ (t - 1 : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) + (s - 1 : ℝ) * n`.
* `KovariSosTuran.kovari_sos_turan_edges`: the edge-count bound
  `(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * ((t - 1 : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) + (s - 1 : ℝ) * n)`.
* `KovariSosTuran.reiman_c4_bound`: **Reiman's theorem** for `K_{2, 2}`-free (`C₄`-free) graphs:
  `(G.edgeFinset.card : ℝ) ≤ (1 / 4 : ℝ) * n * (1 + Real.sqrt (4 * n - 3))` (for `n ≥ 1`, and `≤ 1/2 * ...`).
-/

namespace KovariSosTuran

private lemma factorial_mul_choose_eq_prod (m s : ℕ) :
    Nat.factorial s * Nat.choose m s = ∏ i ∈ Finset.range s, (m - i) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]

private lemma prod_sub_ge_pow {m s : ℕ} (hms : s ≤ m) :
    (m - (s - 1)) ^ s ≤ ∏ i ∈ Finset.range s, (m - i) := by
  have hle : ∀ i ∈ Finset.range s, m - (s - 1) ≤ m - i := by
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    omega
  calc (m - (s - 1)) ^ s
      = ∏ _i ∈ Finset.range s, (m - (s - 1)) := by simp
    _ ≤ ∏ i ∈ Finset.range s, (m - i) := Finset.prod_le_prod hle

private lemma prod_sub_le_pow_nat (n s : ℕ) :
    ∏ i ∈ Finset.range s, (n - i) ≤ n ^ s := by
  calc ∏ i ∈ Finset.range s, (n - i)
      ≤ ∏ _i ∈ Finset.range s, n := Finset.prod_le_prod fun i _ => Nat.sub_le n i
    _ = n ^ s := by simp

private lemma max_sub_pow_le_factorial_mul_choose (m s : ℕ) (hs : 1 ≤ s) :
    (max ((m : ℝ) - ((s : ℝ) - 1)) 0) ^ s ≤
      (Nat.factorial s : ℝ) * (Nat.choose m s : ℝ) := by
  by_cases hm : s ≤ m
  · have hsub : 0 ≤ (m : ℝ) - ((s : ℝ) - 1) := by
      have h1 : (s : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    rw [max_eq_left hsub]
    have hnat : (m - (s - 1)) ^ s ≤ Nat.factorial s * Nat.choose m s := by
      rw [factorial_mul_choose_eq_prod]
      exact prod_sub_ge_pow hm
    have hreal : ((m - (s - 1) : ℕ) : ℝ) ^ s ≤ ((Nat.factorial s * Nat.choose m s : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hcast_sub : ((m - (s - 1) : ℕ) : ℝ) = (m : ℝ) - ((s : ℝ) - 1) := by
      have hs1 : s - 1 ≤ m := by omega
      rw [Nat.cast_sub hs1, Nat.cast_sub hs, Nat.cast_one]
    rw [hcast_sub] at hreal
    simpa [Nat.cast_mul] using hreal
  · have hm_lt : m ≤ s - 1 := by omega
    have hsub : (m : ℝ) - ((s : ℝ) - 1) ≤ 0 := by
      have h1 : (m : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hm_lt
      rw [Nat.cast_sub hs, Nat.cast_one] at h1
      linarith
    rw [max_eq_right hsub, zero_pow (by omega : s ≠ 0)]
    positivity

private lemma convexOn_max_sub_pow (s : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => (max (x - ((s : ℝ) - 1)) 0) ^ s) := by
  have haff : ConvexOn ℝ Set.univ (fun x : ℝ => x - ((s : ℝ) - 1)) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
    have : a • x + b • y - ((s : ℝ) - 1) =
        a • (x - ((s : ℝ) - 1)) + b • (y - ((s : ℝ) - 1)) := by
      simp only [smul_eq_mul]
      linear_combination ((s : ℝ) - 1) * hab
    dsimp only
    rw [this]
  have hmax : ConvexOn ℝ Set.univ (fun x : ℝ => max (x - ((s : ℝ) - 1)) 0) :=
    haff.sup (convexOn_const 0 convex_univ)
  exact hmax.pow (fun x _ => le_max_right _ _) s

public section

/-- A simple graph `G` is `K_{s, t}`-free if there are no disjoint vertex subsets `A, B`
of sizes `s` and `t` such that every vertex in `A` is adjacent to every vertex in `B`. -/
def IsKstFree {V : Type*} (G : SimpleGraph V) (s t : ℕ) : Prop :=
  ¬ ∃ (A B : Finset V), A.card = s ∧ B.card = t ∧ Disjoint A B ∧
    ∀ a ∈ A, ∀ b ∈ B, G.Adj a b

/-- **Kövari–Sós–Turán double-counting inequality**:
in a finite `K_{s, t}`-free graph `G` on `n` vertices (`1 ≤ s`, `1 ≤ t`),
`∑ v, Nat.choose (G.degree v) s ≤ (t - 1) * Nat.choose n s`. -/
theorem kovari_sos_turan_double_counting {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (_hs : 1 ≤ s) (_ht : 1 ≤ t)
    (hfree : IsKstFree G s t) :
    ∑ v : V, Nat.choose (G.degree v) s ≤ (t - 1) * Nat.choose (Fintype.card V) s := by
  let stars : Finset (Finset V × V) :=
    (Finset.univ.powersetCard s ×ˢ Finset.univ).filter fun p => ∀ u ∈ p.1, G.Adj u p.2
  have hLHS : stars.card = ∑ v : V, Nat.choose (G.degree v) s := by
    have hfib : stars = Finset.univ.biUnion fun v : V =>
        ((G.neighborFinset v).powersetCard s).map
          ⟨fun S => (S, v), fun S₁ S₂ h => (Prod.ext_iff.mp h).1⟩ := by
      ext ⟨S, v⟩
      simp only [stars, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_univ, and_true, true_and, Finset.mem_biUnion, Finset.mem_map, Prod.ext_iff]
      constructor
      · rintro ⟨⟨_, hcard⟩, hadj⟩
        refine ⟨v, S, ⟨fun u hu => ?_, hcard⟩, rfl, rfl⟩
        exact (G.mem_neighborFinset v u).mpr (hadj u hu).symm
      · rintro ⟨v', S', ⟨hsub, hcard⟩, rfl, rfl⟩
        refine ⟨⟨Finset.subset_univ _, hcard⟩, fun u hu => ?_⟩
        exact ((G.mem_neighborFinset v' u).mp (hsub hu)).symm
    rw [hfib, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_map, Finset.card_powersetCard, G.card_neighborFinset_eq_degree]
    · intro v₁ _ v₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨S, v⟩ hv₁ hv₂
      simp only [Finset.mem_map, Prod.ext_iff] at hv₁ hv₂
      obtain ⟨_, _, _, rfl⟩ := hv₁
      obtain ⟨_, _, _, hv⟩ := hv₂
      exact hne hv.symm
  have hRHS : stars.card ≤ (t - 1) * Nat.choose (Fintype.card V) s := by
    let emb : Finset V → V ↪ (Finset V × V) :=
      fun S => ⟨fun v => (S, v), fun _ _ h => (Prod.ext_iff.mp h).2⟩
    have hfib : stars = (Finset.univ.powersetCard s).biUnion fun S : Finset V =>
        (Finset.univ.filter fun v : V => ∀ u ∈ S, G.Adj u v).map (emb S) := by
      ext ⟨S, v⟩
      simp only [stars, Finset.mem_filter, Finset.mem_product, Finset.mem_powersetCard,
        Finset.mem_univ, and_true, true_and, Finset.mem_biUnion, Finset.mem_map, emb, Prod.ext_iff]
      constructor
      · rintro ⟨⟨_, hcard⟩, hadj⟩
        exact ⟨S, ⟨Finset.subset_univ _, hcard⟩, v, hadj, rfl, rfl⟩
      · rintro ⟨S', hS', v', hadj, rfl, rfl⟩
        exact ⟨hS', hadj⟩
    rw [hfib, Finset.card_biUnion]
    · have hle : ∀ S ∈ Finset.univ.powersetCard s,
          ((Finset.univ.filter fun v : V => ∀ u ∈ S, G.Adj u v).map (emb S)).card ≤ t - 1 := by
        intro S hS
        rw [Finset.card_map]
        by_contra hgt
        push Not at hgt
        have hge : t ≤ (Finset.univ.filter fun v : V => ∀ u ∈ S, G.Adj u v).card := by omega
        obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hge
        have hS_card : S.card = s := (Finset.mem_powersetCard.mp hS).2
        have hdisj : Disjoint S B := by
          rw [Finset.disjoint_left]
          intro u huS huB
          have hadj := (Finset.mem_filter.mp (hB_sub huB)).2 u huS
          exact G.loopless.irrefl u hadj
        have hadj : ∀ a ∈ S, ∀ b ∈ B, G.Adj a b := fun a ha b hb =>
          (Finset.mem_filter.mp (hB_sub hb)).2 a ha
        exact hfree ⟨S, B, hS_card, hB_card, hdisj, hadj⟩
      calc (∑ S ∈ Finset.univ.powersetCard s,
              ((Finset.univ.filter fun v : V => ∀ u ∈ S, G.Adj u v).map (emb S)).card)
          ≤ ∑ _S ∈ Finset.univ.powersetCard s, (t - 1) := Finset.sum_le_sum hle
        _ = (t - 1) * Nat.choose (Fintype.card V) s := by
            simp [Finset.card_powersetCard, mul_comm]
    · intro S₁ _ S₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨S, v⟩ h₁ h₂
      simp only [Finset.mem_map, emb, Prod.ext_iff] at h₁ h₂
      obtain ⟨_, _, rfl, _⟩ := h₁
      obtain ⟨_, _, hS, _⟩ := h₂
      exact hne hS.symm
  rw [← hLHS]
  exact hRHS

/-- **Kövari–Sós–Turán theorem**:
for a finite `K_{s, t}`-free graph `G` on `n = Fintype.card V` vertices (`1 ≤ s`, `1 ≤ t`),
`2 * |E(G)| ≤ (t - 1) ^ (1 / s) * n ^ (2 - 1 / s) + (s - 1) * n`. -/
theorem kovari_sos_turan {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hfree : IsKstFree G s t) :
    (2 * (G.edgeFinset.card : ℝ)) ≤
      ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) +
        ((s - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) := by
  let n : ℕ := Fintype.card V
  by_cases hn0 : n = 0
  · have : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
    have hE0 : G.edgeFinset.card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e _
      induction e using Sym2.ind with
      | _ u _ => exact IsEmpty.false u
    simp only [hE0, Nat.cast_zero, mul_zero]
    change 0 ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) +
      ((s - 1 : ℕ) : ℝ) * (n : ℝ)
    rw [hn0]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
    let dbar : ℝ := (2 * (G.edgeFinset.card : ℝ)) / (n : ℝ)
    by_cases hle : dbar ≤ ((s - 1 : ℕ) : ℝ)
    · have h2E : (2 * (G.edgeFinset.card : ℝ)) ≤ ((s - 1 : ℕ) : ℝ) * (n : ℝ) := by
        rwa [div_le_iff₀ hn_pos] at hle
      have hnonneg : 0 ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) := by
        positivity
      linarith
    · push Not at hle
      have hs1_cast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub hs, Nat.cast_one]
      let φ : ℝ → ℝ := fun x => (max (x - ((s : ℝ) - 1)) 0) ^ s
      have hconv : ConvexOn ℝ Set.univ φ := convexOn_max_sub_pow s
      have hjensen : (n : ℝ) * φ dbar ≤ ∑ v : V, φ (G.degree v : ℝ) := by
        have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        have hdbar_eq : dbar = ∑ v : V, ((1 / (n : ℝ)) • (G.degree v : ℝ)) := by
          simp only [dbar, smul_eq_mul, ← Finset.mul_sum, hsum_deg]
          ring
        have h1 : φ (∑ v : V, (1 / (n : ℝ)) • (G.degree v : ℝ)) ≤
            ∑ v : V, (1 / (n : ℝ)) • φ (G.degree v : ℝ) :=
          hconv.map_sum_le (fun _ _ => by positivity) (by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            change (n : ℝ) * (1 / (n : ℝ)) = 1
            field_simp) (fun _ _ => Set.mem_univ _)
        rw [← hdbar_eq] at h1
        simp only [smul_eq_mul, ← Finset.mul_sum] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
        have hcancel : (n : ℝ) * ((1 / (n : ℝ)) * ∑ v : V, φ (G.degree v : ℝ)) =
            ∑ v : V, φ (G.degree v : ℝ) := by
          field_simp
        rwa [hcancel] at h2
      have hphi_sum : (∑ v : V, φ (G.degree v : ℝ)) ≤
          (Nat.factorial s : ℝ) * (∑ v : V, (Nat.choose (G.degree v) s : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun v _ => max_sub_pow_le_factorial_mul_choose (G.degree v) s hs
      have hdc : (∑ v : V, Nat.choose (G.degree v) s) ≤ (t - 1) * Nat.choose n s :=
        kovari_sos_turan_double_counting G hs ht hfree
      have hdc_real : (Nat.factorial s : ℝ) * (∑ v : V, (Nat.choose (G.degree v) s : ℝ)) ≤
          ((t - 1 : ℕ) : ℝ) * (Nat.factorial s * Nat.choose n s : ℝ) := by
        have hnat : Nat.factorial s * ∑ v : V, Nat.choose (G.degree v) s ≤
            (t - 1) * (Nat.factorial s * Nat.choose n s) := by
          calc Nat.factorial s * ∑ v : V, Nat.choose (G.degree v) s
              ≤ Nat.factorial s * ((t - 1) * Nat.choose n s) := Nat.mul_le_mul_left _ hdc
            _ = (t - 1) * (Nat.factorial s * Nat.choose n s) := by ring
        have hcast : ((Nat.factorial s * ∑ v : V, Nat.choose (G.degree v) s : ℕ) : ℝ) ≤
            (((t - 1) * (Nat.factorial s * Nat.choose n s) : ℕ) : ℝ) := by
          exact_mod_cast hnat
        simpa [Nat.cast_sum, Nat.cast_mul] using hcast
      have hprod_le : (Nat.factorial s * Nat.choose n s : ℝ) ≤ (n : ℝ) ^ s := by
        have hnat : Nat.factorial s * Nat.choose n s ≤ n ^ s := by
          rw [factorial_mul_choose_eq_prod]
          exact prod_sub_le_pow_nat n s
        exact_mod_cast hnat
      have hbound_pow : (n : ℝ) * (dbar - ((s : ℝ) - 1)) ^ s ≤
          ((t - 1 : ℕ) : ℝ) * (n : ℝ) ^ s := by
        have hsub_pos : 0 ≤ dbar - ((s : ℝ) - 1) := by linarith [hs1_cast]
        have hphi_dbar : φ dbar = (dbar - ((s : ℝ) - 1)) ^ s := by
          simp [φ, max_eq_left hsub_pos]
        rw [← hphi_dbar]
        calc (n : ℝ) * φ dbar
            ≤ ∑ v : V, φ (G.degree v : ℝ) := hjensen
          _ ≤ (Nat.factorial s : ℝ) * (∑ v : V, (Nat.choose (G.degree v) s : ℝ)) := hphi_sum
          _ ≤ ((t - 1 : ℕ) : ℝ) * (Nat.factorial s * Nat.choose n s : ℝ) := hdc_real
          _ ≤ ((t - 1 : ℕ) : ℝ) * (n : ℝ) ^ s := by
              exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      have hbound_div : (dbar - ((s : ℝ) - 1)) ^ s ≤
          ((t - 1 : ℕ) : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1) := by
        have hpow_eq : (n : ℝ) ^ s = (n : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1) := by
          rw [← Real.rpow_natCast (n : ℝ) s, ← Real.rpow_one_add' (le_of_lt hn_pos)
            (by linarith : (1 : ℝ) + ((s : ℝ) - 1) ≠ 0)]
          congr 1
          ring
        rw [hpow_eq] at hbound_pow
        have : (n : ℝ) * (dbar - ((s : ℝ) - 1)) ^ s ≤
            (n : ℝ) * (((t - 1 : ℕ) : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1)) := by
          linarith
        exact le_of_mul_le_mul_left this hn_pos
      have hsub_pos : 0 ≤ dbar - ((s : ℝ) - 1) := by linarith [hs1_cast]
      have hrpow : ((dbar - ((s : ℝ) - 1)) ^ s) ^ (1 / (s : ℝ)) ≤
          (((t - 1 : ℕ) : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1)) ^ (1 / (s : ℝ)) :=
        Real.rpow_le_rpow (pow_nonneg hsub_pos s) hbound_div (by positivity)
      have hlhs_rpow : ((dbar - ((s : ℝ) - 1)) ^ s) ^ (1 / (s : ℝ)) = dbar - ((s : ℝ) - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hsub_pos]
        simp [ne_of_gt hs_pos]
      have hrhs_rpow : (((t - 1 : ℕ) : ℝ) * (n : ℝ) ^ ((s : ℝ) - 1)) ^ (1 / (s : ℝ)) =
          ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) := by
        rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hn_pos) _),
          ← Real.rpow_mul (le_of_lt hn_pos)]
        congr 2
        field_simp
      rw [hlhs_rpow, hrhs_rpow] at hrpow
      have hdbar_le : dbar ≤ ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
          ((s - 1 : ℕ) : ℝ) := by
        linarith [hs1_cast]
      have h2E : (2 * (G.edgeFinset.card : ℝ)) = dbar * (n : ℝ) := by
        dsimp [dbar]
        field_simp
      rw [h2E]
      calc dbar * (n : ℝ)
          ≤ (((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
              ((s - 1 : ℕ) : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hdbar_le (le_of_lt hn_pos)
        _ = ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * ((n : ℝ) ^ (1 - 1 / (s : ℝ)) * (n : ℝ) ^ (1 : ℝ)) +
              ((s - 1 : ℕ) : ℝ) * (n : ℝ) := by
            simp only [Real.rpow_one]
            ring
        _ = ((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (n : ℝ) ^ (2 - 1 / (s : ℝ)) +
              ((s - 1 : ℕ) : ℝ) * (n : ℝ) := by
            rw [← Real.rpow_add hn_pos]
            congr 3
            ring

/-- **Kövari–Sós–Turán theorem (edge-count form)**:
`(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * ((t - 1) ^ (1 / s) * n ^ (2 - 1 / s) + (s - 1) * n)`. -/
theorem kovari_sos_turan_edges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hfree : IsKstFree G s t) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * (((t - 1 : ℕ) : ℝ) ^ (1 / (s : ℝ)) * (Fintype.card V : ℝ) ^ (2 - 1 / (s : ℝ)) +
        ((s - 1 : ℕ) : ℝ) * (Fintype.card V : ℝ)) := by
  linarith [kovari_sos_turan G hs ht hfree]

/-- **Reiman's theorem (`C₄ = K_{2, 2}`-free bound)**:
for any finite `K_{2, 2}`-free graph `G` on `n ≥ 1` vertices,
`|E(G)| ≤ (1 / 4) * n * (1 + √(4n - 3))`. -/
theorem reiman_c4_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hfree : IsKstFree G 2 2) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 4 : ℝ) * (Fintype.card V : ℝ) * (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) := by
  let n : ℝ := Fintype.card V
  let E : ℝ := G.edgeFinset.card
  have hn1 : 1 ≤ n := by dsimp [n]; exact_mod_cast hn
  have hn_pos : 0 < n := by linarith
  have hdc2 : ∑ v : V, 2 * Nat.choose (G.degree v) 2 ≤ 2 * Nat.choose (Fintype.card V) 2 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ v : V, Nat.choose (G.degree v) 2 ≤ Nat.choose (Fintype.card V) 2 := by
      simpa using kovari_sos_turan_double_counting G (by norm_num) (by norm_num) hfree
    linarith
  have hcs : (2 * E) ^ 2 ≤ n * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
    have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = 2 * E := by
      dsimp [E]
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    rw [← hsum_deg]
    simpa [n] using (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun v : V => (G.degree v : ℝ)))
  have hchoose_deg : ∑ v : V, (G.degree v : ℝ) ^ 2 - 2 * E ≤ n * (n - 1) := by
    have hnat_deg : ∀ v : V, 2 * Nat.choose (G.degree v) 2 = G.degree v * (G.degree v - 1) := by
      intro v
      have := Nat.descFactorial_eq_factorial_mul_choose (G.degree v) 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial_two] at this
      rw [← this, Nat.sub_zero, mul_comm]
    have hnat_n : 2 * Nat.choose (Fintype.card V) 2 = Fintype.card V * (Fintype.card V - 1) := by
      have := Nat.descFactorial_eq_factorial_mul_choose (Fintype.card V) 2
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.factorial_two] at this
      rw [← this, Nat.sub_zero, mul_comm]
    have hreal_dc : (∑ v : V, (G.degree v : ℝ) * ((G.degree v : ℝ) - 1)) ≤ n * (n - 1) := by
      have h1 : (∑ v : V, G.degree v * (G.degree v - 1)) ≤ Fintype.card V * (Fintype.card V - 1) := by
        simpa [hnat_deg, hnat_n] using hdc2
      have h2 : ((∑ v : V, G.degree v * (G.degree v - 1) : ℕ) : ℝ) ≤
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
        exact_mod_cast h1
      have hlhs : ((∑ v : V, G.degree v * (G.degree v - 1) : ℕ) : ℝ) =
          ∑ v : V, (G.degree v : ℝ) * ((G.degree v : ℝ) - 1) := by
        rw [Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hv : G.degree v = 0
        · simp [hv]
        · have hv1 : 1 ≤ G.degree v := Nat.pos_of_ne_zero hv
          rw [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_one]
      have hrhs : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) = n * (n - 1) := by
        dsimp [n]
        rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
      linarith
    have hsum_deg : (∑ v : V, (G.degree v : ℝ)) = 2 * E := by
      dsimp [E]
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hsplit : (∑ v : V, (G.degree v : ℝ) * ((G.degree v : ℝ) - 1)) =
        ∑ v : V, (G.degree v : ℝ) ^ 2 - 2 * E := by
      rw [← hsum_deg, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    linarith
  have hquad : 4 * E ^ 2 - 2 * n * E ≤ n ^ 2 * (n - 1) := by
    have h1 : (2 * E) ^ 2 ≤ n * (2 * E + n * (n - 1)) := by
      calc (2 * E) ^ 2 ≤ n * ∑ v : V, (G.degree v : ℝ) ^ 2 := hcs
        _ ≤ n * (2 * E + n * (n - 1)) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hn_pos)
    linarith
  have hsq : (4 * E - n) ^ 2 ≤ (n * Real.sqrt (4 * n - 3)) ^ 2 := by
    have h4n3 : 0 ≤ 4 * n - 3 := by linarith
    rw [mul_pow, Real.sq_sqrt h4n3]
    linarith
  have hle_abs : 4 * E - n ≤ n * Real.sqrt (4 * n - 3) := by
    have hnonneg : 0 ≤ n * Real.sqrt (4 * n - 3) := by positivity
    exact (abs_le.mp (sq_le_sq.mp hsq |>.trans_eq (by simp [abs_of_nonneg hnonneg]))).2
  linarith

/-- Reiman's `C₄`-free bound in the weaker `1 / 2` form:
`(G.edgeFinset.card : ℝ) ≤ (1 / 2 : ℝ) * n * (1 + Real.sqrt (4 * n - 3))`. -/
theorem reiman_c4_bound_half {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (hfree : IsKstFree G 2 2) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) * (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) := by
  have h := reiman_c4_bound G hn hfree
  have hnonneg : 0 ≤ (Fintype.card V : ℝ) * (1 + Real.sqrt (4 * (Fintype.card V : ℝ) - 3)) := by
    positivity
  linarith

end

end KovariSosTuran
