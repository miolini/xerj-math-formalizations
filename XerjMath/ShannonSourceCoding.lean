module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.InformationTheory.Coding.Kraft
public import Mathlib.Tactic

/-!
# Shannon's Source Coding Theorem

This file formalizes **Shannon's source coding theorem** (Q2411312) for a finite discrete
memoryless source `p : α → ℝ` (`∀ a, 0 < p a`, `∑ a, p a = 1`):

- `ShannonSourceCoding.shannonEntropy`: `H(p) = -∑ a, p a * logb 2 (p a)`.
- `ShannonSourceCoding.expectedLength`: `E[L] = ∑ a, p a * L a`.
- `ShannonSourceCoding.source_coding_converse_kraft` and
  `ShannonSourceCoding.source_coding_converse_prefixFree`: for any Kraft-satisfying or
  injective prefix-free binary code, `H(p) ≤ E[L]`, with equality iff `p a = 2^(-L a)`.
- `ShannonSourceCoding.kraft_prefixFree_exists`: constructive Kraft theorem producing an
  injective prefix-free binary code of lengths `L a` whenever `∑ a, (1 / 2 : ℝ) ^ L a ≤ 1`.
- `ShannonSourceCoding.source_coding_achievability`: existence of a prefix-free binary code
  (via Shannon-Fano lengths `⌈-logb 2 (p a)⌉`) with `H(p) ≤ E[L] < H(p) + 1`.
- `ShannonSourceCoding.source_coding_block`: `n`-block asymptotic form
  `H(p) ≤ E[L_n] / n < H(p) + 1 / n`.
-/

namespace ShannonSourceCoding

open InformationTheory

public section

/-- Shannon entropy in bits: `H(p) = -∑ a, p a * logb 2 (p a)`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  -∑ a : α, p a * Real.logb 2 (p a)

/-- Expected codeword length `E[L] = ∑ a, p a * (L a : ℝ)`. -/
noncomputable def expectedLength {α : Type*} [Fintype α] (p : α → ℝ) (L : α → ℕ) : ℝ :=
  ∑ a : α, p a * (L a : ℝ)

/-- Product distribution `p^n` on `n`-blocks `Fin n → α`. -/
def blockDist {α : Type*} (p : α → ℝ) (n : ℕ) (x : Fin n → α) : ℝ :=
  ∏ i : Fin n, p (x i)

end

/-- **Source coding converse (Kraft form)**: for any probability distribution `p` with
`∀ a, 0 < p a` and `∑ a, p a = 1`, and any lengths `L : α → ℕ` satisfying Kraft's inequality
`∑ a, (1 / 2 : ℝ) ^ L a ≤ 1`, we have `shannonEntropy p ≤ expectedLength p L`, with equality
if and only if `∀ a, p a = (1 / 2 : ℝ) ^ L a`. -/
public theorem source_coding_converse_kraft {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a : α, p a = 1)
    (L : α → ℕ) (hkraft : ∑ a : α, (1 / 2 : ℝ) ^ L a ≤ 1) :
    shannonEntropy p ≤ expectedLength p L ∧
      (shannonEntropy p = expectedLength p L ↔ ∀ a, p a = (1 / 2 : ℝ) ^ L a) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ a : α,
      p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a) ≤ (1 / 2 : ℝ) ^ L a - p a := by
    intro a
    have hdiv_pos : 0 < ((1 / 2 : ℝ) ^ L a) / p a :=
      div_pos (pow_pos (by norm_num) _) (hp_pos a)
    have hlog := Real.log_le_sub_one_of_pos hdiv_pos
    have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (hp_pos a))
    have hpa_ne : p a ≠ 0 := ne_of_gt (hp_pos a)
    have hrhs : p a * (((1 / 2 : ℝ) ^ L a) / p a - 1) = (1 / 2 : ℝ) ^ L a - p a := by
      field_simp [hpa_ne]
    linarith
  have hsum_log : ∑ a : α, p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a) ≤ 0 := by
    calc ∑ a : α, p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a)
        ≤ ∑ a : α, ((1 / 2 : ℝ) ^ L a - p a) := Finset.sum_le_sum fun a _ => hterm a
      _ = (∑ a : α, (1 / 2 : ℝ) ^ L a) - (∑ a : α, p a) :=
          Finset.sum_sub_distrib (f := fun a => (1 / 2 : ℝ) ^ L a) (g := p)
      _ ≤ 1 - 1 := by linarith
      _ = 0 := sub_self 1
  have hident : ∑ a : α, p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a) =
      Real.log 2 * (shannonEntropy p - expectedLength p L) := by
    unfold shannonEntropy expectedLength
    have hterm_eq : ∀ a : α, p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a) =
        Real.log 2 * (-(p a * Real.logb 2 (p a)) - p a * (L a : ℝ)) := by
      intro a
      have hpow_ne : (1 / 2 : ℝ) ^ L a ≠ 0 := pow_ne_zero _ (by norm_num)
      have hpa_ne : p a ≠ 0 := ne_of_gt (hp_pos a)
      rw [Real.log_div hpow_ne hpa_ne, Real.log_pow, Real.logb]
      have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      rw [hlog12]
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp [hlog2_ne]
      ring
    rw [Finset.sum_congr rfl fun a _ => hterm_eq a, ← Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hident] at hsum_log
  have hle : shannonEntropy p ≤ expectedLength p L := by
    have hdiff_nonpos : shannonEntropy p - expectedLength p L ≤ 0 :=
      nonpos_of_mul_nonpos_right hsum_log hlog2
    linarith
  refine ⟨hle, ?_⟩
  constructor
  · intro heq a
    have hzero : ∑ b : α, p b * Real.log (((1 / 2 : ℝ) ^ L b) / p b) = 0 := by
      rw [hident, heq, sub_self, mul_zero]
    have hdiff_zero : ∑ b : α, ((1 / 2 : ℝ) ^ L b - p b -
        p b * Real.log (((1 / 2 : ℝ) ^ L b) / p b)) = 0 := by
      rw [Finset.sum_sub_distrib (f := fun b => (1 / 2 : ℝ) ^ L b - p b)
          (g := fun b => p b * Real.log (((1 / 2 : ℝ) ^ L b) / p b)),
        Finset.sum_sub_distrib (f := fun b => (1 / 2 : ℝ) ^ L b) (g := p),
        hzero, sub_zero, hp_sum]
      have hle_sum : ∑ b : α, p b * Real.log (((1 / 2 : ℝ) ^ L b) / p b) ≤
          ∑ b : α, ((1 / 2 : ℝ) ^ L b - p b) :=
        Finset.sum_le_sum (s := Finset.univ) (fun b _ => hterm b)
      rw [Finset.sum_sub_distrib (f := fun b => (1 / 2 : ℝ) ^ L b) (g := p)] at hle_sum
      linarith
    have hnonneg : ∀ b : α,
        0 ≤ (1 / 2 : ℝ) ^ L b - p b - p b * Real.log (((1 / 2 : ℝ) ^ L b) / p b) :=
      fun b => sub_nonneg.mpr (hterm b)
    have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hnonneg b)).mp hdiff_zero a
      (Finset.mem_univ a)
    have hlog_eq : Real.log (((1 / 2 : ℝ) ^ L a) / p a) = ((1 / 2 : ℝ) ^ L a) / p a - 1 := by
      have hpa_ne : p a ≠ 0 := ne_of_gt (hp_pos a)
      have h1 : p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a) = (1 / 2 : ℝ) ^ L a - p a := by linarith
      have h2 : p a * (((1 / 2 : ℝ) ^ L a) / p a - 1) = (1 / 2 : ℝ) ^ L a - p a := by
        field_simp [hpa_ne]
      exact mul_left_cancel₀ hpa_ne (by linarith)
    have hdiv_pos : 0 < ((1 / 2 : ℝ) ^ L a) / p a :=
      div_pos (pow_pos (by norm_num) _) (hp_pos a)
    have hdiv_one : ((1 / 2 : ℝ) ^ L a) / p a = 1 := by
      by_contra hne
      have hlt := Real.log_lt_sub_one_of_pos hdiv_pos hne
      linarith
    exact ((div_eq_one_iff_eq (ne_of_gt (hp_pos a))).mp hdiv_one).symm
  · intro hpow
    have hzero : ∑ a : α, p a * Real.log (((1 / 2 : ℝ) ^ L a) / p a) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hpow a, div_self (pow_ne_zero _ (by norm_num)), Real.log_one, mul_zero]
    rw [hident] at hzero
    have : shannonEntropy p - expectedLength p L = 0 :=
      (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hlog2)
    linarith

/-- **Source coding converse (prefix-free binary codes)**: for any injective prefix-free
binary code `c : α → List Bool`, `shannonEntropy p ≤ expectedLength p (fun a => (c a).length)`. -/
public theorem source_coding_converse_prefixFree {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a : α, p a = 1)
    (c : α → List Bool) (hc_inj : Function.Injective c)
    (hc_pf : IsPrefixFree (Set.range c)) :
    shannonEntropy p ≤ expectedLength p (fun a => (c a).length) := by
  classical
  let S : Finset (List Bool) := Finset.univ.image c
  have hS_sub : (S : Set (List Bool)) ⊆ Set.range c := by
    intro w hw
    simp only [S, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hw
    exact hw
  have hkraft_S : ∑ w ∈ S, (1 / (Fintype.card Bool : ℝ)) ^ w.length ≤ 1 :=
    (hc_pf.anti hS_sub).finsetSum_one_div_card_pow_length_le_one
  have hkraft : ∑ a : α, (1 / 2 : ℝ) ^ (c a).length ≤ 1 := by
    have heq : ∑ a : α, (1 / 2 : ℝ) ^ (c a).length =
        ∑ w ∈ S, (1 / (Fintype.card Bool : ℝ)) ^ w.length := by
      rw [Finset.sum_image (fun a _ b _ h => hc_inj h)]
      simp [Fintype.card_bool]
    rw [heq]
    exact hkraft_S
  exact (source_coding_converse_kraft p hp_pos hp_sum (fun a => (c a).length) hkraft).1

private def natToBits (len val : ℕ) : List Bool :=
  (List.range len).reverse.map (fun i => (val / 2 ^ i) % 2 = 1)

private lemma natToBits_length (len val : ℕ) : (natToBits len val).length = len := by
  simp [natToBits]

private lemma natToBits_take (len₁ len₂ val : ℕ) (h : len₁ ≤ len₂) :
    (natToBits len₂ val).take len₁ = natToBits len₁ (val / 2 ^ (len₂ - len₁)) := by
  refine List.ext_getElem ?_ ?_
  · simp [natToBits, h]
  · intro i hi1 hi2
    simp only [natToBits, List.length_take, List.length_map, List.length_reverse,
      List.length_range, min_eq_left h] at hi1
    simp only [natToBits, List.getElem_take, List.getElem_map, List.getElem_reverse,
      List.getElem_range, List.length_range]
    have hexp : len₂ - 1 - i = (len₁ - 1 - i) + (len₂ - len₁) := by omega
    rw [hexp, pow_add, mul_comm (2 ^ (len₁ - 1 - i)), ← Nat.div_div_eq_div_mul]

private lemma natToBits_injective {len val₁ val₂ : ℕ}
    (hv1 : val₁ < 2 ^ len) (hv2 : val₂ < 2 ^ len)
    (heq : natToBits len val₁ = natToBits len val₂) : val₁ = val₂ := by
  induction len generalizing val₁ val₂ with
  | zero =>
    simp only [pow_zero] at hv1 hv2
    omega
  | succ len ih =>
    have htake := congrArg (List.take len) heq
    rw [natToBits_take len (len + 1) val₁ (Nat.le_succ len),
      natToBits_take len (len + 1) val₂ (Nat.le_succ len),
      Nat.add_sub_cancel_left] at htake
    have hdiv1 : val₁ / 2 ^ 1 < 2 ^ len := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hv1
    have hdiv2 : val₂ / 2 ^ 1 < 2 ^ len := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [pow_succ] using hv2
    have hdiv_eq : val₁ / 2 ^ 1 = val₂ / 2 ^ 1 := ih hdiv1 hdiv2 htake
    have hbit : (natToBits (len + 1) val₁)[len]'(by simp [natToBits_length]) =
        (natToBits (len + 1) val₂)[len]'(by simp [natToBits_length]) := by
      have : ∀ (l₁ l₂ : List Bool) (h₁ : len < l₁.length) (h₂ : len < l₂.length),
          l₁ = l₂ → l₁[len]'h₁ = l₂[len]'h₂ := fun l₁ l₂ h₁ h₂ hl => by subst hl; rfl
      exact this _ _ _ _ heq
    simp only [natToBits, List.getElem_map, List.getElem_reverse, List.getElem_range,
      List.length_range, decide_eq_decide] at hbit
    have h0 : len + 1 - 1 - len = 0 := by omega
    rw [h0, pow_zero, Nat.div_one] at hbit
    simp only [pow_one] at hdiv_eq
    omega

/-- **Constructive Kraft theorem**: any finite family of lengths `L : α → ℕ` satisfying
`∑ a, (1 / 2 : ℝ) ^ L a ≤ 1` is realized by an injective prefix-free binary code. -/
public theorem kraft_prefixFree_exists {α : Type*} [Fintype α]
    (L : α → ℕ) (hkraft : ∑ a : α, (1 / 2 : ℝ) ^ L a ≤ 1) :
    ∃ c : α → List Bool,
      Function.Injective c ∧ IsPrefixFree (Set.range c) ∧ ∀ a, (c a).length = L a := by
  classical
  let m := Fintype.card α
  let e : Fin m ≃ α := (Fintype.equivFin α).symm
  have hsort : ∃ τ : Fin m ≃ α, Monotone (L ∘ τ) := by
    let p := Tuple.sort (L ∘ e)
    refine ⟨p.trans e, ?_⟩
    intro i j hij
    exact Tuple.monotone_sort (L ∘ e) hij
  rcases hsort with ⟨τ, hτ_mono⟩
  let L' : Fin m → ℕ := L ∘ τ
  have hkraft' : ∑ k : Fin m, (1 / 2 : ℝ) ^ L' k ≤ 1 := by
    have heq : ∑ k : Fin m, (1 / 2 : ℝ) ^ L' k = ∑ a : α, (1 / 2 : ℝ) ^ L a :=
      Fintype.sum_equiv τ _ _ (fun _ => rfl)
    linarith
  let cVal : Fin m → ℕ := fun k =>
    ∑ j : Fin m, if j < k then 2 ^ (L' k - L' j) else 0
  have hcVal_lt : ∀ k : Fin m, cVal k < 2 ^ L' k := by
    intro k
    have hreal : (cVal k : ℝ) < (2 : ℝ) ^ L' k := by
      have hsum_real : (cVal k : ℝ) =
          (2 : ℝ) ^ L' k * ∑ j : Fin m, if j < k then (1 / 2 : ℝ) ^ L' j else 0 := by
        simp only [cVal, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hjk
        · have hle : L' j ≤ L' k := hτ_mono (le_of_lt hjk)
          push_cast
          rw [pow_sub₀ (2 : ℝ) (by norm_num) hle]
          simp [one_div]
        · simp
      have hsub_lt : (∑ j : Fin m, if j < k then (1 / 2 : ℝ) ^ L' j else 0) < 1 := by
        have hk_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ L' k := pow_pos (by norm_num) _
        have hsum_le : (∑ j : Fin m, if j < k then (1 / 2 : ℝ) ^ L' j else 0) +
            (1 / 2 : ℝ) ^ L' k ≤ ∑ j : Fin m, (1 / 2 : ℝ) ^ L' j := by
          have hsplit : ∑ j : Fin m, (1 / 2 : ℝ) ^ L' j =
              (∑ j ∈ Finset.univ.filter (· < k), (1 / 2 : ℝ) ^ L' j) +
              (∑ j ∈ Finset.univ.filter (fun j => ¬ j < k), (1 / 2 : ℝ) ^ L' j) :=
            (Finset.sum_filter_add_sum_filter_not _ _ _).symm
          have h1 : (∑ j : Fin m, if j < k then (1 / 2 : ℝ) ^ L' j else 0) =
              ∑ j ∈ Finset.univ.filter (· < k), (1 / 2 : ℝ) ^ L' j := by
            rw [Finset.sum_filter]
          have h2 : (1 / 2 : ℝ) ^ L' k ≤
              ∑ j ∈ Finset.univ.filter (fun j => ¬ j < k), (1 / 2 : ℝ) ^ L' j :=
            Finset.single_le_sum (f := fun j => (1 / 2 : ℝ) ^ L' j)
              (fun _ _ => pow_nonneg (by norm_num) _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ k, lt_irrefl k⟩)
          linarith
        linarith
      rw [hsum_real]
      exact mul_lt_of_lt_one_right (pow_pos (by norm_num) _) hsub_lt
    exact_mod_cast hreal
  let code' : Fin m → List Bool := fun k => natToBits (L' k) (cVal k)
  have hpref' : ∀ j k : Fin m, j < k → ¬ code' j <+: code' k := by
    intro j k hjk hpref
    have hle : L' j ≤ L' k := hτ_mono (le_of_lt hjk)
    have htake : (code' k).take (L' j) = code' j := by
      rcases hpref with ⟨t, ht⟩
      have hlen : (code' j).length = L' j := natToBits_length _ _
      rw [← ht, List.take_left' hlen]
    rw [show code' k = natToBits (L' k) (cVal k) from rfl,
      show code' j = natToBits (L' j) (cVal j) from rfl,
      natToBits_take (L' j) (L' k) (cVal k) hle] at htake
    have hdiv_ge : cVal j + 1 ≤ cVal k / 2 ^ (L' k - L' j) := by
      have hmul : (cVal j + 1) * 2 ^ (L' k - L' j) ≤ cVal k := by
        rw [Nat.add_mul, Nat.one_mul]
        have heq1 : cVal j * 2 ^ (L' k - L' j) =
            ∑ i : Fin m, if i < j then 2 ^ (L' k - L' i) else 0 := by
          simp only [cVal, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hij
          · have h1 : L' i ≤ L' j := hτ_mono (le_of_lt hij)
            rw [← pow_add]
            congr 1
            omega
          · simp
        rw [heq1]
        have hsum_le : (∑ i : Fin m, if i < j then 2 ^ (L' k - L' i) else 0) +
            2 ^ (L' k - L' j) ≤ cVal k := by
          have hsep : cVal k = (∑ i : Fin m, if i < j then 2 ^ (L' k - L' i) else 0) +
              ∑ i : Fin m, if j ≤ i ∧ i < k then 2 ^ (L' k - L' i) else 0 := by
            simp only [cVal, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hij : i < j <;> by_cases hik : i < k
            · have : ¬ (j ≤ i ∧ i < k) := by omega
              simp [hij, hik]
            · exact absurd (lt_trans hij hjk) hik
            · have hji : j ≤ i := le_of_not_gt hij
              simp [hij, hik, hji]
            · simp [hij, hik]
          rw [hsep]
          refine Nat.add_le_add_left ?_ _
          have hsingle : (if j ≤ j ∧ j < k then 2 ^ (L' k - L' j) else 0) ≤
              ∑ i : Fin m, if j ≤ i ∧ i < k then 2 ^ (L' k - L' i) else 0 :=
            Finset.single_le_sum (f := fun i => if j ≤ i ∧ i < k then 2 ^ (L' k - L' i) else 0)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          simpa [hjk] using hsingle
        exact hsum_le
      exact (Nat.le_div_iff_mul_le (pow_pos (by norm_num) _)).mpr hmul
    have hdiv_lt : cVal k / 2 ^ (L' k - L' j) < 2 ^ L' j := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _), ← pow_add,
        Nat.add_sub_of_le hle]
      exact hcVal_lt k
    have heq_val : cVal k / 2 ^ (L' k - L' j) = cVal j :=
      natToBits_injective hdiv_lt (hcVal_lt j) htake
    omega
  let c : α → List Bool := fun a => code' (τ.symm a)
  refine ⟨c, ?_, ?_, ?_⟩
  · intro a b hab
    by_contra hne
    have hne' : τ.symm a ≠ τ.symm b := fun h => hne (τ.symm.injective h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hpref' _ _ hlt (by simp [c, hab])
    · exact hpref' _ _ hgt (by simp [c, hab])
  · intro w₁ hw₁ w₂ hw₂ hpref
    rcases hw₁ with ⟨a, rfl⟩
    rcases hw₂ with ⟨b, rfl⟩
    by_cases heq : τ.symm a = τ.symm b
    · simp [c, heq]
    · rcases lt_or_gt_of_ne heq with hlt | hgt
      · exact absurd hpref (hpref' _ _ hlt)
      · have hlen_eq : (code' (τ.symm a)).length ≤ (code' (τ.symm b)).length :=
          hpref.length_le
        have hlen_ge : (code' (τ.symm b)).length ≤ (code' (τ.symm a)).length := by
          simp only [code', natToBits_length]
          exact hτ_mono (le_of_lt hgt)
        have heq_len : (code' (τ.symm a)).length = (code' (τ.symm b)).length :=
          le_antisymm hlen_eq hlen_ge
        rcases hpref with ⟨t, ht⟩
        have hnil : t = [] := by
          have := congrArg List.length ht
          simp only [List.length_append] at this
          dsimp only [c] at this
          have : t.length = 0 := by omega
          exact List.length_eq_zero_iff.mp this
        simp [← ht, hnil]
  · intro a
    simp [c, code', natToBits_length, L']

/-- **Source coding achievability (Shannon-Fano)**: for any probability distribution `p` with
`∀ a, 0 < p a` and `∑ a, p a = 1`, there exists an injective prefix-free binary code
`c : α → List Bool` whose expected length satisfies
`shannonEntropy p ≤ expectedLength p (fun a => (c a).length) < shannonEntropy p + 1`. -/
public theorem source_coding_achievability {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a : α, p a = 1) :
    ∃ c : α → List Bool,
      Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      shannonEntropy p ≤ expectedLength p (fun a => (c a).length) ∧
      expectedLength p (fun a => (c a).length) < shannonEntropy p + 1 := by
  let L : α → ℕ := fun a => Nat.ceil (-Real.logb 2 (p a))
  have hp_le_one : ∀ a, p a ≤ 1 := by
    intro a
    have hsingle : p a ≤ ∑ b : α, p b :=
      Finset.single_le_sum (fun b _ => le_of_lt (hp_pos b)) (Finset.mem_univ a)
    linarith
  have hlogb_nonpos : ∀ a, Real.logb 2 (p a) ≤ 0 := fun a =>
    Real.logb_nonpos (by norm_num) (le_of_lt (hp_pos a)) (hp_le_one a)
  have hL_ge : ∀ a, -Real.logb 2 (p a) ≤ (L a : ℝ) := fun a => Nat.le_ceil _
  have hL_lt : ∀ a, (L a : ℝ) < -Real.logb 2 (p a) + 1 := fun a =>
    Nat.ceil_lt_add_one (neg_nonneg.mpr (hlogb_nonpos a))
  have hpow_le : ∀ a, (1 / 2 : ℝ) ^ L a ≤ p a := by
    intro a
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexp : -(L a : ℝ) * Real.log 2 ≤ Real.log (p a) := by
      have h1 := hL_ge a
      rw [Real.logb] at h1
      have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hlog2)
      have hne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      have heq : -(Real.log (p a) / Real.log 2) * Real.log 2 = -Real.log (p a) := by
        field_simp [hne]
      rw [heq] at h2
      linarith
    have hpow_eq : (1 / 2 : ℝ) ^ L a = Real.exp (-(L a : ℝ) * Real.log 2) := by
      rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
        ← Real.exp_neg]
      congr 1
      ring
    rw [hpow_eq, ← Real.exp_log (hp_pos a)]
    exact Real.exp_le_exp.mpr hexp
  have hkraft : ∑ a : α, (1 / 2 : ℝ) ^ L a ≤ 1 := by
    calc ∑ a : α, (1 / 2 : ℝ) ^ L a ≤ ∑ a : α, p a := Finset.sum_le_sum fun a _ => hpow_le a
      _ = 1 := hp_sum
  obtain ⟨c, hc_inj, hc_pf, hc_len⟩ := kraft_prefixFree_exists L hkraft
  have hconv := source_coding_converse_prefixFree p hp_pos hp_sum c hc_inj hc_pf
  have hnonempty : Nonempty α := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    simp [Finset.univ_eq_empty] at hp_sum
  have hub : expectedLength p (fun a => (c a).length) < shannonEntropy p + 1 := by
    unfold expectedLength shannonEntropy
    simp only [hc_len]
    calc ∑ a : α, p a * (L a : ℝ)
        < ∑ a : α, p a * (-Real.logb 2 (p a) + 1) := by
          refine Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left
            (le_of_lt (hL_lt a)) (le_of_lt (hp_pos a))) ?_
          rcases hnonempty with ⟨a₀⟩
          exact ⟨a₀, Finset.mem_univ a₀, mul_lt_mul_of_pos_left (hL_lt a₀) (hp_pos a₀)⟩
      _ = -∑ a : α, p a * Real.logb 2 (p a) + 1 := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib,
            hp_sum]
  exact ⟨c, hc_inj, hc_pf, hconv, hub⟩

private lemma blockDist_pos {α : Type*} (p : α → ℝ) (hp : ∀ a, 0 < p a) (n : ℕ)
    (x : Fin n → α) : 0 < blockDist p n x :=
  Finset.prod_pos fun i _ => hp (x i)

private lemma blockDist_sum_one {α : Type*} [Fintype α] (p : α → ℝ)
    (hp_sum : ∑ a : α, p a = 1) (n : ℕ) : ∑ x : Fin n → α, blockDist p n x = 1 := by
  unfold blockDist
  rw [← Fintype.prod_sum (fun _ a => p a)]
  simp [hp_sum]

/-- Entropy additivity for i.i.d. `n`-blocks: `H(p^n) = n * H(p)`. -/
public theorem shannonEntropy_blockDist {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a : α, p a = 1) (n : ℕ) :
    shannonEntropy (blockDist p n) = (n : ℝ) * shannonEntropy p := by
  induction n with
  | zero =>
    unfold shannonEntropy blockDist
    simp
  | succ n ih =>
    have hsplit : ∑ x : Fin (n + 1) → α,
        blockDist p (n + 1) x * Real.logb 2 (blockDist p (n + 1) x) =
        ∑ a : α, ∑ y : Fin n → α,
          (p a * blockDist p n y) * Real.logb 2 (p a * blockDist p n y) := by
      let e : (α × (Fin n → α)) ≃ (Fin (n + 1) → α) :=
        Fin.consEquiv (fun _ => α)
      rw [← Fintype.sum_equiv e (fun z => (p z.1 * blockDist p n z.2) *
        Real.logb 2 (p z.1 * blockDist p n z.2)) _]
      · exact Fintype.sum_prod_type _
      · intro z
        have heq : blockDist p (n + 1) (e z) = p z.1 * blockDist p n z.2 := by
          unfold blockDist
          simpa [e] using Fin.prod_univ_succ (fun i => p ((e z) i))
        rw [heq]
    unfold shannonEntropy at ih ⊢
    rw [hsplit]
    have hexp : ∀ a : α, ∑ y : Fin n → α,
        (p a * blockDist p n y) * Real.logb 2 (p a * blockDist p n y) =
        p a * Real.logb 2 (p a) + p a * ∑ y : Fin n → α,
          blockDist p n y * Real.logb 2 (blockDist p n y) := by
      intro a
      have hterm : ∀ y : Fin n → α,
          (p a * blockDist p n y) * Real.logb 2 (p a * blockDist p n y) =
          (p a * Real.logb 2 (p a)) * blockDist p n y +
          p a * (blockDist p n y * Real.logb 2 (blockDist p n y)) := by
        intro y
        rw [Real.logb_mul (ne_of_gt (hp_pos a)) (ne_of_gt (blockDist_pos p hp_pos n y))]
        ring
      rw [Finset.sum_congr rfl fun y _ => hterm y, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, blockDist_sum_one p hp_sum n, mul_one]
    rw [Finset.sum_congr rfl fun a _ => hexp a, Finset.sum_add_distrib,
      ← Finset.sum_mul, hp_sum, one_mul]
    push_cast
    linarith

/-- **Asymptotic `n`-block Shannon source coding theorem**: for any `n ≥ 1`, there exists an
injective prefix-free binary code `c_n : (Fin n → α) → List Bool` on `n`-blocks such that
`H(p) ≤ E[L_n] / n < H(p) + 1 / n`. -/
public theorem source_coding_block {α : Type*} [Fintype α]
    (p : α → ℝ) (hp_pos : ∀ a, 0 < p a) (hp_sum : ∑ a : α, p a = 1)
    {n : ℕ} (hn : 0 < n) :
    ∃ c : (Fin n → α) → List Bool,
      Function.Injective c ∧ IsPrefixFree (Set.range c) ∧
      shannonEntropy p ≤ expectedLength (blockDist p n) (fun x => (c x).length) / (n : ℝ) ∧
      expectedLength (blockDist p n) (fun x => (c x).length) / (n : ℝ) <
        shannonEntropy p + 1 / (n : ℝ) := by
  obtain ⟨c, hc_inj, hc_pf, hlb, hub⟩ := source_coding_achievability (blockDist p n)
    (blockDist_pos p hp_pos n) (blockDist_sum_one p hp_sum n)
  rw [shannonEntropy_blockDist p hp_pos hp_sum n] at hlb hub
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨c, hc_inj, hc_pf, ?_, ?_⟩
  · rw [le_div_iff₀ hn_pos]
    linarith
  · rw [div_lt_iff₀ hn_pos]
    have heq : (shannonEntropy p + 1 / (n : ℝ)) * (n : ℝ) =
        (n : ℝ) * shannonEntropy p + 1 := by
      have hne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      field_simp [hne]
    linarith

end ShannonSourceCoding
