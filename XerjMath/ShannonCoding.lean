module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

public section

namespace ShannonCoding

/-- A binary code `C : Fin n → List Bool` is prefix-free (instantaneous) if no codeword
is a prefix of another distinct codeword. -/
def IsPrefixFree {n : ℕ} (C : Fin n → List Bool) : Prop :=
  ∀ i j : Fin n, i ≠ j → ¬ (C i <+: C j)

/-- A binary code `C : Fin n → List Bool` is uniquely decodable if concatenation of
codewords is injective on finite sequences of symbols. -/
def IsUniquelyDecodable {n : ℕ} (C : Fin n → List Bool) : Prop :=
  Function.Injective (fun l : List (Fin n) => l.flatMap C)

/-- Every prefix-free code with nonempty codewords is uniquely decodable. -/
theorem isPrefixFree_isUniquelyDecodable {n : ℕ} (C : Fin n → List Bool)
    (hpf : IsPrefixFree C) (hne : ∀ i, C i ≠ []) : IsUniquelyDecodable C := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons j js =>
      simp only [List.flatMap_nil, List.flatMap_cons, List.nil_eq, List.append_eq_nil_iff] at h
      exact absurd h.1 (hne j)
  | cons i is ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_eq_nil_iff] at h
      exact absurd h.1 (hne i)
    | cons j js =>
      simp only [List.flatMap_cons] at h
      by_cases hij : i = j
      · subst hij
        have htail : is.flatMap C = js.flatMap C := List.append_cancel_left h
        rw [ih htail]
      · exfalso
        rcases List.append_eq_append_iff.mp h with ⟨s, hs, _⟩ | ⟨s, hs, _⟩
        · exact hpf i j hij ⟨s, hs.symm⟩
        · exact hpf j i (Ne.symm hij) ⟨s, hs.symm⟩

private lemma card_filter_prefix {L k : ℕ} (hk : k ≤ L) (c : Fin k → Bool) :
    (Finset.univ.filter (fun f : Fin L → Bool =>
      ∀ j : Fin k, f ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ = c j)).card = 2 ^ (L - k) := by
  let S : Finset (Fin L → Bool) := Finset.univ.filter (fun f : Fin L → Bool =>
    ∀ j : Fin k, f ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ = c j)
  let e : ↥S ≃ (Fin (L - k) → Bool) :=
    { toFun := fun f m => f.1 ⟨k + m.1, by omega⟩
      invFun := fun g => ⟨fun m =>
        if hm : m.1 < k then c ⟨m.1, hm⟩ else g ⟨m.1 - k, by omega⟩, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        intro j
        simp [j.2]⟩
      left_inv := by
        intro ⟨f, hf⟩
        ext m
        dsimp only
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        by_cases hm : m.1 < k
        · simp only [hm, ↓reduceDIte]
          exact (hf ⟨m.1, hm⟩).symm
        · simp only [hm, ↓reduceDIte]
          congr 1
          apply Fin.ext
          dsimp only
          omega
      right_inv := by
        intro g
        ext m
        dsimp only
        have hm : ¬ (k + m.1 < k) := by omega
        simp only [hm, ↓reduceDIte]
        congr 1
        apply Fin.ext
        dsimp only
        omega }
  change S.card = 2 ^ (L - k)
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private lemma list_isPrefix_of_agree {a b : List Bool}
    (h : ∀ k (ha : k < a.length) (hb : k < b.length), a[k] = b[k]) :
    a <+: b ∨ b <+: a := by
  by_cases hlen : a.length ≤ b.length
  · left
    refine ⟨b.drop a.length, List.ext_getElem (by simp [hlen]) (fun i hi1 hi2 => ?_)⟩
    by_cases hia : i < a.length
    · rw [List.getElem_append_left hia]
      exact h i hia hi2
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1
      omega
  · right
    have hlen' : b.length ≤ a.length := Nat.le_of_not_ge hlen
    refine ⟨a.drop b.length, List.ext_getElem (by simp [hlen']) (fun i hi1 hi2 => ?_)⟩
    by_cases hib : i < b.length
    · rw [List.getElem_append_left hib]
      exact (h i hi2 hib).symm
    · rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1
      omega

/-- **Kraft's inequality**: for any prefix-free binary code `C : Fin n → List Bool`,
`∑ i, 2 ^ (-(C i).length) ≤ 1`. -/
theorem kraft_inequality {n : ℕ} (C : Fin n → List Bool) (hpf : IsPrefixFree C) :
    ∑ i : Fin n, (2 : ℝ) ^ (-(C i).length : ℤ) ≤ 1 := by
  let L : ℕ := Finset.univ.sup (fun i : Fin n => (C i).length)
  let S : Fin n → Finset (Fin L → Bool) := fun i =>
    Finset.univ.filter (fun f : Fin L → Bool =>
      ∀ j : Fin (C i).length,
        f ⟨j.1, Nat.lt_of_lt_of_le j.2
          (Finset.le_sup (f := fun i : Fin n => (C i).length) (Finset.mem_univ i))⟩ = (C i)[j])
  have hcard : ∀ i : Fin n, (S i).card = 2 ^ (L - (C i).length) := fun i =>
    card_filter_prefix (Finset.le_sup (f := fun i : Fin n => (C i).length) (Finset.mem_univ i))
      (fun j => (C i)[j])
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) S := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hfi hfj
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hfi hfj
    have hagree : ∀ k (hi : k < (C i).length) (hj : k < (C j).length),
        (C i)[k] = (C j)[k] := by
      intro k hi hj
      have h1 := hfi ⟨k, hi⟩
      have h2 := hfj ⟨k, hj⟩
      exact h1.symm.trans h2
    rcases list_isPrefix_of_agree hagree with hpre | hpre
    · exact hpf i j hij hpre
    · exact hpf j i (Ne.symm hij) hpre
  have hsum_le : ∑ i : Fin n, (2 : ℕ) ^ (L - (C i).length) ≤ 2 ^ L := by
    calc ∑ i : Fin n, 2 ^ (L - (C i).length)
        = ∑ i : Fin n, (S i).card := by
          refine Finset.sum_congr rfl (fun i _ => (hcard i).symm)
      _ = (Finset.univ.biUnion S).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin L → Bool)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 ^ L := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hsum_real : ∑ i : Fin n, ((2 : ℝ) ^ (L - (C i).length)) ≤ (2 : ℝ) ^ L := by
    exact_mod_cast hsum_le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  rw [← div_le_one hpos] at hsum_real
  rw [Finset.sum_div] at hsum_real
  refine le_trans (le_of_eq ?_) hsum_real
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hle : (C i).length ≤ L :=
    Finset.le_sup (f := fun i : Fin n => (C i).length) (Finset.mem_univ i)
  rw [show (-(C i).length : ℤ) = ((L - (C i).length : ℕ) : ℤ) - (L : ℤ) by omega]
  rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast]

/-- **Kraft-McMillan inequality**: for any uniquely decodable binary code
`C : Fin n → List Bool`, `∑ i, 2 ^ (-(C i).length) ≤ 1`. -/
theorem kraft_mcmillan_inequality {n : ℕ} (C : Fin n → List Bool)
    (hud : IsUniquelyDecodable C) :
    ∑ i : Fin n, (2 : ℝ) ^ (-(C i).length : ℤ) ≤ 1 := by
  by_cases hn : n = 0
  · subst hn
    simp
  let L : ℕ := Finset.univ.sup (fun i : Fin n => (C i).length)
  let S : ℝ := ∑ i : Fin n, (2 : ℝ) ^ (-(C i).length : ℤ)
  have hpow_le : ∀ m : ℕ, 1 ≤ m → S ^ m ≤ (m * L + 1 : ℝ) := by
    intro m _hm
    have hpow : S ^ m = ∑ l : Fin m → Fin n,
        (2 : ℝ) ^ (-((∑ k : Fin m, (C (l k)).length) : ℕ) : ℤ) := by
      dsimp only [S]
      rw [Finset.sum_pow']
      refine Finset.sum_congr rfl (fun l _ => ?_)
      simp only [Nat.cast_sum, ← Finset.sum_neg_distrib]
      induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ih]
    rw [hpow]
    have hlen_le : ∀ l : Fin m → Fin n, ∑ k : Fin m, (C (l k)).length ≤ m * L := by
      intro l
      calc ∑ k : Fin m, (C (l k)).length
          ≤ ∑ _k : Fin m, L :=
            Finset.sum_le_sum (fun k _ =>
              Finset.le_sup (f := fun i : Fin n => (C i).length) (Finset.mem_univ (l k)))
        _ = m * L := by simp
    have hfib : ∀ r : ℕ,
        (Finset.univ.filter (fun l : Fin m → Fin n =>
          ∑ k : Fin m, (C (l k)).length = r)).card ≤ 2 ^ r := by
      intro r
      let F := Finset.univ.filter (fun l : Fin m → Fin n => ∑ k : Fin m, (C (l k)).length = r)
      let φ : ↥F → (Fin r → Bool) :=
        fun ⟨l, hl⟩ j =>
          ((List.ofFn l).flatMap C)[j.1]'(by
            have hl' : ∑ k : Fin m, (C (l k)).length = r := by
              simpa [F] using hl
            have hflat : ((List.ofFn l).flatMap C).length = ∑ k : Fin m, (C (l k)).length := by
              simp [List.length_flatMap, List.map_ofFn, List.sum_ofFn]
            omega)
      have hφ_inj : Function.Injective φ := by
        intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
        have hl₁' : ∑ k : Fin m, (C (l₁ k)).length = r := by simpa [F] using hl₁
        have hl₂' : ∑ k : Fin m, (C (l₂ k)).length = r := by simpa [F] using hl₂
        have hlen1 : ((List.ofFn l₁).flatMap C).length = r := by
          simp [List.length_flatMap, List.map_ofFn, List.sum_ofFn, hl₁']
        have hlen2 : ((List.ofFn l₂).flatMap C).length = r := by
          simp [List.length_flatMap, List.map_ofFn, List.sum_ofFn, hl₂']
        have hflat_eq : (List.ofFn l₁).flatMap C = (List.ofFn l₂).flatMap C := by
          refine List.ext_getElem (by omega) (fun k hk1 hk2 => ?_)
          exact congr_fun heq ⟨k, by omega⟩
        have hlist_eq : List.ofFn l₁ = List.ofFn l₂ := hud hflat_eq
        have hl_eq : l₁ = l₂ := List.ofFn_injective hlist_eq
        subst hl_eq
        rfl
      calc F.card
          = Fintype.card ↥F := (Fintype.card_coe F).symm
        _ ≤ Fintype.card (Fin r → Bool) := Fintype.card_le_of_injective φ hφ_inj
        _ = 2 ^ r := by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc ∑ l : Fin m → Fin n, (2 : ℝ) ^ (-((∑ k : Fin m, (C (l k)).length) : ℕ) : ℤ)
        = ∑ r ∈ Finset.range (m * L + 1),
            ∑ l ∈ Finset.univ.filter (fun l : Fin m → Fin n =>
              ∑ k : Fin m, (C (l k)).length = r),
              (2 : ℝ) ^ (-((∑ k : Fin m, (C (l k)).length) : ℕ) : ℤ) := by
          rw [← Finset.sum_fiberwise_of_maps_to
            (g := fun l : Fin m → Fin n => ∑ k : Fin m, (C (l k)).length)]
          intro l _
          rw [Finset.mem_range, Nat.lt_succ_iff]
          exact hlen_le l
      _ = ∑ r ∈ Finset.range (m * L + 1),
            ((Finset.univ.filter (fun l : Fin m → Fin n =>
              ∑ k : Fin m, (C (l k)).length = r)).card : ℝ) * (2 : ℝ) ^ (-(r : ℤ)) := by
          refine Finset.sum_congr rfl (fun r _ => ?_)
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_congr rfl (fun l hl => ?_)
          rw [Finset.mem_filter] at hl
          rw [hl.2]
      _ ≤ ∑ _r ∈ Finset.range (m * L + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          have h1 : ((Finset.univ.filter (fun l : Fin m → Fin n =>
              ∑ k : Fin m, (C (l k)).length = r)).card : ℝ) ≤ (2 : ℝ) ^ r := by
            exact_mod_cast hfib r
          calc ((Finset.univ.filter (fun l : Fin m → Fin n =>
                  ∑ k : Fin m, (C (l k)).length = r)).card : ℝ) * (2 : ℝ) ^ (-(r : ℤ))
              ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-(r : ℤ)) := by
                gcongr
            _ = 1 := by
                rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                simp
      _ = (m * L + 1 : ℝ) := by simp
  by_contra! hgt
  set δ : ℝ := S - 1
  have hδ : 0 < δ := sub_pos.mpr hgt
  have hS : S = 1 + δ := by ring
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * (L : ℝ) + 2) / (δ ^ 2) + 2)
  have hm2 : 2 ≤ m := by
    have hnn : 0 ≤ (2 * (L : ℝ) + 2) / (δ ^ 2) := by positivity
    have : (2 : ℝ) < m := by linarith
    exact_mod_cast this.le
  have hquad : (m * (m - 1) : ℝ) / 2 * δ ^ 2 ≤ S ^ m := by
    rw [hS, add_pow]
    simp only [one_pow, one_mul]
    have hmem : m - 2 ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hterm : δ ^ (m - (m - 2)) * (m.choose (m - 2) : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), δ ^ (m - k) * (m.choose k : ℝ) :=
      Finset.single_le_sum (f := fun k => δ ^ (m - k) * (m.choose k : ℝ))
        (fun k _ => by positivity) hmem
    have hsub2 : m - (m - 2) = 2 := by omega
    have hch : (m.choose (m - 2) : ℝ) = (m * (m - 1) : ℝ) / 2 := by
      rw [Nat.choose_symm (by omega : 2 ≤ m), Nat.choose_two_right]
      have : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      rw [Nat.cast_div this (by norm_num)]
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
      ring
    rw [hsub2, hch] at hterm
    linarith [hterm]
  have hbound : S ^ m ≤ (m * L + 1 : ℝ) := hpow_le m (by omega)
  have hcontra : (m * L + 1 : ℝ) < (m * (m - 1) : ℝ) / 2 * δ ^ 2 := by
    have hm_real : (2 * (L : ℝ) + 2) / (δ ^ 2) + 2 < m := hm
    have hm_sub : (2 * (L : ℝ) + 2) / (δ ^ 2) < (m : ℝ) - 1 := by linarith
    have h1 : 2 * (L : ℝ) + 2 < ((m : ℝ) - 1) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hm_sub
    have hm_pos : (0 : ℝ) < m := by positivity
    have h2 : (m : ℝ) * (2 * (L : ℝ) + 2) < (m : ℝ) * (((m : ℝ) - 1) * δ ^ 2) :=
      mul_lt_mul_of_pos_left h1 hm_pos
    have h3 : (m : ℝ) * L + 1 ≤ (m : ℝ) * L + (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      linarith
    linarith
  linarith

/-- Binary representation of `q < 2 ^ len` as a `List Bool` of length `len` (big-endian). -/
private def natToBits (len q : ℕ) : List Bool :=
  List.ofFn (fun i : Fin len => Nat.testBit q (len - 1 - i.1))

private lemma natToBits_length (len q : ℕ) : (natToBits len q).length = len := by
  simp [natToBits]

private lemma natToBits_isPrefix_iff {len₁ len₂ q₁ q₂ : ℕ} (hle : len₁ ≤ len₂)
    (hq1 : q₁ < 2 ^ len₁) (hq2 : q₂ < 2 ^ len₂) :
    natToBits len₁ q₁ <+: natToBits len₂ q₂ → q₂ / 2 ^ (len₂ - len₁) = q₁ := by
  rintro ⟨t, ht⟩
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < len₁
  · have hlt1 : len₁ - 1 - k < (natToBits len₁ q₁).length := by
      rw [natToBits_length]; omega
    have hlt2 : len₁ - 1 - k < (natToBits len₂ q₂).length := by
      rw [natToBits_length]; omega
    have h1 : (natToBits len₁ q₁)[len₁ - 1 - k] = (natToBits len₂ q₂)[len₁ - 1 - k] := by
      have happ : (natToBits len₁ q₁)[len₁ - 1 - k] =
          (natToBits len₁ q₁ ++ t)[len₁ - 1 - k]'(by rw [List.length_append]; omega) :=
        (List.getElem_append_left hlt1).symm
      simpa [ht] using happ
    simp only [natToBits, List.getElem_ofFn] at h1
    have hexp1 : len₁ - 1 - (len₁ - 1 - k) = k := by omega
    have hexp2 : len₂ - 1 - (len₁ - 1 - k) = k + (len₂ - len₁) := by omega
    rw [hexp1, hexp2] at h1
    rw [Nat.testBit_div_two_pow]
    exact h1.symm
  · have hk1 : q₁ < 2 ^ k := lt_of_lt_of_le hq1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hk2 : q₂ / 2 ^ (len₂ - len₁) < 2 ^ k := by
      have hpos : 0 < 2 ^ (len₂ - len₁) := Nat.pow_pos (by norm_num)
      rw [Nat.div_lt_iff_lt_mul hpos]
      calc q₂ < 2 ^ len₂ := hq2
        _ = 2 ^ len₁ * 2 ^ (len₂ - len₁) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
        _ ≤ 2 ^ k * 2 ^ (len₂ - len₁) := by
            gcongr; omega
    rw [Nat.testBit_lt_two_pow hk1, Nat.testBit_lt_two_pow hk2]

/-- **Converse of Kraft's inequality**: any length assignment `ℓ : Fin n → ℕ` satisfying
`∑ i, 2 ^ (-(ℓ i)) ≤ 1` is realized by a prefix-free binary code. -/
theorem exists_prefix_free_of_kraft {n : ℕ} (ℓ : Fin n → ℕ)
    (hkraft : ∑ i : Fin n, (2 : ℝ) ^ (-(ℓ i : ℤ)) ≤ 1) :
    ∃ C : Fin n → List Bool, IsPrefixFree C ∧ ∀ i, (C i).length = ℓ i := by
  let σ : Fin n ≃ Fin n := Tuple.sort ℓ
  have hmono : Monotone (ℓ ∘ σ) := Tuple.monotone_sort ℓ
  let L : ℕ := Finset.univ.sup ℓ
  have hle_L : ∀ k : Fin n, ℓ (σ k) ≤ L := fun k => Finset.le_sup (Finset.mem_univ (σ k))
  have hsum_nat : ∑ k : Fin n, 2 ^ (L - ℓ (σ k)) ≤ 2 ^ L := by
    have h1 : ∑ k : Fin n, (2 : ℝ) ^ (-(ℓ (σ k) : ℤ)) ≤ 1 := by
      rw [Equiv.sum_comp σ (fun i => (2 : ℝ) ^ (-(ℓ i : ℤ)))]
      exact hkraft
    have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
    rw [← mul_le_mul_iff_right₀ hpos, Finset.mul_sum, mul_one] at h1
    have h2 : ∑ k : Fin n, ((2 : ℝ) ^ (L - ℓ (σ k))) ≤ (2 : ℝ) ^ L := by
      refine le_trans (le_of_eq ?_) h1
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hle := hle_L k
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1
      omega
    exact_mod_cast h2
  let start : Fin n → ℕ := fun k => ∑ j ∈ Finset.univ.filter (· < k), 2 ^ (L - ℓ (σ j))
  have hdvd : ∀ k : Fin n, 2 ^ (L - ℓ (σ k)) ∣ start k := by
    intro k
    refine Finset.dvd_sum (fun j hj => ?_)
    rw [Finset.mem_filter] at hj
    have hjk : ℓ (σ j) ≤ ℓ (σ k) := hmono hj.2.le
    exact Nat.pow_dvd_pow 2 (by omega)
  have hlt : ∀ k : Fin n, start k + 2 ^ (L - ℓ (σ k)) ≤ 2 ^ L := by
    intro k
    have hsub : insert k (Finset.univ.filter (· < k)) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : k ∉ Finset.univ.filter (· < k) := by simp
    calc start k + 2 ^ (L - ℓ (σ k))
        = ∑ j ∈ insert k (Finset.univ.filter (· < k)), 2 ^ (L - ℓ (σ j)) := by
          rw [Finset.sum_insert hnot, add_comm]
      _ ≤ ∑ j : Fin n, 2 ^ (L - ℓ (σ j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      _ ≤ 2 ^ L := hsum_nat
  let q : Fin n → ℕ := fun k => start k / 2 ^ (L - ℓ (σ k))
  have hq_lt : ∀ k : Fin n, q k < 2 ^ (ℓ (σ k)) := by
    intro k
    dsimp only [q]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have hL : ℓ (σ k) + (L - ℓ (σ k)) = L := Nat.add_sub_of_le (hle_L k)
    rw [← pow_add, hL]
    have hpos : 0 < 2 ^ (L - ℓ (σ k)) := by positivity
    linarith [hlt k]
  let C' : Fin n → List Bool := fun k => natToBits (ℓ (σ k)) (q k)
  let C : Fin n → List Bool := fun i => C' (σ.symm i)
  refine ⟨C, ?_, ?_⟩
  · intro i j hij hpre
    have hpre' : C' (σ.symm i) <+: C' (σ.symm j) := hpre
    have hij' : σ.symm i ≠ σ.symm j := fun h => hij (σ.symm.injective h)
    have hlen_le : (C' (σ.symm i)).length ≤ (C' (σ.symm j)).length := hpre'.length_le
    simp only [C', natToBits_length] at hlen_le
    set a := σ.symm i
    set b := σ.symm j
    have hdiv := natToBits_isPrefix_iff hlen_le (hq_lt a) (hq_lt b) hpre'
    have hstart_b : start b = q b * 2 ^ (L - ℓ (σ b)) :=
      (Nat.div_mul_cancel (hdvd b)).symm
    have hstart_a : start a = q a * 2 ^ (L - ℓ (σ a)) :=
      (Nat.div_mul_cancel (hdvd a)).symm
    have hpow_eq : 2 ^ (L - ℓ (σ a)) = 2 ^ (ℓ (σ b) - ℓ (σ a)) * 2 ^ (L - ℓ (σ b)) := by
      rw [← pow_add]
      congr 1
      have haL := hle_L a
      have hbL := hle_L b
      omega
    have hqb_range : q a * 2 ^ (ℓ (σ b) - ℓ (σ a)) ≤ q b ∧
        q b < (q a + 1) * 2 ^ (ℓ (σ b) - ℓ (σ a)) := by
      rw [← hdiv]
      exact ⟨Nat.div_mul_le_self _ _, by
        rw [add_mul, one_mul]
        exact Nat.lt_div_mul_add (Nat.pow_pos (by norm_num))⟩
    have hsb_range : start a ≤ start b ∧ start b < start a + 2 ^ (L - ℓ (σ a)) := by
      constructor
      · calc start a = q a * 2 ^ (L - ℓ (σ a)) := hstart_a
          _ = (q a * 2 ^ (ℓ (σ b) - ℓ (σ a))) * 2 ^ (L - ℓ (σ b)) := by
              rw [hpow_eq, mul_assoc]
          _ ≤ q b * 2 ^ (L - ℓ (σ b)) := by gcongr; exact hqb_range.1
          _ = start b := hstart_b.symm
      · calc start b = q b * 2 ^ (L - ℓ (σ b)) := hstart_b
          _ < ((q a + 1) * 2 ^ (ℓ (σ b) - ℓ (σ a))) * 2 ^ (L - ℓ (σ b)) := by
              gcongr; exact hqb_range.2
          _ = (q a + 1) * 2 ^ (L - ℓ (σ a)) := by rw [hpow_eq, mul_assoc]
          _ = start a + 2 ^ (L - ℓ (σ a)) := by rw [add_mul, one_mul, hstart_a]
    rcases lt_or_gt_of_ne hij' with hab | hba
    · have hsub : insert a (Finset.univ.filter (· < a)) ⊆ Finset.univ.filter (· < b) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | hxa
        · exact hab
        · exact lt_trans hxa hab
      have hnot : a ∉ Finset.univ.filter (· < a) := by simp
      have hle_sb : start a + 2 ^ (L - ℓ (σ a)) ≤ start b := by
        calc start a + 2 ^ (L - ℓ (σ a))
            = ∑ x ∈ insert a (Finset.univ.filter (· < a)), 2 ^ (L - ℓ (σ x)) := by
              rw [Finset.sum_insert hnot, add_comm]
          _ ≤ start b :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      omega
    · have hsub : insert b (Finset.univ.filter (· < b)) ⊆ Finset.univ.filter (· < a) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with rfl | hxb
        · exact hba
        · exact lt_trans hxb hba
      have hnot : b ∉ Finset.univ.filter (· < b) := by simp
      have hle_sa : start b + 2 ^ (L - ℓ (σ b)) ≤ start a := by
        calc start b + 2 ^ (L - ℓ (σ b))
            = ∑ x ∈ insert b (Finset.univ.filter (· < b)), 2 ^ (L - ℓ (σ x)) := by
              rw [Finset.sum_insert hnot, add_comm]
          _ ≤ start a :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      have : 0 < 2 ^ (L - ℓ (σ b)) := Nat.pow_pos (by norm_num)
      omega
  · intro i
    simp [C, C', natToBits_length]

/-- **Gibbs' inequality**: for a probability distribution `p` and a sub-probability
distribution `q > 0` (`∑ q ≤ 1`), the KL divergence `∑ p_i log(p_i / q_i)` is nonnegative. -/
theorem gibbs_inequality {n : ℕ} (p q : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hq0 : ∀ i, 0 < q i) (hq1 : ∑ i, q i ≤ 1) :
    0 ≤ ∑ i : Fin n, p i * Real.log (p i / q i) := by
  have hterm : ∀ i : Fin n, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    by_cases hpi : p i = 0
    · simp only [hpi, zero_div, Real.log_zero, mul_zero, zero_sub]
      linarith [hq0 i]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq0 i) hpi_pos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpi_pos.le
      have h1 : p i * Real.log (q i / p i) = - (p i * Real.log (p i / q i)) := by
        rw [← mul_neg, ← Real.log_inv, inv_div]
      have h2 : p i * (q i / p i - 1) = q i - p i := by
        field_simp
      rw [h1, h2] at hmul
      linarith
  calc (0 : ℝ) ≤ 1 - ∑ i : Fin n, q i := sub_nonneg.mpr hq1
    _ = ∑ i : Fin n, (p i - q i) := by rw [Finset.sum_sub_distrib, hp1]
    _ ≤ ∑ i : Fin n, p i * Real.log (p i / q i) := Finset.sum_le_sum (fun i _ => hterm i)

/-- Shannon entropy (in bits, base 2) of a finite probability distribution `p`. -/
noncomputable def shannonEntropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  - ∑ i : Fin n, p i * Real.logb 2 (p i)

/-- Expected codeword length of a binary code `C` under distribution `p`. -/
noncomputable def expectedLength {n : ℕ} (p : Fin n → ℝ) (C : Fin n → List Bool) : ℝ :=
  ∑ i : Fin n, p i * ((C i).length : ℝ)

/-- **Shannon's source coding theorem (lower bound)**: the expected length of any
uniquely decodable binary code for distribution `p` is at least the Shannon entropy `H(p)`. -/
theorem shannon_source_coding_lower_bound {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (C : Fin n → List Bool) (hud : IsUniquelyDecodable C) :
    shannonEntropy p ≤ expectedLength p C := by
  let q : Fin n → ℝ := fun i => (2 : ℝ) ^ (-(C i).length : ℤ)
  have hq0 : ∀ i, 0 < q i := fun i => by positivity
  have hq1 : ∑ i, q i ≤ 1 := kraft_mcmillan_inequality C hud
  have hgibbs := gibbs_inequality p q hp0 hp1 hq0 hq1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum : ∑ i : Fin n, p i * Real.log (p i / q i) =
      Real.log 2 * (expectedLength p C - shannonEntropy p) := by
    simp only [expectedLength, shannonEntropy, sub_neg_eq_add, Finset.mul_sum, mul_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpi)
      rw [Real.log_div hpi_pos.ne' (hq0 i).ne']
      have hqi : Real.log (q i) = -((C i).length : ℝ) * Real.log 2 := by
        dsimp only [q]
        rw [← Real.rpow_intCast, Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        simp
      rw [hqi, Real.logb]
      field_simp
      ring
  rw [hsum] at hgibbs
  have hnonneg : 0 ≤ expectedLength p C - shannonEntropy p :=
    (mul_nonneg_iff_of_pos_left hlog2).mp hgibbs
  linarith

/-- **Shannon's source coding theorem (upper bound)**: for any positive finite
probability distribution `p`, there exists a prefix-free binary code `C` with
expected length strictly less than `H(p) + 1`. -/
theorem shannon_source_coding_upper_bound {n : ℕ} (p : Fin n → ℝ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) :
    ∃ C : Fin n → List Bool, IsPrefixFree C ∧ expectedLength p C < shannonEntropy p + 1 := by
  let ℓ : Fin n → ℕ := fun i => Nat.ceil (-Real.logb 2 (p i))
  have hle_ℓ : ∀ i : Fin n, -Real.logb 2 (p i) ≤ (ℓ i : ℝ) := fun i =>
    Nat.le_ceil (-Real.logb 2 (p i))
  have hkraft : ∑ i : Fin n, (2 : ℝ) ^ (-(ℓ i : ℤ)) ≤ 1 := by
    calc ∑ i : Fin n, (2 : ℝ) ^ (-(ℓ i : ℤ))
        = ∑ i : Fin n, (2 : ℝ) ^ (-(ℓ i : ℝ)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [← Real.rpow_intCast]
          norm_cast
      _ ≤ ∑ i : Fin n, (2 : ℝ) ^ (Real.logb 2 (p i)) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ?_
          linarith [hle_ℓ i]
      _ = ∑ i : Fin n, p i := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          exact Real.rpow_logb (by norm_num) (by norm_num) (hp0 i)
      _ = 1 := hp1
  obtain ⟨C, hpf, hlen⟩ := exists_prefix_free_of_kraft ℓ hkraft
  refine ⟨C, hpf, ?_⟩
  have hℓ_lt : ∀ i : Fin n, (ℓ i : ℝ) < -Real.logb 2 (p i) + 1 := by
    intro i
    dsimp only [ℓ]
    have hpi_le_one : p i ≤ 1 := by
      have hsingle : p i ≤ ∑ j : Fin n, p j :=
        Finset.single_le_sum (fun j _ => (hp0 j).le) (Finset.mem_univ i)
      linarith [hp1]
    have hlog_le : Real.logb 2 (p i) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (hp0 i).le hpi_le_one
    have hnn : 0 ≤ -Real.logb 2 (p i) := by linarith
    exact Nat.ceil_lt_add_one hnn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hp1
    norm_num at hp1
  calc expectedLength p C
      = ∑ i : Fin n, p i * (ℓ i : ℝ) := by
        simp only [expectedLength, hlen]
    _ < ∑ i : Fin n, p i * (-Real.logb 2 (p i) + 1) := by
        refine Finset.sum_lt_sum (fun i _ => ?_) ?_
        · exact mul_le_mul_of_nonneg_left (hℓ_lt i).le (hp0 i).le
        · obtain ⟨i₀, hi₀⟩ := hne
          exact ⟨i₀, hi₀, mul_lt_mul_of_pos_left (hℓ_lt i₀) (hp0 i₀)⟩
    _ = shannonEntropy p + 1 := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib, hp1, shannonEntropy, mul_neg,
          Finset.sum_neg_distrib]

end ShannonCoding

end
