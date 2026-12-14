module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Tactic

@[expose] public section

namespace StanleyReciprocity

open Finset Polynomial Classical

/-- The number of weak order-preserving maps `f : P → Fin n` (`Monotone f`). -/
noncomputable def weakOrderCount (P : Type*) [Fintype P] [PartialOrder P] (n : ℕ) : ℕ :=
  Fintype.card { f : P → Fin n // Monotone f }

/-- The number of strict order-preserving maps `f : P → Fin n` (`StrictMono f`). -/
noncomputable def strictOrderCount (P : Type*) [Fintype P] [PartialOrder P] (n : ℕ) : ℕ :=
  Fintype.card { f : P → Fin n // StrictMono f }

/-- Every finite poset admits a linear extension `ω : P ≃ Fin |P|` (`Monotone ω`). -/
private lemma exists_linearExtension_aux {P : Type*} [PartialOrder P] :
    ∀ (k : ℕ) (S : Finset P), S.card = k →
      ∃ ω : S ≃ Fin k, ∀ x y : S, x.1 ≤ y.1 → ω x ≤ ω y := by
  intro k
  induction k with
  | zero =>
    intro S hS
    have h_empty : S = ∅ := Finset.card_eq_zero.mp hS
    have : IsEmpty S := ⟨fun x => by subst h_empty; exact Finset.notMem_empty x.1 x.2⟩
    exact ⟨Equiv.equivOfIsEmpty S (Fin 0), fun x => isEmptyElim x⟩
  | succ k ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := S.exists_minimal hne
    let S' := S.erase x₀
    have hS' : S'.card = k := by rw [Finset.card_erase_of_mem hx₀_mem, hS]; omega
    obtain ⟨ω', hω'⟩ := ih S' hS'
    let h_split : S ≃ Option S' :=
      { toFun := fun x =>
          if hx : x.1 = x₀ then none
          else some ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
        invFun := fun o => match o with
          | none => ⟨x₀, hx₀_mem⟩
          | some y => ⟨y.1, Finset.erase_subset x₀ S y.2⟩
        left_inv := fun x => by
          by_cases hx : x.1 = x₀
          · simp [hx]; exact Subtype.ext hx.symm
          · simp [hx]
        right_inv := fun o => by
          rcases o with _ | y
          · simp
          · have hy : y.1 ≠ x₀ := (Finset.mem_erase.mp y.2).1
            simp [hy] }
    let h_opt : Option (Fin k) ≃ Fin (k + 1) :=
      { toFun := fun o => match o with
          | none => 0
          | some i => i.succ
        invFun := fun i => Fin.cases none some i
        left_inv := fun o => by rcases o with _ | i <;> simp
        right_inv := fun i => by induction i using Fin.cases <;> simp }
    let ω : S ≃ Fin (k + 1) := h_split.trans ((Equiv.optionCongr ω').trans h_opt)
    refine ⟨ω, fun x y hxy => ?_⟩
    dsimp [ω, h_split, h_opt]
    by_cases hx : x.1 = x₀ <;> by_cases hy : y.1 = x₀
    · simp [hx, hy]
    · simp [hx, hy]
    · exfalso
      exact hx (le_antisymm (hy ▸ hxy) (hx₀_min x.2 (hy ▸ hxy)))
    · simp only [hx, hy, ↓reduceDIte, Equiv.optionCongr_apply, Option.map_some]
      exact Fin.succ_le_succ_iff.mpr (hω' _ _ hxy)

lemma exists_linearExtension (P : Type*) [Fintype P] [PartialOrder P] :
    ∃ ω : P ≃ Fin (Fintype.card P), Monotone ω := by
  obtain ⟨ω, hω⟩ := exists_linearExtension_aux (Fintype.card P) Finset.univ Finset.card_univ
  let e : P ≃ (Finset.univ : Finset P) :=
    { toFun := fun x => ⟨x, Finset.mem_univ x⟩
      invFun := fun x => x.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨e.trans ω, fun x y hxy => hω (e x) (e y) hxy⟩

/-- The finite set of linear extensions of `P` as bijections `Fin |P| ≃ P`. -/
noncomputable def linExts (P : Type*) [Fintype P] [PartialOrder P] :
    Finset (Fin (Fintype.card P) ≃ P) :=
  letI : Fintype (Fin (Fintype.card P) ≃ P) := Equiv.instFintype
  Finset.univ.filter (fun π => ∀ i j, π i ≤ π j → i ≤ j)

private lemma mem_linExts {P : Type*} [Fintype P] [PartialOrder P]
    {π : Fin (Fintype.card P) ≃ P} :
    π ∈ linExts P ↔ ∀ i j, π i ≤ π j → i ≤ j := by
  simp [linExts]

private lemma linExts_nonempty {P : Type*} [Fintype P] [PartialOrder P]
    (ω : P ≃ Fin (Fintype.card P)) (hω : Monotone ω) :
    (linExts P).Nonempty := by
  refine ⟨ω.symm, mem_linExts.mpr fun i j hij => ?_⟩
  simpa using hω hij

/-- Number of descents of a linear extension `π` relative to a natural labeling `ω`. -/
noncomputable def desCount {P : Type*} [Fintype P]
    (ω : P ≃ Fin (Fintype.card P)) (π : Fin (Fintype.card P) ≃ P) : ℕ :=
  (Finset.univ.filter (fun i : Fin (Fintype.card P) =>
    ∃ h : i.val + 1 < Fintype.card P, ω (π ⟨i.val + 1, h⟩) < ω (π i))).card

private lemma desCount_lt_card {P : Type*} [Fintype P] (hpos : 0 < Fintype.card P)
    (ω : P ≃ Fin (Fintype.card P)) (π : Fin (Fintype.card P) ≃ P) :
    desCount ω π < Fintype.card P := by
  unfold desCount
  have hnot : (⟨Fintype.card P - 1, Nat.sub_lt hpos zero_lt_one⟩ : Fin (Fintype.card P)) ∉
      Finset.univ.filter (fun i : Fin (Fintype.card P) =>
        ∃ h : i.val + 1 < Fintype.card P, ω (π ⟨i.val + 1, h⟩) < ω (π i)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists]
    intro h; omega
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset _ _, fun heq => hnot (heq.symm ▸ Finset.mem_univ _)⟩)
  rwa [Finset.card_univ, Fintype.card_fin] at hlt

/-- Number of strict monotone maps `Fin m → Fin N` is `N.choose m`. -/
private lemma card_strictMono_fin (m N : ℕ) :
    Fintype.card { f : Fin m → Fin N // StrictMono f } = N.choose m := by
  let e : { f : Fin m → Fin N // StrictMono f } ≃
      (Finset.powersetCard m (Finset.univ : Finset (Fin N))) :=
    { toFun := fun f =>
        ⟨Finset.image f.1 Finset.univ, Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by
            rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_fin]⟩⟩
      invFun := fun S =>
        ⟨(S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 : Fin m → Fin N),
          (S.1.orderEmbOfFin _).strictMono⟩
      left_inv := fun f => by
        ext i
        let s := Finset.image f.1 Finset.univ
        have hs : s.card = m := by
          rw [Finset.card_image_of_injective _ f.2.injective, Finset.card_fin]
        have h_emb : s.orderEmbOfFin hs = OrderEmbedding.ofStrictMono f.1 f.2 :=
          (Finset.orderEmbOfFin_unique' hs (fun x => by simp [s])).symm
        exact congrArg (fun g : Fin m ↪o Fin N => (g i).val) h_emb
      right_inv := fun S => by
        ext x
        have hS := (Finset.mem_powersetCard.mp S.2).2
        have h_sub : Finset.image (S.1.orderEmbOfFin hS) Finset.univ ⊆ S.1 := by
          intro y hy
          rw [Finset.mem_image] at hy
          rcases hy with ⟨i, _, rfl⟩
          exact Finset.orderEmbOfFin_mem S.1 hS i
        have h_card : S.1.card ≤ (Finset.image (S.1.orderEmbOfFin hS) Finset.univ).card := by
          rw [Finset.card_image_of_injective _ (S.1.orderEmbOfFin hS).injective, Finset.card_fin, hS]
        have h_eq := Finset.eq_of_subset_of_card_le h_sub h_card
        change x ∈ Finset.image (S.1.orderEmbOfFin hS) Finset.univ ↔ x ∈ S.1
        rw [h_eq] }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_fin]

/-- Number of monotone maps `Fin m → Fin k` is `(k + m - 1).choose m` (for `k ≥ 1`, and `0` for `k = 0, m ≥ 1`). -/
private lemma card_monotone_fin (m k : ℕ) :
    Fintype.card { f : Fin m → Fin k // Monotone f } = (k + m - 1).choose m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Unique { f : Fin 0 → Fin k // Monotone f } :=
      ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, fun f => by ext i; exact Fin.elim0 i⟩
    simp [Fintype.card_unique]
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · have : IsEmpty { f : Fin m → Fin 0 // Monotone f } :=
        ⟨fun f => Fin.elim0 (f.1 ⟨0, hm⟩)⟩
      rw [Fintype.card_eq_zero, zero_add, Nat.choose_eq_zero_of_lt (Nat.sub_lt hm zero_lt_one)]
    · have heq : Fintype.card { f : Fin m → Fin k // Monotone f } =
          Fintype.card { g : Fin m → Fin (k + m - 1) // StrictMono g } := by
        refine Fintype.card_congr
          { toFun := fun f =>
              ⟨fun i => ⟨(f.1 i).val + i.val, by
                have := (f.1 i).isLt; have := i.isLt; omega⟩,
                fun i j hij => by
                  simp only [Fin.lt_def]
                  have hle : (f.1 i).val ≤ (f.1 j).val := f.2 hij.le
                  have hlt : i.val < j.val := hij
                  omega⟩
            invFun := fun g =>
              ⟨fun i => ⟨(g.1 i).val - i.val, by
                have h_ub : ∀ (a : Fin m), (g.1 a).val - a.val < k := fun a => by
                  have h_diff : ∀ d : ℕ, (h : a.val + d < m) →
                      (g.1 a).val + d ≤ (g.1 ⟨a.val + d, h⟩).val := by
                    intro d
                    induction d with
                    | zero => intro _; simp
                    | succ d ihd =>
                      intro h
                      have h1 := ihd (by omega)
                      have hlt : (g.1 ⟨a.val + d, by omega⟩).val < (g.1 ⟨a.val + d + 1, h⟩).val :=
                        g.2 (Fin.lt_def.mpr (by simp))
                      have h_idx : (⟨a.val + (d + 1), h⟩ : Fin m) = ⟨a.val + d + 1, h⟩ := by
                        ext; simp [Nat.add_assoc]
                      rw [h_idx]; omega
                  have h_last := h_diff (m - 1 - a.val) (by omega)
                  have hmax := (g.1 ⟨a.val + (m - 1 - a.val), by omega⟩).isLt
                  omega
                exact h_ub i⟩,
                fun i j hij => by
                  simp only [Fin.le_def]
                  have h_diff : ∀ d : ℕ, (h : i.val + d < m) →
                      (g.1 i).val + d ≤ (g.1 ⟨i.val + d, h⟩).val := by
                    intro d
                    induction d with
                    | zero => intro _; simp
                    | succ d ihd =>
                      intro h
                      have h1 := ihd (by omega)
                      have hlt : (g.1 ⟨i.val + d, by omega⟩).val < (g.1 ⟨i.val + d + 1, h⟩).val :=
                        g.2 (Fin.lt_def.mpr (by simp))
                      have h_idx : (⟨i.val + (d + 1), h⟩ : Fin m) = ⟨i.val + d + 1, h⟩ := by
                        ext; simp [Nat.add_assoc]
                      rw [h_idx]; omega
                  have hij' : i.val ≤ j.val := hij
                  have hj_lt := j.isLt
                  have h_d := h_diff (j.val - i.val) (by omega)
                  have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := by
                    ext; dsimp; omega
                  simp only [hj_eq] at h_d
                  omega⟩
            left_inv := fun f => by ext i; simp
            right_inv := fun g => by
              ext i
              have h_lb : ∀ (d : ℕ) (hd : d < m), d ≤ (g.1 ⟨d, hd⟩).val := by
                intro d
                induction d with
                | zero => intro _; simp
                | succ d ih =>
                  intro hd
                  have h1 := ih (by omega)
                  have hlt : (g.1 ⟨d, by omega⟩).val < (g.1 ⟨d + 1, hd⟩).val :=
                    g.2 (Fin.lt_def.mpr (by simp))
                  omega
              have hi_lb := h_lb i.val i.isLt
              have hi_eq : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
              rw [hi_eq] at hi_lb
              dsimp
              omega }
      rw [heq, card_strictMono_fin]

/-- Number of monotone maps `Fin m → Fin n` with strict jumps at a given set `J` of indices. -/
private lemma card_monotone_with_jumps (m n : ℕ) (J : Finset (Fin m))
    (hJ : ∀ i ∈ J, i.val + 1 < m) :
    Fintype.card { g : Fin m → Fin n //
      Monotone g ∧ ∀ i ∈ J, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ } =
      (n + m - 1 - J.card).choose m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hJ0 : J = ∅ := Finset.eq_empty_of_forall_notMem (fun i _ => Fin.elim0 i)
    subst hJ0
    have : Unique { g : Fin 0 → Fin n //
        Monotone g ∧ ∀ i ∈ (∅ : Finset (Fin 0)), ∀ h : i.val + 1 < 0, g i < g ⟨i.val + 1, h⟩ } :=
      ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i hi => absurd hi (Finset.notMem_empty i)⟩⟩,
        fun g => by ext i; exact Fin.elim0 i⟩
    rw [Fintype.card_unique]
    simp
  · let s (i : Fin m) : ℕ := (J.filter (fun j => j.val < i.val)).card
    have hs_step : ∀ (i : Fin m) (h : i.val + 1 < m),
        s ⟨i.val + 1, h⟩ = s i + if i ∈ J then 1 else 0 := by
      intro i h
      have heq : J.filter (fun j => j.val < i.val + 1) =
          if i ∈ J then insert i (J.filter (fun j => j.val < i.val))
          else J.filter (fun j => j.val < i.val) := by
        split_ifs with hi <;> ext j
        · simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hj, hlt⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h1
            · exact Or.inr ⟨hj, h1⟩
            · exact Or.inl (Fin.ext h1)
          · rintro (rfl | ⟨hj, h1⟩)
            · exact ⟨hi, Nat.lt_succ_self _⟩
            · exact ⟨hj, Nat.lt_succ_of_lt h1⟩
        · simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hj, hlt⟩
            refine ⟨hj, lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun he => hi (Fin.ext he ▸ hj))⟩
          · rintro ⟨hj, hlt⟩
            exact ⟨hj, Nat.lt_succ_of_lt hlt⟩
      dsimp [s]
      rw [heq]
      split_ifs with hi
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    have hs_last : s ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = J.card := by
      dsimp [s]
      congr 1
      ext j
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      intro hj
      have := hJ j hj
      omega
    have hs_mono : ∀ {i j : Fin m}, i ≤ j → s i ≤ s j := fun hij =>
      Finset.card_le_card (fun _ hx => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hx).1, lt_of_lt_of_le (Finset.mem_filter.mp hx).2 (Fin.le_def.mp hij)⟩)
    have hs_le_card : ∀ i : Fin m, s i ≤ J.card := fun i =>
      Finset.card_le_card (Finset.filter_subset _ _)
    by_cases hnJ : n ≤ J.card
    · have : IsEmpty { g : Fin m → Fin n //
          Monotone g ∧ ∀ i ∈ J, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ } := by
        refine ⟨fun g => ?_⟩
        have h_lb : ∀ d : ℕ, (hd : d < m) → s ⟨d, hd⟩ ≤ (g.1 ⟨d, hd⟩).val := by
          intro d
          induction d with
          | zero =>
            intro _
            have h0 : J.filter (fun j => j.val < 0) = ∅ := by ext x; simp
            dsimp [s]; rw [h0]; simp
          | succ d ih =>
            intro hd
            have h1 := ih (by omega)
            have hstep := hs_step ⟨d, by omega⟩ hd
            have hmono : (g.1 ⟨d, by omega⟩).val ≤ (g.1 ⟨d + 1, hd⟩).val :=
              g.2.1 (show (⟨d, by omega⟩ : Fin m) ≤ ⟨d + 1, hd⟩ by simp [Fin.le_def])
            by_cases hmem : (⟨d, by omega⟩ : Fin m) ∈ J
            · have hlt : (g.1 ⟨d, by omega⟩).val < (g.1 ⟨d + 1, hd⟩).val :=
                g.2.2 ⟨d, by omega⟩ hmem hd
              rw [hstep]
              simp only [hmem, ↓reduceIte]
              omega
            · rw [hstep]
              simp only [hmem, ↓reduceIte, add_zero]
              exact le_trans h1 hmono
        have hlast := h_lb (m - 1) (Nat.sub_lt hm zero_lt_one)
        rw [hs_last] at hlast
        have hlt := (g.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).isLt
        omega
      rw [Fintype.card_eq_zero]
      symm
      exact Nat.choose_eq_zero_of_lt (by omega)
    · push Not at hnJ
      have heq : Fintype.card { g : Fin m → Fin n //
          Monotone g ∧ ∀ i ∈ J, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ } =
          Fintype.card { g' : Fin m → Fin (n - J.card) // Monotone g' } := by
        refine Fintype.card_congr
          { toFun := fun g =>
              ⟨fun i => ⟨(g.1 i).val - s i, by
                have h_diff : ∀ d : ℕ, (hd : i.val + d < m) →
                    (g.1 i).val + (s ⟨i.val + d, hd⟩ - s i) ≤ (g.1 ⟨i.val + d, hd⟩).val := by
                  intro d
                  induction d with
                  | zero => intro _; simp
                  | succ d ihd =>
                    intro hd
                    have h1 := ihd (by omega)
                    have hstep := hs_step ⟨i.val + d, by omega⟩ hd
                    have hle : s i ≤ s ⟨i.val + d, by omega⟩ := hs_mono (by simp [Fin.le_def])
                    have hmono : (g.1 ⟨i.val + d, by omega⟩).val ≤ (g.1 ⟨i.val + d + 1, hd⟩).val :=
                      g.2.1 (show (⟨i.val + d, by omega⟩ : Fin m) ≤ ⟨i.val + d + 1, hd⟩ by simp [Fin.le_def])
                    have h_idx : (⟨i.val + (d + 1), hd⟩ : Fin m) = ⟨i.val + d + 1, hd⟩ := by
                      ext; simp [Nat.add_assoc]
                    by_cases hmem : (⟨i.val + d, by omega⟩ : Fin m) ∈ J
                    · have hlt : (g.1 ⟨i.val + d, by omega⟩).val < (g.1 ⟨i.val + d + 1, hd⟩).val :=
                        g.2.2 ⟨i.val + d, by omega⟩ hmem hd
                      rw [h_idx, hstep]
                      simp only [hmem, ↓reduceIte]
                      omega
                    · rw [h_idx, hstep]
                      simp only [hmem, ↓reduceIte, add_zero]
                      exact le_trans h1 hmono
                have hi_le : i.val ≤ m - 1 := by omega
                have h_d := h_diff (m - 1 - i.val) (by omega)
                have h_eq_last : (⟨i.val + (m - 1 - i.val), by omega⟩ : Fin m) =
                    ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by ext; simp only; omega
                rw [h_eq_last, hs_last] at h_d
                have hlt := (g.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩).isLt
                have hsi := hs_le_card i
                omega⟩,
                fun i j hij => by
                  simp only [Fin.le_def]
                  have h_diff : ∀ d : ℕ, (hd : i.val + d < m) →
                      (g.1 i).val + (s ⟨i.val + d, hd⟩ - s i) ≤ (g.1 ⟨i.val + d, hd⟩).val := by
                    intro d
                    induction d with
                    | zero => intro _; simp
                    | succ d ihd =>
                      intro hd
                      have h1 := ihd (by omega)
                      have hstep := hs_step ⟨i.val + d, by omega⟩ hd
                      have hle : s i ≤ s ⟨i.val + d, by omega⟩ := hs_mono (by simp [Fin.le_def])
                      have hmono : (g.1 ⟨i.val + d, by omega⟩).val ≤ (g.1 ⟨i.val + d + 1, hd⟩).val :=
                        g.2.1 (show (⟨i.val + d, by omega⟩ : Fin m) ≤ ⟨i.val + d + 1, hd⟩ by simp [Fin.le_def])
                      have h_idx : (⟨i.val + (d + 1), hd⟩ : Fin m) = ⟨i.val + d + 1, hd⟩ := by
                        ext; simp [Nat.add_assoc]
                      by_cases hmem : (⟨i.val + d, by omega⟩ : Fin m) ∈ J
                      · have hlt : (g.1 ⟨i.val + d, by omega⟩).val < (g.1 ⟨i.val + d + 1, hd⟩).val :=
                          g.2.2 ⟨i.val + d, by omega⟩ hmem hd
                        rw [h_idx, hstep]
                        simp only [hmem, ↓reduceIte]
                        omega
                      · rw [h_idx, hstep]
                        simp only [hmem, ↓reduceIte, add_zero]
                        exact le_trans h1 hmono
                  have hij' : i.val ≤ j.val := hij
                  have hj_lt := j.isLt
                  have h_d := h_diff (j.val - i.val) (by omega)
                  have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := by
                    ext; dsimp; omega
                  simp only [hj_eq] at h_d
                  have hsi := hs_mono hij
                  omega⟩
            invFun := fun g' =>
              ⟨fun i => ⟨(g'.1 i).val + s i, by
                have := (g'.1 i).isLt
                have := hs_le_card i
                omega⟩,
                ⟨fun i j hij => by
                  simp only [Fin.le_def]
                  have hle : (g'.1 i).val ≤ (g'.1 j).val := g'.2 hij
                  have hs := hs_mono hij
                  omega,
                 fun i hi h => by
                  simp only [Fin.lt_def]
                  have hle : (g'.1 i).val ≤ (g'.1 ⟨i.val + 1, h⟩).val :=
                    g'.2 (show i ≤ ⟨i.val + 1, h⟩ by simp [Fin.le_def])
                  have hstep := hs_step i h
                  rw [hstep]
                  simp only [hi, ↓reduceIte]
                  omega⟩⟩
            left_inv := fun g => by
              ext i
              have h_lb : ∀ d : ℕ, (hd : d < m) → s ⟨d, hd⟩ ≤ (g.1 ⟨d, hd⟩).val := by
                intro d
                induction d with
                | zero =>
                  intro _
                  have h0 : J.filter (fun j => j.val < 0) = ∅ := by ext x; simp
                  dsimp [s]; rw [h0]; simp
                | succ d ih =>
                  intro hd
                  have h1 := ih (by omega)
                  have hstep := hs_step ⟨d, by omega⟩ hd
                  have hmono : (g.1 ⟨d, by omega⟩).val ≤ (g.1 ⟨d + 1, hd⟩).val :=
                    g.2.1 (show (⟨d, by omega⟩ : Fin m) ≤ ⟨d + 1, hd⟩ by simp [Fin.le_def])
                  by_cases hmem : (⟨d, by omega⟩ : Fin m) ∈ J
                  · have hlt : (g.1 ⟨d, by omega⟩).val < (g.1 ⟨d + 1, hd⟩).val :=
                      g.2.2 ⟨d, by omega⟩ hmem hd
                    rw [hstep]
                    simp only [hmem, ↓reduceIte]
                    omega
                  · rw [hstep]
                    simp only [hmem, ↓reduceIte, add_zero]
                    exact le_trans h1 hmono
              have hsi := h_lb i.val i.isLt
              have hi_eq : (⟨i.val, i.isLt⟩ : Fin m) = i := rfl
              rw [hi_eq] at hsi
              dsimp
              omega
            right_inv := fun g' => by ext i; simp }
      rw [heq, card_monotone_fin]
      congr 1
      omega

/-- Build a bijection `Fin |P| ≃ P` sorting `P` by a strict-total-order relation `lt`. -/
private noncomputable def sortEquiv {P : Type*} [Fintype P]
    (lt : P → P → Prop) [IsStrictTotalOrder P lt] :
    { π : Fin (Fintype.card P) ≃ P // ∀ i j, i < j → lt (π i) (π j) } := by
  letI : LinearOrder P := linearOrderOfSTO lt
  let emb : Fin (Fintype.card P) ↪o P := Finset.univ.orderEmbOfFin Finset.card_univ
  have hbij : Function.Bijective emb :=
    (Fintype.bijective_iff_injective_and_card emb).mpr ⟨emb.injective, by simp⟩
  exact ⟨Equiv.ofBijective emb hbij, fun i j hij => emb.strictMono hij⟩

/-- Decomposition of `weakOrderCount P n` over linear extensions. -/
private lemma weakOrderCount_eq_sum {P : Type*} [Fintype P] [PartialOrder P]
    (ω : P ≃ Fin (Fintype.card P)) (hω : Monotone ω) (n : ℕ) :
    weakOrderCount P n =
      ∑ π ∈ linExts P, (n + Fintype.card P - 1 - desCount ω π).choose (Fintype.card P) := by
  let m := Fintype.card P
  let J (π : Fin m ≃ P) : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => ∃ h : i.val + 1 < m, ω (π ⟨i.val + 1, h⟩) < ω (π i))
  have hJ_card : ∀ π, (J π).card = desCount ω π := fun π => by
    unfold desCount; rfl
  let Valid (π : Fin m ≃ P) := { g : Fin m → Fin n //
    Monotone g ∧ ∀ i ∈ J π, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ }
  have h_bij : Fintype.card { f : P → Fin n // Monotone f } =
      Fintype.card (Σ π : { π : Fin m ≃ P // π ∈ linExts P }, Valid π.1) := by
    refine Fintype.card_congr
      { toFun := fun f =>
          let lt : P → P → Prop := fun x y => f.1 x < f.1 y ∨ (f.1 x = f.1 y ∧ ω x < ω y)
          have hsto : IsStrictTotalOrder P lt :=
            { irrefl := fun x h => by rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
              trans := fun x y z hxy hyz => by
                rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
                · exact Or.inl (lt_trans h1 h2)
                · exact Or.inl (e2 ▸ h1)
                · exact Or.inl (e1 ▸ h2)
                · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩
              trichotomous := fun x y hxy hyx => by
                rcases lt_trichotomy (f.1 x) (f.1 y) with h | h | h
                · exact absurd (Or.inl h) hxy
                · rcases lt_trichotomy (ω x) (ω y) with h' | h' | h'
                  · exact absurd (Or.inr ⟨h, h'⟩) hxy
                  · exact ω.injective h'
                  · exact absurd (Or.inr ⟨h.symm, h'⟩) hyx
                · exact absurd (Or.inl h) hyx }
          let π_pair := sortEquiv lt
          let π := π_pair.1
          have hπ_ext : π ∈ linExts P := mem_linExts.mpr fun i j hij => by
            by_contra hji
            have hlt : j < i := lt_of_not_ge hji
            have h_lt := π_pair.2 j i hlt
            rcases h_lt with h1 | ⟨_, h1⟩
            · exact not_lt_of_ge (f.2 hij) h1
            · exact not_lt_of_ge (hω hij) h1
          let g : Fin m → Fin n := f.1 ∘ π
          have hg_mono : Monotone g := fun i j hij => by
            rcases eq_or_lt_of_le hij with rfl | hlt
            · exact le_rfl
            · rcases π_pair.2 i j hlt with h1 | ⟨h1, _⟩
              · exact h1.le
              · exact h1.le
          have hg_jump : ∀ i ∈ J π, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ := by
            intro i hi h
            have hi' : ω (π ⟨i.val + 1, h⟩) < ω (π i) := by
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact hi.2
            have hlt : i < ⟨i.val + 1, h⟩ := by simp [Fin.lt_def]
            rcases π_pair.2 i ⟨i.val + 1, h⟩ hlt with h1 | ⟨_, h1⟩
            · exact h1
            · exact absurd (lt_trans h1 hi') (lt_irrefl _)
          ⟨⟨π, hπ_ext⟩, ⟨g, hg_mono, hg_jump⟩⟩
        invFun := fun ⟨π, g⟩ =>
          ⟨g.1 ∘ π.1.symm, fun x y hxy => by
            have hle : π.1.symm x ≤ π.1.symm y := by
              apply (mem_linExts.mp π.2)
              simpa using hxy
            exact g.2.1 hle⟩
        left_inv := fun f => by
          ext x
          simp [Function.comp]
        right_inv := fun ⟨⟨π, hπ⟩, ⟨g, hg_mono, hg_jump⟩⟩ => by
          let f : P → Fin n := g ∘ π.symm
          let lt : P → P → Prop := fun x y => f x < f y ∨ (f x = f y ∧ ω x < ω y)
          have hsto : IsStrictTotalOrder P lt :=
            { irrefl := fun x h => by rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
              trans := fun x y z hxy hyz => by
                rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
                · exact Or.inl (lt_trans h1 h2)
                · exact Or.inl (e2 ▸ h1)
                · exact Or.inl (e1 ▸ h2)
                · exact Or.inr ⟨e1.trans e2, lt_trans h1 h2⟩
              trichotomous := fun x y hxy hyx => by
                rcases lt_trichotomy (f x) (f y) with h | h | h
                · exact absurd (Or.inl h) hxy
                · rcases lt_trichotomy (ω x) (ω y) with h' | h' | h'
                  · exact absurd (Or.inr ⟨h, h'⟩) hxy
                  · exact ω.injective h'
                  · exact absurd (Or.inr ⟨h.symm, h'⟩) hyx
                · exact absurd (Or.inl h) hyx }
          let π_pair := sortEquiv lt
          have hπ_eq : π_pair.1 = π := by
            have h_mono : ∀ i j : Fin m, i < j → lt (π i) (π j) := by
              intro i j hij
              have hle : g i ≤ g j := hg_mono hij.le
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact Or.inl (by simpa [f] using hlt)
              · refine Or.inr ⟨by simpa [f] using heq, ?_⟩
                have h_ω : ∀ d : ℕ, (hd : i.val + d < m) → d ≥ 1 →
                    g i = g ⟨i.val + d, hd⟩ → ω (π i) < ω (π ⟨i.val + d, hd⟩) := by
                  intro d
                  induction d with
                  | zero => intro _ h0; omega
                  | succ d ihd =>
                    intro hd _ h_eq_d
                    have h_mid_le : g i ≤ g ⟨i.val + d, by omega⟩ :=
                      hg_mono (Fin.le_def.mpr (by simp))
                    have h_mid_le2 : g ⟨i.val + d, by omega⟩ ≤ g ⟨i.val + d + 1, hd⟩ :=
                      hg_mono (Fin.le_def.mpr (by simp))
                    have h_eq1 : g i = g ⟨i.val + d, by omega⟩ := le_antisymm h_mid_le (h_eq_d ▸ h_mid_le2)
                    have h_eq2 : g ⟨i.val + d, by omega⟩ = g ⟨i.val + d + 1, hd⟩ :=
                      le_antisymm h_mid_le2 (h_eq_d ▸ h_mid_le)
                    have h_step : ω (π ⟨i.val + d, by omega⟩) < ω (π ⟨i.val + d + 1, hd⟩) := by
                      by_contra hge
                      have hne : ω (π ⟨i.val + d, by omega⟩) ≠ ω (π ⟨i.val + d + 1, hd⟩) := by
                        intro heqω
                        have := π.injective (ω.injective heqω)
                        simp [Fin.ext_iff] at this
                      have hltω : ω (π ⟨i.val + d + 1, hd⟩) < ω (π ⟨i.val + d, by omega⟩) :=
                        lt_of_le_of_ne (not_lt.mp hge) hne.symm
                      have hmem : (⟨i.val + d, by omega⟩ : Fin m) ∈ J π := by
                        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨hd, hltω⟩
                      exact absurd h_eq2 (ne_of_lt (hg_jump ⟨i.val + d, by omega⟩ hmem hd))
                    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
                    · simpa using h_step
                    · exact lt_trans (ihd (by omega) hd_pos h_eq1) h_step
                have hj_lt := j.isLt
                have hij' : i.val < j.val := hij
                have h_d := h_ω (j.val - i.val) (by omega) (by omega)
                have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := by
                  ext; dsimp; omega
                simp only [hj_eq] at h_d
                exact h_d heq
            have h_bij_eq : ∀ i : Fin m, π_pair.1 i = π i := by
              intro i
              by_contra hne
              have h_set : ∀ k : ℕ, (hk : k < m) → π_pair.1 ⟨k, hk⟩ = π ⟨k, hk⟩ := by
                intro k
                induction k using Nat.strong_induction_on with
                | ind k ihk =>
                  intro hk
                  by_contra hnek
                  have h_tri : lt (π_pair.1 ⟨k, hk⟩) (π ⟨k, hk⟩) ∨
                      π_pair.1 ⟨k, hk⟩ = π ⟨k, hk⟩ ∨ lt (π ⟨k, hk⟩) (π_pair.1 ⟨k, hk⟩) := by
                    by_cases h1 : lt (π_pair.1 ⟨k, hk⟩) (π ⟨k, hk⟩)
                    · exact Or.inl h1
                    · by_cases h2 : lt (π ⟨k, hk⟩) (π_pair.1 ⟨k, hk⟩)
                      · exact Or.inr (Or.inr h2)
                      · exact Or.inr (Or.inl (hsto.trichotomous _ _ h1 h2))
                  rcases h_tri with hlt | heq | hgt
                  · obtain ⟨j, hj⟩ := π.surjective (π_pair.1 ⟨k, hk⟩)
                    have hj_lt : j.val < k := by
                      by_contra hj_ge
                      rcases eq_or_lt_of_le (not_lt.mp hj_ge) with hjk | hkj
                      · exact hnek (hj.symm.trans (congrArg π (Fin.ext hjk.symm)))
                      · have := h_mono ⟨k, hk⟩ j (Fin.lt_def.mpr hkj)
                        rw [hj] at this
                        exact hsto.irrefl _ (hsto.trans _ _ _ hlt this)
                    have h_ih := ihk j.val hj_lt (by omega)
                    have h_inj : π_pair.1 ⟨k, hk⟩ = π_pair.1 ⟨j.val, by omega⟩ := by
                      rw [h_ih]; exact hj.symm
                    have := π_pair.1.injective h_inj
                    simp [Fin.ext_iff] at this
                    omega
                  · exact hnek heq
                  · obtain ⟨j, hj⟩ := π_pair.1.surjective (π ⟨k, hk⟩)
                    have hj_lt : j.val < k := by
                      by_contra hj_ge
                      rcases eq_or_lt_of_le (not_lt.mp hj_ge) with hjk | hkj
                      · exact hnek ((congrArg π_pair.1 (Fin.ext hjk)).trans hj)
                      · have := π_pair.2 ⟨k, hk⟩ j (Fin.lt_def.mpr hkj)
                        rw [hj] at this
                        exact hsto.irrefl _ (hsto.trans _ _ _ hgt this)
                    have h_ih := ihk j.val hj_lt (by omega)
                    have h_inj : π ⟨k, hk⟩ = π ⟨j.val, by omega⟩ := by
                      rw [← h_ih]; exact hj.symm
                    have := π.injective h_inj
                    simp [Fin.ext_iff] at this
                    omega
              exact hne (h_set i.val i.isLt)
            exact Equiv.ext h_bij_eq
          have h_heq : ∀ (π₁ π₂ : Fin m ≃ P) (h : π₁ = π₂) (g₁ : Valid π₁) (g₂ : Valid π₂),
              (∀ i, g₁.1 i = g₂.1 i) → HEq g₁ g₂ := by
            rintro π₁ _ rfl ⟨g₁, _⟩ ⟨g₂, _⟩ hg
            exact heq_of_eq (Subtype.ext (funext hg))
          refine Sigma.ext (Subtype.ext hπ_eq) (h_heq _ _ hπ_eq _ _ (fun i => ?_))
          change g (π.symm (π_pair.1 i)) = g i
          rw [hπ_eq, Equiv.symm_apply_apply] }
  rw [weakOrderCount, h_bij, Fintype.card_sigma, ← Finset.sum_attach (linExts P)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [card_monotone_with_jumps m n (J π.1) (fun i hi => by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1)]
  rw [hJ_card]

/-- Decomposition of `strictOrderCount P n` over linear extensions. -/
private lemma strictOrderCount_eq_sum {P : Type*} [Fintype P] [PartialOrder P]
    (ω : P ≃ Fin (Fintype.card P)) (hω : Monotone ω) (n : ℕ) :
    strictOrderCount P n =
      ∑ π ∈ linExts P, (n + desCount ω π).choose (Fintype.card P) := by
  let m := Fintype.card P
  let J (π : Fin m ≃ P) : Finset (Fin m) :=
    Finset.univ.filter (fun i : Fin m => ∃ h : i.val + 1 < m, ω (π i) < ω (π ⟨i.val + 1, h⟩))
  have hJ_card : ∀ π, (J π).card + desCount ω π = m - 1 := by
    intro π
    rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
    · have : IsEmpty (Fin m) := ⟨fun i => by have := i.isLt; omega⟩
      simp [J, desCount, hm0]
    · have h_union : J π ∪ Finset.univ.filter (fun i : Fin m =>
          ∃ h : i.val + 1 < m, ω (π ⟨i.val + 1, h⟩) < ω (π i)) =
          Finset.univ.filter (fun i : Fin m => i.val + 1 < m) := by
        ext i
        simp only [Finset.mem_union, J, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h
          rcases lt_trichotomy (ω (π i)) (ω (π ⟨i.val + 1, h⟩)) with hlt | heq | hgt
          · exact Or.inl ⟨h, hlt⟩
          · exfalso
            have := π.injective (ω.injective heq)
            simp [Fin.ext_iff] at this
          · exact Or.inr ⟨h, hgt⟩
      have h_disj : Disjoint (J π) (Finset.univ.filter (fun i : Fin m =>
          ∃ h : i.val + 1 < m, ω (π ⟨i.val + 1, h⟩) < ω (π i))) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
        exact lt_irrefl _ (lt_trans hi1.2 hi2.2)
      have h_card_lt : (Finset.univ.filter (fun i : Fin m => i.val + 1 < m)).card = m - 1 := by
        let e : ↥(Finset.univ.filter (fun i : Fin m => i.val + 1 < m)) ≃ Fin (m - 1) :=
          { toFun := fun i => ⟨i.1.val, by
              have hi := (Finset.mem_filter.mp i.2).2; omega⟩
            invFun := fun j => ⟨⟨j.val, by dsimp [m]; have := j.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [m]; have := j.isLt; omega⟩⟩
            left_inv := fun i => by ext; rfl
            right_inv := fun j => by ext; rfl }
        calc (Finset.univ.filter (fun i : Fin m => i.val + 1 < m)).card
            = Fintype.card ↥(Finset.univ.filter (fun i : Fin m => i.val + 1 < m)) :=
                (Fintype.card_coe _).symm
          _ = Fintype.card (Fin (m - 1)) := Fintype.card_congr e
          _ = m - 1 := Fintype.card_fin _
      rw [← h_card_lt, ← h_union, Finset.card_union_of_disjoint h_disj]
      rfl
  let Valid (π : Fin m ≃ P) := { g : Fin m → Fin n //
    Monotone g ∧ ∀ i ∈ J π, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ }
  have h_bij : Fintype.card { f : P → Fin n // StrictMono f } =
      Fintype.card (Σ π : { π : Fin m ≃ P // π ∈ linExts P }, Valid π.1) := by
    refine Fintype.card_congr
      { toFun := fun f =>
          let lt : P → P → Prop := fun x y => f.1 x < f.1 y ∨ (f.1 x = f.1 y ∧ ω y < ω x)
          have hsto : IsStrictTotalOrder P lt :=
            { irrefl := fun x h => by rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
              trans := fun x y z hxy hyz => by
                rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
                · exact Or.inl (lt_trans h1 h2)
                · exact Or.inl (e2 ▸ h1)
                · exact Or.inl (e1 ▸ h2)
                · exact Or.inr ⟨e1.trans e2, lt_trans h2 h1⟩
              trichotomous := fun x y hxy hyx => by
                rcases lt_trichotomy (f.1 x) (f.1 y) with h | h | h
                · exact absurd (Or.inl h) hxy
                · rcases lt_trichotomy (ω y) (ω x) with h' | h' | h'
                  · exact absurd (Or.inr ⟨h, h'⟩) hxy
                  · exact ω.injective h'.symm
                  · exact absurd (Or.inr ⟨h.symm, h'⟩) hyx
                · exact absurd (Or.inl h) hyx }
          let π_pair := sortEquiv lt
          let π := π_pair.1
          have hπ_ext : π ∈ linExts P := mem_linExts.mpr fun i j hij => by
            by_contra hji
            have hlt : j < i := lt_of_not_ge hji
            have h_lt := π_pair.2 j i hlt
            have h_lt_p : π i < π j := lt_of_le_of_ne hij (fun h => hlt.ne (π.injective h.symm))
            have hf_lt : f.1 (π i) < f.1 (π j) := f.2 h_lt_p
            rcases h_lt with h1 | ⟨h1, _⟩
            · exact lt_irrefl _ (lt_trans hf_lt h1)
            · exact absurd h1 hf_lt.ne.symm
          let g : Fin m → Fin n := f.1 ∘ π
          have hg_mono : Monotone g := fun i j hij => by
            rcases eq_or_lt_of_le hij with rfl | hlt
            · exact le_rfl
            · rcases π_pair.2 i j hlt with h1 | ⟨h1, _⟩
              · exact h1.le
              · exact h1.le
          have hg_jump : ∀ i ∈ J π, ∀ h : i.val + 1 < m, g i < g ⟨i.val + 1, h⟩ := by
            intro i hi h
            have hi' : ω (π i) < ω (π ⟨i.val + 1, h⟩) := by
              simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              exact hi.2
            have hlt : i < ⟨i.val + 1, h⟩ := by simp [Fin.lt_def]
            rcases π_pair.2 i ⟨i.val + 1, h⟩ hlt with h1 | ⟨_, h1⟩
            · exact h1
            · exact absurd (lt_trans h1 hi') (lt_irrefl _)
          ⟨⟨π, hπ_ext⟩, ⟨g, hg_mono, hg_jump⟩⟩
        invFun := fun ⟨π, g⟩ =>
          ⟨g.1 ∘ π.1.symm, fun x y hxy => by
            have hij : π.1.symm x < π.1.symm y := by
              have hle : π.1.symm x ≤ π.1.symm y := (mem_linExts.mp π.2) _ _ (by simpa using hxy.le)
              exact lt_of_le_of_ne hle (fun h => hxy.ne (π.1.symm.injective h))
            have h_lt : g.1 (π.1.symm x) < g.1 (π.1.symm y) := by
              by_contra hge
              have heq : g.1 (π.1.symm x) = g.1 (π.1.symm y) :=
                le_antisymm (g.2.1 hij.le) (not_lt.mp hge)
              have h_ω : ∀ d : ℕ, (hd : (π.1.symm x).val + d < m) → d ≥ 1 →
                  g.1 (π.1.symm x) = g.1 ⟨(π.1.symm x).val + d, hd⟩ →
                  ω (π.1 ⟨(π.1.symm x).val + d, hd⟩) < ω x := by
                intro d
                induction d with
                | zero => intro _ h0; omega
                | succ d ihd =>
                  intro hd _ h_eq_d
                  have h_mid_le : g.1 (π.1.symm x) ≤ g.1 ⟨(π.1.symm x).val + d, by omega⟩ :=
                    g.2.1 (by simp [Fin.le_def])
                  have h_mid_le2 : g.1 ⟨(π.1.symm x).val + d, by omega⟩ ≤
                      g.1 ⟨(π.1.symm x).val + d + 1, hd⟩ := g.2.1 (by simp [Fin.le_def])
                  have h_eq1 : g.1 (π.1.symm x) = g.1 ⟨(π.1.symm x).val + d, by omega⟩ :=
                    le_antisymm h_mid_le (h_eq_d ▸ h_mid_le2)
                  have h_eq2 : g.1 ⟨(π.1.symm x).val + d, by omega⟩ =
                      g.1 ⟨(π.1.symm x).val + d + 1, hd⟩ :=
                    le_antisymm h_mid_le2 (h_eq_d ▸ h_mid_le)
                  have h_step : ω (π.1 ⟨(π.1.symm x).val + d + 1, hd⟩) <
                      ω (π.1 ⟨(π.1.symm x).val + d, by omega⟩) := by
                    by_contra hleω
                    have hne : ω (π.1 ⟨(π.1.symm x).val + d, by omega⟩) ≠
                        ω (π.1 ⟨(π.1.symm x).val + d + 1, hd⟩) := by
                      intro heqω
                      have := π.1.injective (ω.injective heqω)
                      simp [Fin.ext_iff] at this
                    have hltω : ω (π.1 ⟨(π.1.symm x).val + d, by omega⟩) <
                        ω (π.1 ⟨(π.1.symm x).val + d + 1, hd⟩) :=
                      lt_of_le_of_ne (not_lt.mp hleω) hne
                    have hmem : (⟨(π.1.symm x).val + d, by omega⟩ : Fin m) ∈ J π.1 := by
                      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
                      exact ⟨hd, hltω⟩
                    exact absurd h_eq2 (ne_of_lt (g.2.2 ⟨(π.1.symm x).val + d, by omega⟩ hmem hd))
                  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
                  · simpa using h_step
                  · exact lt_trans h_step (ihd (by omega) hd_pos h_eq1)
              have hij' : (π.1.symm x).val < (π.1.symm y).val := hij
              have hy_lt := (π.1.symm y).isLt
              have h_d := h_ω ((π.1.symm y).val - (π.1.symm x).val) (by omega) (by omega)
              have hy_eq : (⟨(π.1.symm x).val + ((π.1.symm y).val - (π.1.symm x).val), by omega⟩ : Fin m) =
                  π.1.symm y := by ext; dsimp; omega
              simp only [hy_eq] at h_d
              have h_lt' : ω y < ω x := by simpa using h_d heq
              exact not_lt_of_ge (hω hxy.le) h_lt'
            exact h_lt⟩
        left_inv := fun f => by ext x; simp [Function.comp]
        right_inv := fun ⟨⟨π, hπ⟩, ⟨g, hg_mono, hg_jump⟩⟩ => by
          let f : P → Fin n := g ∘ π.symm
          let lt : P → P → Prop := fun x y => f x < f y ∨ (f x = f y ∧ ω y < ω x)
          have hsto : IsStrictTotalOrder P lt :=
            { irrefl := fun x h => by rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h
              trans := fun x y z hxy hyz => by
                rcases hxy with h1 | ⟨e1, h1⟩ <;> rcases hyz with h2 | ⟨e2, h2⟩
                · exact Or.inl (lt_trans h1 h2)
                · exact Or.inl (e2 ▸ h1)
                · exact Or.inl (e1 ▸ h2)
                · exact Or.inr ⟨e1.trans e2, lt_trans h2 h1⟩
              trichotomous := fun x y hxy hyx => by
                rcases lt_trichotomy (f x) (f y) with h | h | h
                · exact absurd (Or.inl h) hxy
                · rcases lt_trichotomy (ω y) (ω x) with h' | h' | h'
                  · exact absurd (Or.inr ⟨h, h'⟩) hxy
                  · exact ω.injective h'.symm
                  · exact absurd (Or.inr ⟨h.symm, h'⟩) hyx
                · exact absurd (Or.inl h) hyx }
          let π_pair := sortEquiv lt
          have hπ_eq : π_pair.1 = π := by
            have h_mono : ∀ i j : Fin m, i < j → lt (π i) (π j) := by
              intro i j hij
              have hle : g i ≤ g j := hg_mono hij.le
              rcases lt_or_eq_of_le hle with hlt | heq
              · exact Or.inl (by simpa [f] using hlt)
              · refine Or.inr ⟨by simpa [f] using heq, ?_⟩
                have h_ω : ∀ d : ℕ, (hd : i.val + d < m) → d ≥ 1 →
                    g i = g ⟨i.val + d, hd⟩ → ω (π ⟨i.val + d, hd⟩) < ω (π i) := by
                  intro d
                  induction d with
                  | zero => intro _ h0; omega
                  | succ d ihd =>
                    intro hd _ h_eq_d
                    have h_mid_le : g i ≤ g ⟨i.val + d, by omega⟩ :=
                      hg_mono (Fin.le_def.mpr (by simp))
                    have h_mid_le2 : g ⟨i.val + d, by omega⟩ ≤ g ⟨i.val + d + 1, hd⟩ :=
                      hg_mono (Fin.le_def.mpr (by simp))
                    have h_eq1 : g i = g ⟨i.val + d, by omega⟩ := le_antisymm h_mid_le (h_eq_d ▸ h_mid_le2)
                    have h_eq2 : g ⟨i.val + d, by omega⟩ = g ⟨i.val + d + 1, hd⟩ :=
                      le_antisymm h_mid_le2 (h_eq_d ▸ h_mid_le)
                    have h_step : ω (π ⟨i.val + d + 1, hd⟩) < ω (π ⟨i.val + d, by omega⟩) := by
                      by_contra hleω
                      have hne : ω (π ⟨i.val + d, by omega⟩) ≠ ω (π ⟨i.val + d + 1, hd⟩) := by
                        intro heqω
                        have := π.injective (ω.injective heqω)
                        simp [Fin.ext_iff] at this
                      have hltω : ω (π ⟨i.val + d, by omega⟩) < ω (π ⟨i.val + d + 1, hd⟩) :=
                        lt_of_le_of_ne (not_lt.mp hleω) hne
                      have hmem : (⟨i.val + d, by omega⟩ : Fin m) ∈ J π := by
                        simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]
                        exact ⟨hd, hltω⟩
                      exact absurd h_eq2 (ne_of_lt (hg_jump ⟨i.val + d, by omega⟩ hmem hd))
                    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
                    · simpa using h_step
                    · exact lt_trans h_step (ihd (by omega) hd_pos h_eq1)
                have hj_lt := j.isLt
                have hij' : i.val < j.val := hij
                have h_d := h_ω (j.val - i.val) (by omega) (by omega)
                have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := by
                  ext; dsimp; omega
                simp only [hj_eq] at h_d
                exact h_d heq
            have h_bij_eq : ∀ i : Fin m, π_pair.1 i = π i := by
              intro i
              by_contra hne
              have h_set : ∀ k : ℕ, (hk : k < m) → π_pair.1 ⟨k, hk⟩ = π ⟨k, hk⟩ := by
                intro k
                induction k using Nat.strong_induction_on with
                | ind k ihk =>
                  intro hk
                  by_contra hnek
                  have h_tri : lt (π_pair.1 ⟨k, hk⟩) (π ⟨k, hk⟩) ∨
                      π_pair.1 ⟨k, hk⟩ = π ⟨k, hk⟩ ∨ lt (π ⟨k, hk⟩) (π_pair.1 ⟨k, hk⟩) := by
                    by_cases h1 : lt (π_pair.1 ⟨k, hk⟩) (π ⟨k, hk⟩)
                    · exact Or.inl h1
                    · by_cases h2 : lt (π ⟨k, hk⟩) (π_pair.1 ⟨k, hk⟩)
                      · exact Or.inr (Or.inr h2)
                      · exact Or.inr (Or.inl (hsto.trichotomous _ _ h1 h2))
                  rcases h_tri with hlt | heq | hgt
                  · obtain ⟨j, hj⟩ := π.surjective (π_pair.1 ⟨k, hk⟩)
                    have hj_lt : j.val < k := by
                      by_contra hj_ge
                      rcases eq_or_lt_of_le (not_lt.mp hj_ge) with hjk | hkj
                      · exact hnek (hj.symm.trans (congrArg π (Fin.ext hjk.symm)))
                      · have := h_mono ⟨k, hk⟩ j (Fin.lt_def.mpr hkj)
                        rw [hj] at this
                        exact hsto.irrefl _ (hsto.trans _ _ _ hlt this)
                    have h_ih := ihk j.val hj_lt (by omega)
                    have h_inj : π_pair.1 ⟨k, hk⟩ = π_pair.1 ⟨j.val, by omega⟩ := by
                      rw [h_ih]; exact hj.symm
                    have := π_pair.1.injective h_inj
                    simp [Fin.ext_iff] at this
                    omega
                  · exact hnek heq
                  · obtain ⟨j, hj⟩ := π_pair.1.surjective (π ⟨k, hk⟩)
                    have hj_lt : j.val < k := by
                      by_contra hj_ge
                      rcases eq_or_lt_of_le (not_lt.mp hj_ge) with hjk | hkj
                      · exact hnek ((congrArg π_pair.1 (Fin.ext hjk)).trans hj)
                      · have := π_pair.2 ⟨k, hk⟩ j (Fin.lt_def.mpr hkj)
                        rw [hj] at this
                        exact hsto.irrefl _ (hsto.trans _ _ _ hgt this)
                    have h_ih := ihk j.val hj_lt (by omega)
                    have h_inj : π ⟨k, hk⟩ = π ⟨j.val, by omega⟩ := by
                      rw [← h_ih]; exact hj.symm
                    have := π.injective h_inj
                    simp [Fin.ext_iff] at this
                    omega
              exact hne (h_set i.val i.isLt)
            exact Equiv.ext h_bij_eq
          have h_heq : ∀ (π₁ π₂ : Fin m ≃ P) (h : π₁ = π₂) (g₁ : Valid π₁) (g₂ : Valid π₂),
              (∀ i, g₁.1 i = g₂.1 i) → HEq g₁ g₂ := by
            rintro π₁ _ rfl ⟨g₁, _⟩ ⟨g₂, _⟩ hg
            exact heq_of_eq (Subtype.ext (funext hg))
          refine Sigma.ext (Subtype.ext hπ_eq) (h_heq _ _ hπ_eq _ _ (fun i => ?_))
          change g (π.symm (π_pair.1 i)) = g i
          rw [hπ_eq, Equiv.symm_apply_apply] }
  rw [strictOrderCount, h_bij, Fintype.card_sigma, ← Finset.sum_attach (linExts P)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [card_monotone_with_jumps m n (J π.1) (fun i hi => by
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi.1)]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · dsimp [m] at hm0
    simp [m, hm0]
  · congr 1
    have hcard := hJ_card π.1
    dsimp [m] at hcard hm_pos
    omega

/-- The falling-factorial binomial polynomial `(X + c) * (X + c - 1) * ... * (X + c - (m - 1)) / m!`. -/
noncomputable def fallingChoosePoly (m : ℕ) (c : ℤ) : Polynomial ℚ :=
  C ((m.factorial : ℚ)⁻¹) * ∏ j ∈ Finset.range m, (X + C ((c - j : ℤ) : ℚ))

private lemma fallingChoosePoly_eval_nat (m : ℕ) (c : ℤ) (n : ℕ) (hc : 0 ≤ (n : ℤ) + c) :
    (fallingChoosePoly m c).eval (n : ℚ) = (((n : ℤ) + c).toNat.choose m : ℚ) := by
  unfold fallingChoosePoly
  simp only [eval_mul, eval_C, Polynomial.eval_prod, eval_add, eval_X]
  let k := ((n : ℤ) + c).toNat
  have hk : (k : ℤ) = (n : ℤ) + c := Int.toNat_of_nonneg hc
  have h_prod : (∏ j ∈ Finset.range m, ((n : ℚ) + ((c - j : ℤ) : ℚ))) =
      ∏ j ∈ Finset.range m, ((k : ℚ) - (j : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    have : ((c - j : ℤ) : ℚ) = (c : ℚ) - (j : ℚ) := by push_cast; ring
    rw [this]
    have hkq : (k : ℚ) = (n : ℚ) + (c : ℚ) := by exact_mod_cast hk
    linarith
  rw [h_prod]
  by_cases hkm : k < m
  · have h_zero : ∏ j ∈ Finset.range m, ((k : ℚ) - (j : ℚ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.mpr hkm) (sub_self _)
    rw [h_zero, mul_zero, Nat.choose_eq_zero_of_lt hkm, Nat.cast_zero]
  · have hmk : m ≤ k := not_lt.mp hkm
    have h_desc : (∏ j ∈ Finset.range m, ((k : ℚ) - (j : ℚ))) = (Nat.descFactorial k m : ℚ) := by
      clear hk hc h_prod hkm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih (by omega), Nat.descFactorial_succ, Nat.cast_mul,
          Nat.cast_sub (by omega : m ≤ k)]
        ring
    rw [h_desc, Nat.descFactorial_eq_factorial_mul_choose k m]
    have hm_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    push_cast
    field_simp
    rfl

private lemma fallingChoosePoly_natDegree (m : ℕ) (c : ℤ) :
    (fallingChoosePoly m c).natDegree = m := by
  unfold fallingChoosePoly
  have hm_ne : (m.factorial : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hmonic : (∏ j ∈ Finset.range m, (X + C ((c - j : ℤ) : ℚ))).Monic :=
    monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _)
  rw [natDegree_C_mul hm_ne, natDegree_prod_of_monic _ _ (fun j _ => monic_X_add_C _)]
  simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

private lemma fallingChoosePoly_leadingCoeff (m : ℕ) (c : ℤ) :
    (fallingChoosePoly m c).leadingCoeff = (m.factorial : ℚ)⁻¹ := by
  unfold fallingChoosePoly
  have hmonic : (∏ j ∈ Finset.range m, (X + C ((c - j : ℤ) : ℚ))).Monic :=
    monic_prod_of_monic _ _ (fun j _ => monic_X_add_C _)
  rw [leadingCoeff_mul, leadingCoeff_C, hmonic.leadingCoeff, mul_one]

/-- The weak order polynomial `Ω_P` of a finite poset `P`. -/
noncomputable def weakOrderPoly (P : Type*) [Fintype P] [PartialOrder P] : Polynomial ℚ :=
  let ω := Classical.choose (exists_linearExtension P)
  ∑ π ∈ linExts P, fallingChoosePoly (Fintype.card P) ((Fintype.card P : ℤ) - 1 - desCount ω π)

/-- The strict order polynomial `Ω̄_P` of a finite poset `P`. -/
noncomputable def strictOrderPoly (P : Type*) [Fintype P] [PartialOrder P] : Polynomial ℚ :=
  let ω := Classical.choose (exists_linearExtension P)
  ∑ π ∈ linExts P, fallingChoosePoly (Fintype.card P) (desCount ω π)

/-- `weakOrderPoly P` evaluates at `n : ℕ` to `weakOrderCount P n`. -/
theorem weakOrderPoly_eval (P : Type*) [Fintype P] [PartialOrder P] (n : ℕ) :
    (weakOrderPoly P).eval (n : ℚ) = weakOrderCount P n := by
  dsimp only [weakOrderPoly]
  set ω := Classical.choose (exists_linearExtension P)
  have hω : Monotone ω := Classical.choose_spec (exists_linearExtension P)
  rw [weakOrderCount_eq_sum ω hω n]
  change (Polynomial.evalRingHom (n : ℚ)) (∑ π ∈ linExts P, _) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom]
  push_cast
  refine Finset.sum_congr rfl fun π _ => ?_
  rcases Nat.eq_zero_or_pos (Fintype.card P) with hm0 | hm_pos
  · have hdes : desCount ω π = 0 := by
      unfold desCount
      have : IsEmpty (Fin (Fintype.card P)) := ⟨fun i => by have := i.isLt; omega⟩
      simp
    rw [hm0, hdes]
    unfold fallingChoosePoly
    simp
  · have hdes : desCount ω π < Fintype.card P := desCount_lt_card hm_pos ω π
    have hnonneg : 0 ≤ (n : ℤ) + ((Fintype.card P : ℤ) - 1 - desCount ω π) := by omega
    rw [fallingChoosePoly_eval_nat _ _ _ hnonneg]
    congr 2
    rw [← Int.ofNat_inj]
    simp only [Int.toNat_of_nonneg hnonneg]
    omega

/-- `strictOrderPoly P` evaluates at `n : ℕ` to `strictOrderCount P n`. -/
theorem strictOrderPoly_eval (P : Type*) [Fintype P] [PartialOrder P] (n : ℕ) :
    (strictOrderPoly P).eval (n : ℚ) = strictOrderCount P n := by
  dsimp only [strictOrderPoly]
  set ω := Classical.choose (exists_linearExtension P)
  have hω : Monotone ω := Classical.choose_spec (exists_linearExtension P)
  rw [strictOrderCount_eq_sum ω hω n]
  change (Polynomial.evalRingHom (n : ℚ)) (∑ π ∈ linExts P, _) = _
  rw [map_sum]
  simp only [Polynomial.coe_evalRingHom]
  push_cast
  refine Finset.sum_congr rfl fun π _ => ?_
  have hnonneg : 0 ≤ (n : ℤ) + (desCount ω π : ℤ) := by positivity
  rw [fallingChoosePoly_eval_nat _ _ _ hnonneg]
  congr 2

private lemma natDegree_sum_eq {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Polynomial ℚ) (d : ℕ)
    (hdeg : ∀ i ∈ s, (f i).natDegree = d)
    (hlc : ∀ i ∈ s, 0 < (f i).leadingCoeff) :
    (∑ i ∈ s, f i).natDegree = d := by
  have h_le : (∑ i ∈ s, f i).natDegree ≤ d := by
    refine natDegree_sum_le_of_forall_le s f (fun i hi => (hdeg i hi).le)
  have h_coeff : (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).leadingCoeff := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Polynomial.lcoeff_apply, ← hdeg i hi, Polynomial.leadingCoeff]
  have h_pos : 0 < (∑ i ∈ s, f i).coeff d := by
    rw [h_coeff]
    exact Finset.sum_pos hlc hs
  exact le_antisymm h_le (le_natDegree_of_ne_zero h_pos.ne')

/-- The degree of `weakOrderPoly P` is `Fintype.card P`. -/
theorem weakOrderPoly_natDegree (P : Type*) [Fintype P] [PartialOrder P] :
    Polynomial.natDegree (weakOrderPoly P) = Fintype.card P := by
  let ω := Classical.choose (exists_linearExtension P)
  have hω : Monotone ω := Classical.choose_spec (exists_linearExtension P)
  refine natDegree_sum_eq (linExts P) (linExts_nonempty ω hω) _ (Fintype.card P)
    (fun _ _ => fallingChoosePoly_natDegree _ _) (fun _ _ => ?_)
  rw [fallingChoosePoly_leadingCoeff]
  positivity

/-- The degree of `strictOrderPoly P` is `Fintype.card P`. -/
theorem strictOrderPoly_natDegree (P : Type*) [Fintype P] [PartialOrder P] :
    Polynomial.natDegree (strictOrderPoly P) = Fintype.card P := by
  let ω := Classical.choose (exists_linearExtension P)
  have hω : Monotone ω := Classical.choose_spec (exists_linearExtension P)
  refine natDegree_sum_eq (linExts P) (linExts_nonempty ω hω) _ (Fintype.card P)
    (fun _ _ => fallingChoosePoly_natDegree _ _) (fun _ _ => ?_)
  rw [fallingChoosePoly_leadingCoeff]
  positivity

/-- **Stanley's Reciprocity Theorem** (polynomial identity):
`Ω̄_P(X) = (-1)^|P| * Ω_P(-X)`. -/
theorem stanley_reciprocity (P : Type*) [Fintype P] [PartialOrder P] :
    strictOrderPoly P = (-1 : ℚ) ^ (Fintype.card P) • (weakOrderPoly P).comp (-X) := by
  dsimp only [strictOrderPoly, weakOrderPoly]
  set ω := Classical.choose (exists_linearExtension P)
  rw [Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  unfold fallingChoosePoly
  rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp]
  have h_prod : (∏ j ∈ Finset.range (Fintype.card P),
      (X + C (((Fintype.card P : ℤ) - 1 - desCount ω π - j : ℤ) : ℚ)).comp (-X)) =
      (-1 : ℚ) ^ (Fintype.card P) •
      ∏ k ∈ Finset.range (Fintype.card P), (X + C (((desCount ω π : ℤ) - k : ℤ) : ℚ)) := by
    have h_each : ∀ j ∈ Finset.range (Fintype.card P),
        (X + C (((Fintype.card P : ℤ) - 1 - desCount ω π - j : ℤ) : ℚ)).comp (-X) =
        (-1 : ℚ) • (X + C (((desCount ω π : ℤ) - (Fintype.card P - 1 - j : ℕ) : ℤ) : ℚ)) := by
      intro j hj
      have hj_lt : j < Fintype.card P := Finset.mem_range.mp hj
      simp only [Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp, smul_add,
        neg_smul, one_smul]
      congr 1
      conv_rhs => rw [← C_neg]
      congr 1
      have hcast : ((Fintype.card P - 1 - j : ℕ) : ℤ) = (Fintype.card P : ℤ) - 1 - j := by omega
      push_cast [hcast]
      ring
    rw [Finset.prod_congr rfl h_each]
    have h_smul_prod : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℚ),
        (∏ j ∈ s, (-1 : ℚ) • f j) = (-1 : ℚ) ^ s.card • ∏ j ∈ s, f j := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, ih, Finset.card_insert_of_notMem ha, pow_succ',
          smul_mul_smul_comm, Finset.prod_insert ha]
    rw [h_smul_prod, Finset.card_range]
    congr 1
    rw [← Finset.prod_range_reflect (fun k => X + C (((desCount ω π : ℤ) - k : ℤ) : ℚ))
      (Fintype.card P)]
  rw [h_prod, mul_smul_comm, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- **Stanley's Reciprocity Theorem** (evaluation at any `x : ℚ`):
`Ω̄_P(x) = (-1)^|P| * Ω_P(-x)`. -/
theorem stanley_reciprocity_eval (P : Type*) [Fintype P] [PartialOrder P] (x : ℚ) :
    (strictOrderPoly P).eval x = (-1 : ℚ) ^ (Fintype.card P) * (weakOrderPoly P).eval (-x) := by
  rw [stanley_reciprocity P, Polynomial.eval_smul, smul_eq_mul, eval_comp, eval_neg, eval_X]

/-- **Stanley's Reciprocity Theorem** at nonnegative integers `n : ℕ`:
`strictOrderCount P n = (-1)^|P| * Ω_P(-n)`. -/
theorem stanley_reciprocity_nat (P : Type*) [Fintype P] [PartialOrder P] (n : ℕ) :
    (strictOrderCount P n : ℚ) =
      (-1 : ℚ) ^ (Fintype.card P) * (weakOrderPoly P).eval (-(n : ℚ)) := by
  rw [← strictOrderPoly_eval, stanley_reciprocity_eval]

end StanleyReciprocity
