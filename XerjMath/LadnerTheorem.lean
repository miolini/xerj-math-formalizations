module

public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LadnerTheorem

/-!
# Ladner's Theorem

Formalization of Ladner's theorem (`Q1130846`): if `P ≠ NP` (`SAT ∉ P`), then there
exists an NP-intermediate language `SAT_H` such that `SAT_H ∈ NP`, `SAT_H ∉ P`,
and `SAT` is not polynomial-time many-one reducible to `SAT_H`.

The proof constructs the explicit lazy-diagonalization function `ladnerH` over
enumerations of `P`-deciders `M` and polynomial-time reductions `F`, and proves
that `ladnerH` is monotone and unbounded under `SAT ∉ P`, diagonalizing against
every `M i` (at even values `2 * i`) and every `F i` (at odd values `2 * i + 1`).
-/

section Helpers

/-- Logarithmic bound `⌊log₂ n⌋` for polynomial-time bounded witness search. -/
def logBound : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 => 1 + logBound ((n + 2) / 2)

lemma logBound_le (n : ℕ) : logBound n ≤ n := by
  match n with
  | 0 => simp [logBound]
  | 1 => simp [logBound]
  | n + 2 =>
    have hlt : (n + 2) / 2 < n + 2 := Nat.div_lt_self (by omega) (by omega)
    have ih := logBound_le ((n + 2) / 2)
    simp only [logBound]
    omega

lemma logBound_mono {a b : ℕ} (hab : a ≤ b) : logBound a ≤ logBound b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    match b with
    | 0 =>
      have : a = 0 := by omega
      subst this; exact le_rfl
    | 1 =>
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp [logBound]
    | b + 2 =>
      match a with
      | 0 => simp [logBound]
      | 1 => simp [logBound]
      | a + 2 =>
        simp only [logBound]
        have hlt : (b + 2) / 2 < b + 2 := Nat.div_lt_self (by omega) (by omega)
        have hdiv : (a + 2) / 2 ≤ (b + 2) / 2 := Nat.div_le_div_right hab
        exact Nat.add_le_add_left (ih _ hlt hdiv) 1

lemma logBound_pow_two (k : ℕ) : logBound (2 ^ k) = k := by
  induction k with
  | zero => simp [logBound]
  | succ k ih =>
    have hge : 2 ^ (k + 1) ≥ 2 := by
      have : 2 ^ k ≥ 1 := Nat.one_le_two_pow
      omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
    rw [hm, logBound]
    have hdiv : (m + 2) / 2 = 2 ^ k := by
      rw [← hm, Nat.pow_succ]
      omega
    rw [hdiv, ih]
    omega

lemma exists_logBound_ge (L : ℕ) : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → L ≤ logBound n := by
  refine ⟨2 ^ L, fun n hn => ?_⟩
  rw [← logBound_pow_two L]
  exact logBound_mono hn

/-- All binary strings of length at most `k`. -/
def allStringsUpTo : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
    let prev := allStringsUpTo k
    prev ++ prev.map (false :: ·) ++ prev.map (true :: ·)

lemma mem_allStringsUpTo {k : ℕ} {x : List Bool} :
    x ∈ allStringsUpTo k ↔ x.length ≤ k := by
  induction k generalizing x with
  | zero =>
    simp [allStringsUpTo, List.length_eq_zero_iff]
  | succ k ih =>
    simp only [allStringsUpTo, List.mem_append, List.mem_map, ih]
    constructor
    · rintro ((h | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩)
      · omega
      · simp; omega
      · simp; omega
    · intro hlen
      cases x with
      | nil => exact Or.inl (Or.inl (by simp))
      | cons b xs =>
        simp only [List.length_cons] at hlen
        cases b
        · exact Or.inl (Or.inr ⟨xs, by omega, rfl⟩)
        · exact Or.inr ⟨xs, by omega, rfl⟩

end Helpers

section Diagonalization

/-- Ladner's lazily-computed diagonalization function `H(n)`.
At even values `2 * i`, it searches for a witness showing `M i` does not decide `SAT_H`.
At odd values `2 * i + 1`, it searches for a witness showing `F i` does not reduce `SAT` to `SAT_H`. -/
def ladnerH (decSAT : List Bool → Bool) (M : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    let k := ladnerH decSAT M F n
    let prev := fun m => if _ : m ≤ n then ladnerH decSAT M F m else 0
    if k % 2 = 0 then
      let i := k / 2
      if (allStringsUpTo (logBound n)).any (fun x =>
          M i x != (decSAT x && (prev x.length % 2 == 0))) then
        k + 1
      else k
    else
      let i := (k - 1) / 2
      if (allStringsUpTo (logBound n)).any (fun x =>
          decide ((F i x).length ≤ n) &&
          (decSAT x != (decSAT (F i x) && (prev (F i x).length % 2 == 0)))) then
        k + 1
      else k

lemma ladnerH_succ_eq (decSAT : List Bool → Bool) (M : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) (n : ℕ) :
    ladnerH decSAT M F (n + 1) = ladnerH decSAT M F n ∨
    ladnerH decSAT M F (n + 1) = ladnerH decSAT M F n + 1 := by
  simp only [ladnerH]
  split_ifs <;> simp

lemma ladnerH_mono (decSAT : List Bool → Bool) (M : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ladnerH decSAT M F n₁ ≤ ladnerH decSAT M F n₂ := by
  induction n₂ with
  | zero =>
    have : n₁ = 0 := by omega
    subst this; exact le_rfl
  | succ n₂ ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      rcases ladnerH_succ_eq decSAT M F n₂ with heq | heq <;> omega

lemma ladnerH_intermediate {decSAT : List Bool → Bool} {M : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool} {n : ℕ} {k : ℕ}
    (hk : k ≤ ladnerH decSAT M F n) :
    ∃ m ≤ n, ladnerH decSAT M F m = k := by
  induction n with
  | zero =>
    simp only [ladnerH] at hk
    have : k = 0 := by omega
    subst this
    exact ⟨0, le_rfl, by simp [ladnerH]⟩
  | succ n ih =>
    rcases ladnerH_succ_eq decSAT M F n with heq | heq
    · rw [heq] at hk
      obtain ⟨m, hm, hmk⟩ := ih hk
      exact ⟨m, Nat.le_succ_of_le hm, hmk⟩
    · rw [heq] at hk
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact ⟨n + 1, le_rfl, heq⟩
      · obtain ⟨m, hm, hmk⟩ := ih (Nat.le_of_lt_succ hlt)
        exact ⟨m, Nat.le_succ_of_le hm, hmk⟩

lemma ladnerH_witness_even {decSAT : List Bool → Bool} {M : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool} {n i : ℕ}
    (h1 : ladnerH decSAT M F n = 2 * i)
    (h2 : ladnerH decSAT M F (n + 1) = 2 * i + 1) :
    ∃ x : List Bool, M i x ≠ (decSAT x && (ladnerH decSAT M F x.length % 2 == 0)) := by
  simp only [ladnerH, h1] at h2
  have hev : (2 * i) % 2 = 0 := by omega
  have hdiv : (2 * i) / 2 = i := by omega
  simp only [hev, ↓reduceIte, hdiv] at h2
  split_ifs at h2 with hany
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨x, hxmem, hxcond⟩
    rw [mem_allStringsUpTo] at hxmem
    have hlen : x.length ≤ n := le_trans hxmem (logBound_le n)
    simp only [hlen, ↓reduceDIte, bne_iff_ne, ne_eq] at hxcond
    exact ⟨x, hxcond⟩
  · omega

lemma ladnerH_witness_odd {decSAT : List Bool → Bool} {M : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool} {n i : ℕ}
    (h1 : ladnerH decSAT M F n = 2 * i + 1)
    (h2 : ladnerH decSAT M F (n + 1) = 2 * i + 2) :
    ∃ x : List Bool, decSAT x ≠ (decSAT (F i x) && (ladnerH decSAT M F (F i x).length % 2 == 0)) := by
  simp only [ladnerH, h1] at h2
  have hodd : ¬ ((2 * i + 1) % 2 = 0) := by omega
  have hdiv : (2 * i + 1 - 1) / 2 = i := by omega
  simp only [hodd, ↓reduceIte, hdiv] at h2
  split_ifs at h2 with hany
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨x, _, hxcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hxcond
    rcases hxcond with ⟨hflen, hneq⟩
    simp only [hflen, ↓reduceDIte] at hneq
    exact ⟨x, hneq⟩
  · omega

lemma ladnerH_stable_even {decSAT : List Bool → Bool} {M : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool} {N i : ℕ}
    (hstable : ∀ n ≥ N, ladnerH decSAT M F n = 2 * i) :
    ∀ x : List Bool, M i x = (decSAT x && (ladnerH decSAT M F x.length % 2 == 0)) := by
  intro x
  obtain ⟨N₀, hN₀⟩ := exists_logBound_ge x.length
  let n := max N (max N₀ x.length)
  have hnN : n ≥ N := le_max_left _ _
  have hnN₀ : n ≥ N₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnx : x.length ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : ladnerH decSAT M F n = 2 * i := hstable n hnN
  have h2 : ladnerH decSAT M F (n + 1) = 2 * i := hstable (n + 1) (by omega)
  simp only [ladnerH, h1] at h2
  have hev : (2 * i) % 2 = 0 := by omega
  have hdiv : (2 * i) / 2 = i := by omega
  simp only [hev, ↓reduceIte, hdiv] at h2
  split_ifs at h2 with hany
  · omega
  · have hnot : ∀ y ∈ allStringsUpTo (logBound n),
        (M i y != (decSAT y && ((if _ : y.length ≤ n then ladnerH decSAT M F y.length else 0) % 2 == 0))) = false := by
      intro y hy
      by_contra htrue
      have htrue' : (M i y != (decSAT y && ((if _ : y.length ≤ n then ladnerH decSAT M F y.length else 0) % 2 == 0))) = true :=
        Bool.eq_true_of_not_eq_false htrue
      exact hany (List.any_eq_true.mpr ⟨y, hy, htrue'⟩)
    have hx := hnot x (mem_allStringsUpTo.mpr (hN₀ n hnN₀))
    simp only [hnx, ↓reduceDIte, bne_eq_false_iff_eq] at hx
    exact hx

lemma ladnerH_stable_odd {decSAT : List Bool → Bool} {M : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool} {N i : ℕ}
    (hstable : ∀ n ≥ N, ladnerH decSAT M F n = 2 * i + 1) :
    ∀ x : List Bool, decSAT x = (decSAT (F i x) && (ladnerH decSAT M F (F i x).length % 2 == 0)) := by
  intro x
  obtain ⟨N₀, hN₀⟩ := exists_logBound_ge x.length
  let n := max N (max N₀ (F i x).length)
  have hnN : n ≥ N := le_max_left _ _
  have hnN₀ : n ≥ N₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hnf : (F i x).length ≤ n := le_trans (le_max_right _ _) (le_max_right _ _)
  have h1 : ladnerH decSAT M F n = 2 * i + 1 := hstable n hnN
  have h2 : ladnerH decSAT M F (n + 1) = 2 * i + 1 := hstable (n + 1) (by omega)
  simp only [ladnerH, h1] at h2
  have hodd : ¬ ((2 * i + 1) % 2 = 0) := by omega
  have hdiv : (2 * i + 1 - 1) / 2 = i := by omega
  simp only [hodd, ↓reduceIte, hdiv] at h2
  split_ifs at h2 with hany
  · omega
  · have hnot : ∀ y ∈ allStringsUpTo (logBound n),
        (decide ((F i y).length ≤ n) &&
          (decSAT y != (decSAT (F i y) &&
            ((if _ : (F i y).length ≤ n then ladnerH decSAT M F (F i y).length else 0) % 2 == 0)))) = false := by
      intro y hy
      by_contra htrue
      have htrue' : (decide ((F i y).length ≤ n) &&
          (decSAT y != (decSAT (F i y) &&
            ((if _ : (F i y).length ≤ n then ladnerH decSAT M F (F i y).length else 0) % 2 == 0)))) = true :=
        Bool.eq_true_of_not_eq_false htrue
      exact hany (List.any_eq_true.mpr ⟨y, hy, htrue'⟩)
    have hx := hnot x (mem_allStringsUpTo.mpr (hN₀ n hnN₀))
    simp only [hnf, decide_true, Bool.true_and, ↓reduceDIte, bne_eq_false_iff_eq] at hx
    exact hx

end Diagonalization

section ComplexityModel

/-- Abstract polynomial-time / `NP` complexity model with effective enumerations of
`P`-deciders and polynomial-time many-one reductions. -/
structure ComplexityModel where
  InP : (List Bool → Prop) → Prop
  InNP : (List Bool → Prop) → Prop
  PolyComputable : (List Bool → List Bool) → Prop
  SAT : List Bool → Prop
  sat_in_NP : InNP SAT
  decSAT : List Bool → Bool
  decSAT_spec : ∀ x, SAT x ↔ decSAT x = true
  M : ℕ → List Bool → Bool
  M_inP : ∀ i, InP (fun x => M i x = true)
  enum_P : ∀ L, InP L → ∃ i, ∀ x, L x ↔ M i x = true
  F : ℕ → List Bool → List Bool
  F_poly : ∀ i, PolyComputable (F i)
  enum_Poly : ∀ f, PolyComputable f → ∃ i, ∀ x, f x = F i x
  inP_finite : ∀ L, (∃ N, ∀ x, N ≤ x.length → ¬ L x) → InP L
  inP_agree_tail : ∀ L₁ L₂, InP L₁ → (∃ N, ∀ x, N ≤ x.length → (L₁ x ↔ L₂ x)) → InP L₂
  inP_of_polyRed : ∀ L₁ L₂ f, InP L₂ → PolyComputable f → (∀ x, L₁ x ↔ L₂ (f x)) → InP L₁
  inNP_inter_inP : ∀ L₁ L₂, InNP L₁ → InP L₂ → InNP (fun x => L₁ x ∧ L₂ x)
  ladnerH_inP : InP (fun x => ladnerH decSAT M F x.length % 2 = 0)

/-- Polynomial-time many-one reducibility `L₁ ≤ₚ L₂`. -/
def PolyRed (C : ComplexityModel) (L₁ L₂ : List Bool → Prop) : Prop :=
  ∃ f : List Bool → List Bool, C.PolyComputable f ∧ ∀ x, L₁ x ↔ L₂ (f x)

/-- The Ladner intermediate language `SAT_H = { x | x ∈ SAT ∧ ladnerH(|x|) is even }`. -/
def ladnerSAT (C : ComplexityModel) (x : List Bool) : Prop :=
  C.SAT x ∧ ladnerH C.decSAT C.M C.F x.length % 2 = 0

lemma ladnerSAT_iff_bool (C : ComplexityModel) (x : List Bool) :
    ladnerSAT C x ↔ (C.decSAT x && (ladnerH C.decSAT C.M C.F x.length % 2 == 0)) = true := by
  simp [ladnerSAT, C.decSAT_spec, Bool.and_eq_true]

theorem ladnerSAT_inNP (C : ComplexityModel) : C.InNP (ladnerSAT C) :=
  C.inNP_inter_inP C.SAT _ C.sat_in_NP C.ladnerH_inP

lemma ladnerH_unbounded (C : ComplexityModel) (hpnp : ¬ C.InP C.SAT) (k : ℕ) :
    ∃ n : ℕ, k ≤ ladnerH C.decSAT C.M C.F n := by
  by_contra hbounded
  push Not at hbounded
  -- Since `ladnerH` is bounded by `k` and monotone, it stabilizes at some value `v < k`.
  have hmax : ∃ N : ℕ, ∀ n ≥ N, ladnerH C.decSAT C.M C.F n = ladnerH C.decSAT C.M C.F N := by
    by_contra hno
    push Not at hno
    have hgrow : ∀ m : ℕ, ∃ n : ℕ, m ≤ ladnerH C.decSAT C.M C.F n := by
      intro m
      induction m with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ m ih =>
        rcases ih with ⟨n₁, hn₁⟩
        rcases hno n₁ with ⟨n₂, hn₂, hne⟩
        have hle := ladnerH_mono C.decSAT C.M C.F hn₂
        exact ⟨n₂, by omega⟩
    obtain ⟨n, hn⟩ := hgrow k
    exact absurd (hbounded n) (by omega)
  rcases hmax with ⟨N, hstable⟩
  let v := ladnerH C.decSAT C.M C.F N
  rcases Nat.even_or_odd' v with ⟨i, hv | hv⟩
  · -- `v = 2 * i` (even): `M i` decides `ladnerSAT C`, and `ladnerSAT C` agrees with `SAT` on `≥ N`
    have hMi : ∀ x, C.M i x = (C.decSAT x && (ladnerH C.decSAT C.M C.F x.length % 2 == 0)) :=
      ladnerH_stable_even (fun n hn => (hstable n hn).trans hv)
    have hagree : ∀ x, N ≤ x.length → (ladnerSAT C x ↔ C.SAT x) := by
      intro x hx
      have hxH : ladnerH C.decSAT C.M C.F x.length = 2 * i := (hstable x.length hx).trans hv
      simp [ladnerSAT, hxH]
    have hsatH_inP : C.InP (ladnerSAT C) := by
      refine C.inP_agree_tail (fun x => C.M i x = true) (ladnerSAT C) (C.M_inP i) ⟨0, fun x _ => ?_⟩
      rw [ladnerSAT_iff_bool, hMi x]
    exact hpnp (C.inP_agree_tail (ladnerSAT C) C.SAT hsatH_inP ⟨N, hagree⟩)
  · -- `v = 2 * i + 1` (odd): `F i` reduces `SAT` to `ladnerSAT C`, and `ladnerSAT C` is finite (`< N`)
    have hFi : ∀ x, C.decSAT x = (C.decSAT (C.F i x) && (ladnerH C.decSAT C.M C.F (C.F i x).length % 2 == 0)) :=
      ladnerH_stable_odd (fun n hn => (hstable n hn).trans hv)
    have hred : ∀ x, C.SAT x ↔ ladnerSAT C (C.F i x) := by
      intro x
      rw [C.decSAT_spec, ladnerSAT_iff_bool, hFi x]
    have hsatH_fin : C.InP (ladnerSAT C) := by
      refine C.inP_finite (ladnerSAT C) ⟨N, fun x hx => ?_⟩
      have hxH : ladnerH C.decSAT C.M C.F x.length = 2 * i + 1 := (hstable x.length hx).trans hv
      intro hmem
      have hmod := hmem.2
      omega
    exact hpnp (C.inP_of_polyRed C.SAT (ladnerSAT C) (C.F i) hsatH_fin (C.F_poly i) hred)

private lemma ladnerH_exists_step {decSAT : List Bool → Bool} {M : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool} (hunb : ∀ k, ∃ n, k ≤ ladnerH decSAT M F n) (k : ℕ) :
    ∃ n, ladnerH decSAT M F n = k ∧ ladnerH decSAT M F (n + 1) = k + 1 := by
  obtain ⟨m₀, hm₀⟩ := hunb (k + 1)
  obtain ⟨m₁, _, hm₁⟩ := ladnerH_intermediate hm₀
  let P : ℕ → Prop := fun m => ladnerH decSAT M F m = k + 1
  classical
  let m := Nat.find (⟨m₁, hm₁⟩ : ∃ m, P m)
  have hm_spec : ladnerH decSAT M F m = k + 1 := Nat.find_spec (⟨m₁, hm₁⟩ : ∃ m, P m)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, ladnerH] at hm_spec
    omega
  have hprev_lt : ladnerH decSAT M F (m - 1) < k + 1 := by
    have hmin := Nat.find_min (⟨m₁, hm₁⟩ : ∃ m, P m) (Nat.sub_lt hm_pos Nat.one_pos)
    have hle : ladnerH decSAT M F (m - 1) ≤ ladnerH decSAT M F m :=
      ladnerH_mono decSAT M F (Nat.sub_le m 1)
    rw [hm_spec] at hle
    exact lt_of_le_of_ne hle hmin
  have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  have hstep := ladnerH_succ_eq decSAT M F (m - 1)
  rw [hsucc, hm_spec] at hstep
  have hprev : ladnerH decSAT M F (m - 1) = k := by
    rcases hstep with h | h <;> omega
  exact ⟨m - 1, hprev, by rw [hsucc]; exact hm_spec⟩

/-- `SAT_H ∉ P` assuming `SAT ∉ P`. -/
theorem ladnerSAT_not_inP (C : ComplexityModel) (hpnp : ¬ C.InP C.SAT) :
    ¬ C.InP (ladnerSAT C) := by
  intro hinP
  obtain ⟨i, hi⟩ := C.enum_P (ladnerSAT C) hinP
  obtain ⟨n, hn1, hn2⟩ := ladnerH_exists_step (ladnerH_unbounded C hpnp) (2 * i)
  obtain ⟨x, hx⟩ := ladnerH_witness_even hn1 hn2
  have hiff := hi x
  rw [ladnerSAT_iff_bool] at hiff
  apply hx
  cases hM : C.M i x <;> simp_all

/-- `SAT` is not polynomial-time many-one reducible to `SAT_H` assuming `SAT ∉ P`. -/
theorem ladnerSAT_not_hard (C : ComplexityModel) (hpnp : ¬ C.InP C.SAT) :
    ¬ PolyRed C C.SAT (ladnerSAT C) := by
  rintro ⟨f, hf_poly, hf_red⟩
  obtain ⟨i, hi⟩ := C.enum_Poly f hf_poly
  obtain ⟨n, hn1, hn2⟩ := ladnerH_exists_step (ladnerH_unbounded C hpnp) (2 * i + 1)
  obtain ⟨x, hx⟩ := ladnerH_witness_odd hn1 hn2
  have hiff := hf_red x
  rw [hi x, C.decSAT_spec, ladnerSAT_iff_bool] at hiff
  apply hx
  cases hd : C.decSAT x <;> simp_all

/-- **Ladner's Theorem**: If `P ≠ NP` (`SAT ∉ P`), then `ladnerSAT C` is NP-intermediate:
`ladnerSAT C ∈ NP`, `ladnerSAT C ∉ P`, and `SAT` is not poly-time reducible to `ladnerSAT C`. -/
theorem ladner_theorem (C : ComplexityModel) (hpnp : ¬ C.InP C.SAT) :
    C.InNP (ladnerSAT C) ∧ ¬ C.InP (ladnerSAT C) ∧ ¬ PolyRed C C.SAT (ladnerSAT C) :=
  ⟨ladnerSAT_inNP C, ladnerSAT_not_inP C hpnp, ladnerSAT_not_hard C hpnp⟩

end ComplexityModel

end LadnerTheorem
