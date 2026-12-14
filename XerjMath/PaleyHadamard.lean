module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace PaleyHadamard

open scoped Matrix

/-- A matrix `H : Matrix n n ℤ` is a Hadamard matrix if every entry is `1` or `-1`
and `H * Hᵀ = (Fintype.card n : ℤ) • 1`. -/
def IsHadamardMatrix {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧ H * Hᵀ = (Fintype.card n : ℤ) • (1 : Matrix n n ℤ)

/-- The Jacobsthal matrix over a finite field `F`, with `(a, b)` entry `quadraticChar F (a - b)`. -/
def jacobsthalMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Matrix F F ℤ :=
  Matrix.of fun a b => quadraticChar F (a - b)

section Jacobsthal

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma quadraticChar_sq_eq_one {x : F} (hx : x ≠ 0) :
    (quadraticChar F x) ^ 2 = 1 := by
  rcases quadraticChar_dichotomy (F := F) (a := x) hx with h | h
  · simp [h]
  · simp [h]

private lemma quadraticChar_inv_eq {x : F} (hx : x ≠ 0) :
    quadraticChar F x⁻¹ = quadraticChar F x := by
  have hmul : quadraticChar F x * quadraticChar F x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  rcases quadraticChar_dichotomy (F := F) (a := x) hx with h | h
  · rw [h, one_mul] at hmul; rw [h, hmul]
  · rw [h] at hmul; linarith

private lemma sum_quadraticChar_eq_zero (hF : ringChar F ≠ 2) :
    ∑ x : F, quadraticChar F x = 0 := by
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hF
  have hu_ne : u ≠ 0 := by
    intro h0
    subst h0
    exact hu ⟨0, by simp⟩
  have hχu : quadraticChar F u = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hu
  have hmul : quadraticChar F u * ∑ x : F, quadraticChar F x = ∑ x : F, quadraticChar F x := by
    rw [Finset.mul_sum]
    simp_rw [← map_mul]
    exact Equiv.sum_comp (Equiv.mulLeft₀ u hu_ne) (quadraticChar F)
  rw [hχu] at hmul
  linarith

private lemma sum_quadraticChar_sq :
    ∑ x : F, (quadraticChar F x) ^ 2 = (Fintype.card F : ℤ) - 1 := by
  have h0 : (quadraticChar F 0) ^ 2 = 0 := by simp
  calc ∑ x : F, (quadraticChar F x) ^ 2
      = (quadraticChar F 0) ^ 2 + ∑ x ∈ Finset.univ.erase (0 : F), (quadraticChar F x) ^ 2 :=
        (Finset.add_sum_erase Finset.univ (fun x => (quadraticChar F x) ^ 2) (Finset.mem_univ 0)).symm
    _ = 0 + ∑ x ∈ Finset.univ.erase (0 : F), (1 : ℤ) := by
        rw [h0]
        congr 1
        refine Finset.sum_congr rfl fun x hx =>
          quadraticChar_sq_eq_one (Finset.ne_of_mem_erase hx)
    _ = (Fintype.card F : ℤ) - 1 := by
        rw [zero_add, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos]
        simp

lemma jacobsthalMatrix_mul_one_right (hF : ringChar F ≠ 2) :
    jacobsthalMatrix F * Matrix.of (fun _ _ : F => (1 : ℤ)) = 0 := by
  ext a b
  simp only [Matrix.mul_apply, jacobsthalMatrix, Matrix.of_apply, mul_one, Matrix.zero_apply]
  exact Fintype.sum_equiv (Equiv.subLeft a) _ (quadraticChar F) (fun _ => rfl) |>.trans
    (sum_quadraticChar_eq_zero hF)

lemma jacobsthalMatrix_mul_one_left (hF : ringChar F ≠ 2) :
    Matrix.of (fun _ _ : F => (1 : ℤ)) * jacobsthalMatrix F = 0 := by
  ext a b
  simp only [Matrix.mul_apply, jacobsthalMatrix, Matrix.of_apply, one_mul, Matrix.zero_apply]
  exact Fintype.sum_equiv (Equiv.subRight b) _ (quadraticChar F) (fun _ => rfl) |>.trans
    (sum_quadraticChar_eq_zero hF)

lemma jacobsthalMatrix_transpose_of_mod_four_eq_three
    (hmod : Fintype.card F % 4 = 3) :
    (jacobsthalMatrix F)ᵀ = -jacobsthalMatrix F := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    have heven := FiniteField.even_card_of_char_two h2
    omega
  have hneg : quadraticChar F (-1) = -1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four]
    have hodd : Fintype.card F % 2 = 1 := by omega
    simp [hodd, hmod]
  ext a b
  simp only [Matrix.transpose_apply, jacobsthalMatrix, Matrix.of_apply, Matrix.neg_apply]
  have hsub : b - a = (-1 : F) * (a - b) := by ring
  rw [hsub, map_mul, hneg, neg_one_mul]

lemma jacobsthalMatrix_transpose_of_mod_four_eq_one
    (hmod : Fintype.card F % 4 = 1) :
    (jacobsthalMatrix F)ᵀ = jacobsthalMatrix F := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    have heven := FiniteField.even_card_of_char_two h2
    omega
  have hneg : quadraticChar F (-1) = 1 := by
    rw [quadraticChar_neg_one hF, ZMod.χ₄_nat_eq_if_mod_four]
    have hodd : Fintype.card F % 2 = 1 := by omega
    simp [hodd, hmod]
  ext a b
  simp only [Matrix.transpose_apply, jacobsthalMatrix, Matrix.of_apply]
  have hsub : b - a = (-1 : F) * (a - b) := by ring
  rw [hsub, map_mul, hneg, one_mul]

lemma jacobsthalMatrix_mul_transpose (hF : ringChar F ≠ 2) :
    jacobsthalMatrix F * (jacobsthalMatrix F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix F F ℤ) - Matrix.of (fun _ _ : F => (1 : ℤ)) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, jacobsthalMatrix, Matrix.of_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte, mul_one]
    have hsq : ∑ c : F, quadraticChar F (a - c) * quadraticChar F (a - c) =
        ∑ c : F, (quadraticChar F (a - c)) ^ 2 := by
      refine Finset.sum_congr rfl fun c _ => ?_; ring
    rw [hsq]
    exact (Fintype.sum_equiv (Equiv.subLeft a) _ (fun x => (quadraticChar F x) ^ 2)
      (fun _ => rfl)).trans sum_quadraticChar_sq
  · simp only [hab, ↓reduceIte, mul_zero, zero_sub]
    have hterm : ∀ c ∈ Finset.univ.erase b,
        quadraticChar F (a - c) * quadraticChar F (b - c) =
          quadraticChar F (1 + (a - b) * (b - c)⁻¹) := by
      intro c hc
      have hcb : b - c ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hc).symm
      have hdiv : 1 + (a - b) * (b - c)⁻¹ = (a - c) * (b - c)⁻¹ := by
        field_simp [hcb]
        ring
      rw [hdiv, map_mul, quadraticChar_inv_eq hcb]
    have hsplit : ∑ c : F, quadraticChar F (a - c) * quadraticChar F (b - c) =
        ∑ c ∈ Finset.univ.erase b, quadraticChar F (1 + (a - b) * (b - c)⁻¹) := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun c => quadraticChar F (a - c) * quadraticChar F (b - c)) (Finset.mem_univ b),
        sub_self, MulChar.map_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl hterm
    rw [hsplit]
    let f : F → F := fun c => 1 + (a - b) * (b - c)⁻¹
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    have hf_inj : ∀ c₁ ∈ Finset.univ.erase b, ∀ c₂ ∈ Finset.univ.erase b,
        f c₁ = f c₂ → c₁ = c₂ := by
      intro c₁ _ c₂ _ hfc
      dsimp only [f] at hfc
      have h1 : (a - b) * (b - c₁)⁻¹ = (a - b) * (b - c₂)⁻¹ := add_left_cancel hfc
      have h2 : (b - c₁)⁻¹ = (b - c₂)⁻¹ := mul_left_cancel₀ hab_ne h1
      have h3 : b - c₁ = b - c₂ := inv_injective h2
      exact sub_right_injective h3
    have hf_ne_one : ∀ c ∈ Finset.univ.erase b, f c ≠ 1 := by
      intro c hc hfc
      have hcb : b - c ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hc).symm
      dsimp only [f] at hfc
      have h0 : (a - b) * (b - c)⁻¹ = 0 := by linear_combination hfc
      rcases mul_eq_zero.mp h0 with h | h
      · exact hab_ne h
      · exact inv_ne_zero hcb h
    have hf_surj : ∀ y ∈ Finset.univ.erase (1 : F), ∃ c ∈ Finset.univ.erase b, f c = y := by
      intro y hy
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hy)
      refine ⟨b - (a - b) * (y - 1)⁻¹, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro heq
        have h0 : (a - b) * (y - 1)⁻¹ = 0 := by linear_combination -heq
        rcases mul_eq_zero.mp h0 with h | h
        · exact hab_ne h
        · exact inv_ne_zero hy1 h
      · dsimp only [f]
        have hsub : b - (b - (a - b) * (y - 1)⁻¹) = (a - b) * (y - 1)⁻¹ := by ring
        rw [hsub]
        field_simp [hab_ne, hy1]
        ring
    have hbij : ∑ c ∈ Finset.univ.erase b, quadraticChar F (f c) =
        ∑ y ∈ Finset.univ.erase (1 : F), quadraticChar F y :=
      Finset.sum_bij (fun c _ => f c)
        (fun c hc => Finset.mem_erase.mpr ⟨hf_ne_one c hc, Finset.mem_univ _⟩)
        hf_inj (fun y hy => let ⟨c, hc, hfc⟩ := hf_surj y hy; ⟨c, hc, hfc⟩) (fun _ _ => rfl)
    rw [hbij]
    have htot := sum_quadraticChar_eq_zero hF
    rw [← Finset.add_sum_erase Finset.univ (quadraticChar F) (Finset.mem_univ (1 : F)),
      map_one] at htot
    linarith

end Jacobsthal

section PaleyTypeI

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The Paley Type I matrix of size `(q + 1) × (q + 1)` over a finite field `F`
with `|F| ≡ 3 (mod 4)`. -/
def paleyMatrixI (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | none, none => 1
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => if a = b then -1 else jacobsthalMatrix F a b

/-- **Paley's theorem (Type I)**: If `F` is a finite field of order `q ≡ 3 (mod 4)`,
then `paleyMatrixI F` is a `(q + 1) × (q + 1)` Hadamard matrix. -/
theorem paley_type_I (hmod : Fintype.card F % 4 = 3) :
    IsHadamardMatrix (paleyMatrixI F) := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    have heven := FiniteField.even_card_of_char_two h2
    omega
  constructor
  · intro i j
    cases i with
    | none =>
      cases j with
      | none => left; rfl
      | some _ => left; rfl
    | some a =>
      cases j with
      | none => left; rfl
      | some b =>
        simp only [paleyMatrixI, Matrix.of_apply]
        split_ifs with hab
        · right; rfl
        · simp only [jacobsthalMatrix, Matrix.of_apply]
          rcases quadraticChar_dichotomy (F := F) (a := a - b) (sub_ne_zero.mpr hab) with h | h
          · left; exact h
          · right; exact h
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_option]
    have hQT := jacobsthalMatrix_transpose_of_mod_four_eq_three hmod
    have hQQ := jacobsthalMatrix_mul_transpose hF
    have hQ1 := jacobsthalMatrix_mul_one_right hF
    cases i with
    | none =>
      cases j with
      | none =>
        simp [paleyMatrixI, Finset.sum_const, Finset.card_univ, add_comm]
      | some a =>
        simp only [paleyMatrixI, Matrix.of_apply, Fintype.sum_option, one_mul, reduceCtorEq,
          ↓reduceIte, mul_zero]
        have hsumQ : ∑ x : F, jacobsthalMatrix F a x = 0 := by
          have := congr_fun (congr_fun hQ1 a) a
          simpa [Matrix.mul_apply] using this
        have hsplit : ∑ x : F, (if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) =
            (∑ x : F, jacobsthalMatrix F a x) - 1 := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun x => if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase Finset.univ
            (fun x => jacobsthalMatrix F a x) (Finset.mem_univ a)]
          have haa : jacobsthalMatrix F a a = 0 := by simp [jacobsthalMatrix]
          have heq : ∑ x ∈ Finset.univ.erase a,
              (if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) =
              ∑ x ∈ Finset.univ.erase a, jacobsthalMatrix F a x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [(Finset.ne_of_mem_erase hx).symm]
          rw [haa, heq]
          simp only [↓reduceIte]
          ring
        rw [hsplit, hsumQ]
        ring
    | some a =>
      cases j with
      | none =>
        simp only [paleyMatrixI, Matrix.of_apply, Fintype.sum_option, mul_one, reduceCtorEq,
          ↓reduceIte, mul_zero]
        have hsumQ : ∑ x : F, jacobsthalMatrix F a x = 0 := by
          have := congr_fun (congr_fun hQ1 a) a
          simpa [Matrix.mul_apply] using this
        have hsplit : ∑ x : F, (if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) =
            (∑ x : F, jacobsthalMatrix F a x) - 1 := by
          rw [← Finset.add_sum_erase Finset.univ
            (fun x => if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) (Finset.mem_univ a)]
          rw [← Finset.add_sum_erase Finset.univ
            (fun x => jacobsthalMatrix F a x) (Finset.mem_univ a)]
          have haa : jacobsthalMatrix F a a = 0 := by simp [jacobsthalMatrix]
          have heq : ∑ x ∈ Finset.univ.erase a,
              (if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) =
              ∑ x ∈ Finset.univ.erase a, jacobsthalMatrix F a x := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simp [(Finset.ne_of_mem_erase hx).symm]
          rw [haa, heq]
          simp only [↓reduceIte]
          ring
        rw [hsplit, hsumQ]
        ring
      | some b =>
        simp only [paleyMatrixI, Matrix.of_apply, Fintype.sum_option, mul_one,
          Option.some.injEq]
        have hentry : ∀ x : F,
            (if a = x then (-1 : ℤ) else jacobsthalMatrix F a x) *
              (if b = x then (-1 : ℤ) else jacobsthalMatrix F b x) =
            jacobsthalMatrix F a x * jacobsthalMatrix F b x -
              (if a = x then jacobsthalMatrix F b x else 0) -
              (if b = x then jacobsthalMatrix F a x else 0) +
              (if a = x ∧ b = x then 1 else 0) := by
          intro x
          by_cases hax : a = x <;> by_cases hbx : b = x <;> simp [hax, hbx, jacobsthalMatrix]
        simp_rw [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have hQQab : ∑ x : F, jacobsthalMatrix F a x * jacobsthalMatrix F b x =
            (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
          have := congr_fun (congr_fun hQQ a) b
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul] at this
          simpa using this
        have hQa : ∑ x : F, (if a = x then jacobsthalMatrix F b x else 0) = jacobsthalMatrix F b a := by
          simp
        have hQb : ∑ x : F, (if b = x then jacobsthalMatrix F a x else 0) = jacobsthalMatrix F a b := by
          simp
        have hskew : jacobsthalMatrix F b a + jacobsthalMatrix F a b = 0 := by
          have := congr_fun (congr_fun hQT a) b
          simp only [Matrix.transpose_apply, Matrix.neg_apply] at this
          linarith
        have hdiag : ∑ x : F, (if a = x ∧ b = x then (1 : ℤ) else 0) = if a = b then 1 else 0 := by
          by_cases hab : a = b
          · subst hab
            simp
          · simp only [hab, ↓reduceIte]
            refine Finset.sum_eq_zero fun x _ => ?_
            split_ifs with h
            · exact absurd (h.1.trans h.2.symm) hab
            · rfl
        rw [hQQab, hQa, hQb, hdiag]
        by_cases hab : a = b
        · subst hab; simp [jacobsthalMatrix]; ring
        · simp only [hab, ↓reduceIte, mul_zero]
          linarith

end PaleyTypeI

section PaleyTypeII

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The `(q + 1) × (q + 1)` conference matrix over a finite field `F` of order `q ≡ 1 (mod 4)`. -/
def paleyConferenceMatrix (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  Matrix.of fun i j =>
    match i, j with
    | none, none => 0
    | none, some _ => 1
    | some _, none => 1
    | some a, some b => jacobsthalMatrix F a b

lemma paleyConferenceMatrix_transpose (hmod : Fintype.card F % 4 = 1) :
    (paleyConferenceMatrix F)ᵀ = paleyConferenceMatrix F := by
  have hQT := jacobsthalMatrix_transpose_of_mod_four_eq_one hmod
  ext i j
  cases i <;> cases j <;> simp only [Matrix.transpose_apply, paleyConferenceMatrix, Matrix.of_apply]
  exact congr_fun (congr_fun hQT _) _

lemma paleyConferenceMatrix_mul_transpose (hmod : Fintype.card F % 4 = 1) :
    paleyConferenceMatrix F * (paleyConferenceMatrix F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix (Option F) (Option F) ℤ) := by
  have hF : ringChar F ≠ 2 := by
    intro h2
    have heven := FiniteField.even_card_of_char_two h2
    omega
  have hQQ := jacobsthalMatrix_mul_transpose hF
  have hQ1 := jacobsthalMatrix_mul_one_right hF
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Fintype.sum_option]
  cases i with
  | none =>
    cases j with
    | none =>
      simp [paleyConferenceMatrix, Finset.sum_const, Finset.card_univ]
    | some a =>
      have hsumQ : ∑ x : F, jacobsthalMatrix F a x = 0 := by
        have := congr_fun (congr_fun hQ1 a) a
        simpa [Matrix.mul_apply] using this
      simpa [paleyConferenceMatrix] using hsumQ
  | some a =>
    cases j with
    | none =>
      have hsumQ : ∑ x : F, jacobsthalMatrix F a x = 0 := by
        have := congr_fun (congr_fun hQ1 a) a
        simpa [Matrix.mul_apply] using this
      simpa [paleyConferenceMatrix] using hsumQ
    | some b =>
      have hQQab : ∑ x : F, jacobsthalMatrix F a x * jacobsthalMatrix F b x =
          (if a = b then (Fintype.card F : ℤ) else 0) - 1 := by
        have := congr_fun (congr_fun hQQ a) b
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul] at this
        simpa using this
      simp only [paleyConferenceMatrix, Matrix.of_apply, mul_one, Option.some.injEq]
      rw [hQQab]
      by_cases hab : a = b <;> simp [hab]

def S0 : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, -1]
def S1 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, -1]

/-- The Paley Type II matrix of size `2(q + 1) × 2(q + 1)` over a finite field `F`
with `|F| ≡ 1 (mod 4)`. -/
def paleyMatrixII (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Fin 2 × Option F) (Fin 2 × Option F) ℤ :=
  Matrix.of fun ⟨p, i⟩ ⟨q, j⟩ =>
    if i = j then S0 p q else paleyConferenceMatrix F i j * S1 p q

/-- **Paley's theorem (Type II)**: If `F` is a finite field of order `q ≡ 1 (mod 4)`,
then `paleyMatrixII F` is a `2(q + 1) × 2(q + 1)` Hadamard matrix. -/
theorem paley_type_II (hmod : Fintype.card F % 4 = 1) :
    IsHadamardMatrix (paleyMatrixII F) := by
  have hCT := paleyConferenceMatrix_transpose hmod
  have hCC := paleyConferenceMatrix_mul_transpose hmod
  have hCdiag : ∀ i : Option F, paleyConferenceMatrix F i i = 0 := by
    intro i
    cases i <;> simp [paleyConferenceMatrix, jacobsthalMatrix]
  constructor
  · rintro ⟨p, i⟩ ⟨q, j⟩
    simp only [paleyMatrixII, Matrix.of_apply]
    split_ifs with hij
    · fin_cases p <;> fin_cases q <;> decide
    · have hCij : paleyConferenceMatrix F i j = 1 ∨ paleyConferenceMatrix F i j = -1 := by
        cases i with
        | none =>
          cases j with
          | none => exact absurd rfl hij
          | some _ => left; rfl
        | some a =>
          cases j with
          | none => left; rfl
          | some b =>
            have hab : a ≠ b := fun h => hij (congr_arg some h)
            simp only [paleyConferenceMatrix, Matrix.of_apply, jacobsthalMatrix]
            rcases quadraticChar_dichotomy (F := F) (a := a - b) (sub_ne_zero.mpr hab) with h | h
            · left; exact h
            · right; exact h
      rcases hCij with hC | hC <;> fin_cases p <;> fin_cases q <;> simp [S1, hC]
  · ext ⟨p, i⟩ ⟨q, j⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ r : Fin 2, ∀ k : Option F,
        paleyMatrixII F (p, i) (r, k) * paleyMatrixII F (q, j) (r, k) =
          ((if i = k then (1 : ℤ) else 0) * (if j = k then (1 : ℤ) else 0)) * (S0 p r * S0 q r) +
          ((if i = k then (1 : ℤ) else 0) * paleyConferenceMatrix F j k) * (S0 p r * S1 q r) +
          (paleyConferenceMatrix F i k * (if j = k then (1 : ℤ) else 0)) * (S1 p r * S0 q r) +
          (paleyConferenceMatrix F i k * paleyConferenceMatrix F j k) * (S1 p r * S1 q r) := by
      intro r k
      simp only [paleyMatrixII, Matrix.of_apply]
      by_cases hik : i = k <;> by_cases hjk : j = k
      · subst hik hjk; simp [hCdiag]
      · subst hik; simp [hCdiag, hjk]; ring
      · subst hjk; simp [hCdiag, hik]; ring
      · simp [hik, hjk]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hS00 : ∑ r : Fin 2, S0 p r * S0 q r = if p = q then 2 else 0 := by
      fin_cases p <;> fin_cases q <;> decide
    have hS11 : ∑ r : Fin 2, S1 p r * S1 q r = if p = q then 2 else 0 := by
      fin_cases p <;> fin_cases q <;> decide
    have hS01 : ∑ r : Fin 2, S0 p r * S1 q r + ∑ r : Fin 2, S1 p r * S0 q r = 0 := by
      fin_cases p <;> fin_cases q <;> decide
    have hI : ∑ k : Option F, (if i = k then (1 : ℤ) else 0) * (if j = k then (1 : ℤ) else 0) =
        if i = j then 1 else 0 := by
      by_cases hij : i = j
      · subst hij; simp
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
        exact absurd (hik.trans hjk.symm) hij
    have hIC1 : ∑ k : Option F, (if i = k then (1 : ℤ) else 0) * paleyConferenceMatrix F j k =
        paleyConferenceMatrix F i j := by
      have hsym : paleyConferenceMatrix F j i = paleyConferenceMatrix F i j := by
        have := congr_fun (congr_fun hCT i) j
        simpa [Matrix.transpose_apply] using this
      simp [hsym]
    have hIC2 : ∑ k : Option F, paleyConferenceMatrix F i k * (if j = k then (1 : ℤ) else 0) =
        paleyConferenceMatrix F i j := by
      simp
    have hCCij : ∑ k : Option F, paleyConferenceMatrix F i k * paleyConferenceMatrix F j k =
        if i = j then (Fintype.card F : ℤ) else 0 := by
      have := congr_fun (congr_fun hCC i) j
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul] using this
    rw [hI, hIC1, hIC2, hCCij, hS00, hS11]
    have hcross : paleyConferenceMatrix F i j * ∑ r : Fin 2, S0 p r * S1 q r +
        paleyConferenceMatrix F i j * ∑ r : Fin 2, S1 p r * S0 q r = 0 := by
      rw [← mul_add, hS01, mul_zero]
    have hcross' : (if i = j then (1 : ℤ) else 0) * (if p = q then 2 else 0) +
        paleyConferenceMatrix F i j * ∑ r : Fin 2, S0 p r * S1 q r +
        paleyConferenceMatrix F i j * ∑ r : Fin 2, S1 p r * S0 q r +
        (if i = j then (Fintype.card F : ℤ) else 0) * (if p = q then 2 else 0) =
        (if i = j then (1 : ℤ) else 0) * (if p = q then 2 else 0) +
        (if i = j then (Fintype.card F : ℤ) else 0) * (if p = q then 2 else 0) := by
      linear_combination hcross
    rw [hcross']
    by_cases hpq : p = q <;> by_cases hij : i = j <;> simp [hpq, hij]
    ring

end PaleyTypeII

end PaleyHadamard
