module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Morton's Theorem (Morton-Franks-Williams Braid-Index Inequality)

We formalize Morton's (Morton-Franks-Williams) inequality for the HOMFLY-PT
Laurent polynomial `P` in `v` and `z` (represented in `LaurentPolynomial (LaurentPolynomial ℤ)`,
where the outer `LaurentPolynomial.T` is `v` and the inner `LaurentPolynomial.T` is `z`):
1. **Unlink normalization**: `unlinkPoly m = ((v⁻¹ - v) * z⁻¹) ^ (m - 1)` has
   `v`-degrees bounded in `[-(m - 1), m - 1]`.
2. **Skein-tree degree bounds (`morton_vBound`)**:
   For any diagram/closed `n`-strand braid `d` of writhe `w(d)`, every nonzero
   `v^k`-coefficient of `P(d)` satisfies `w(d) - (n - 1) ≤ k ≤ w(d) + (n - 1)`.
3. **Morton-Franks-Williams inequality (`morton_inequality`, `morton_braid_index`)**:
   Whenever `P(d) ≠ 0`, the minimum and maximum `v`-degrees `e_min, e_max` satisfy
   `w(d) - (n - 1) ≤ e_min`, `e_max ≤ w(d) + (n - 1)`, and
   `(e_max - e_min) / 2 + 1 ≤ n`.
-/

@[expose] public section

namespace MortonBraidIndex

open LaurentPolynomial

/-- The `z`-variable ring `ℤ[z, z⁻¹]`. -/
abbrev ZRing : Type := LaurentPolynomial ℤ

/-- The HOMFLY-PT ring `ℤ[z, z⁻¹, v, v⁻¹]`, with outer variable `v` and inner variable `z`. -/
abbrev HOMFLYR : Type := LaurentPolynomial ZRing

/-- The variable `v` in `HOMFLYR`. -/
noncomputable def varV : HOMFLYR := LaurentPolynomial.T 1

/-- The inverse variable `v⁻¹` in `HOMFLYR`. -/
noncomputable def varVInv : HOMFLYR := LaurentPolynomial.T (-1)

/-- The variable `z` in `ZRing`. -/
noncomputable def varZ : ZRing := LaurentPolynomial.T 1

/-- The inverse variable `z⁻¹` in `ZRing`. -/
noncomputable def varZInv : ZRing := LaurentPolynomial.T (-1)

/-- Unlink normalization `P(U_m) = ((v⁻¹ - v) * z⁻¹) ^ (m - 1)`. -/
noncomputable def unlinkPoly (m : ℕ) : HOMFLYR :=
  (varZInv • (varVInv - varV)) ^ (m - 1)

/-- Predicate stating that all nonzero `v`-coefficients of `p : HOMFLYR` lie in `[a, b]`. -/
def VBound (a b : ℤ) (p : HOMFLYR) : Prop :=
  ∀ k : ℤ, p.coeff k ≠ 0 → a ≤ k ∧ k ≤ b

theorem vBound_zero (a b : ℤ) : VBound a b 0 := by
  intro k hk
  simp at hk

theorem vBound_mono {a a' b b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') {p : HOMFLYR}
    (hp : VBound a b p) : VBound a' b' p := by
  intro k hk
  have h := hp k hk
  exact ⟨ha.trans h.1, h.2.trans hb⟩

theorem vBound_add {a b : ℤ} {p q : HOMFLYR}
    (hp : VBound a b p) (hq : VBound a b q) : VBound a b (p + q) := by
  intro k hk
  change (p.coeff + q.coeff) k ≠ 0 at hk
  rw [Finsupp.add_apply] at hk
  by_cases hpk : p.coeff k = 0
  · rw [hpk, zero_add] at hk
    exact hq k hk
  · exact hp k hpk

theorem vBound_sub {a b : ℤ} {p q : HOMFLYR}
    (hp : VBound a b p) (hq : VBound a b q) : VBound a b (p - q) := by
  intro k hk
  change (p.coeff - q.coeff) k ≠ 0 at hk
  rw [Finsupp.sub_apply] at hk
  by_cases hpk : p.coeff k = 0
  · rw [hpk, zero_sub, neg_ne_zero] at hk
    exact hq k hk
  · exact hp k hpk

theorem vBound_smul {a b : ℤ} (c : ZRing) {p : HOMFLYR}
    (hp : VBound a b p) : VBound a b (c • p) := by
  intro k hk
  have hck : p.coeff k ≠ 0 := by
    intro h0
    apply hk
    simp [h0]
  exact hp k hck

theorem vBound_T_mul {a b : ℤ} (d : ℤ) {p : HOMFLYR}
    (hp : VBound a b p) : VBound (a + d) (b + d) (LaurentPolynomial.T d * p) := by
  intro k hk
  have hmul : (LaurentPolynomial.T d * p).coeff k = p.coeff (k - d) := by
    change (AddMonoidAlgebra.single d (1 : ZRing) * p).coeff k = p.coeff (k - d)
    rw [AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff (k - d) (fun m' _ => by omega)]
    simp
  rw [hmul] at hk
  have h := hp (k - d) hk
  omega

theorem vBound_mul {a₁ b₁ a₂ b₂ : ℤ} {p q : HOMFLYR}
    (hp : VBound a₁ b₁ p) (hq : VBound a₂ b₂ q) :
    VBound (a₁ + a₂) (b₁ + b₂) (p * q) := by
  classical
  have hcoeff_sum : ∀ (s : Finset ℤ) (g : ℤ → HOMFLYR) (k : ℤ),
      (∑ i ∈ s, g i).coeff k = ∑ i ∈ s, (g i).coeff k := by
    intro s g k
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      change ((g a).coeff + (∑ i ∈ s, g i).coeff) k = (g a).coeff k + ∑ i ∈ s, (g i).coeff k
      rw [Finsupp.add_apply, ih]
  have hsum : p = ∑ i ∈ p.coeff.support, LaurentPolynomial.C (p.coeff i) * LaurentPolynomial.T i := by
    apply LaurentPolynomial.ext
    intro k
    rw [hcoeff_sum]
    have hcoeff : ∀ i ∈ p.coeff.support,
        (LaurentPolynomial.C (p.coeff i) * LaurentPolynomial.T i).coeff k =
          if i = k then p.coeff k else 0 := by
      intro i _
      rw [← LaurentPolynomial.single_eq_C_mul_T]
      change (Finsupp.single i (p.coeff i)) k = _
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h; rfl
      · rfl
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq']
    split_ifs with hk
    · rfl
    · exact Finsupp.notMem_support_iff.mp hk
  intro k hk
  rw [hsum, Finset.sum_mul, hcoeff_sum] at hk
  obtain ⟨i, hi, hik⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hpi : p.coeff i ≠ 0 := Finsupp.mem_support_iff.mp hi
  have h1 := hp i hpi
  have hqi : (LaurentPolynomial.T i * q).coeff k ≠ 0 := by
    intro h0
    apply hik
    rw [mul_assoc, ← LaurentPolynomial.smul_eq_C_mul]
    rw [LaurentPolynomial.T_mul] at h0
    simp [h0]
  have h2 := (vBound_T_mul i hq) k hqi
  omega

theorem vBound_one : VBound 0 0 1 := by
  intro k hk
  rw [← LaurentPolynomial.T_zero] at hk
  change (Finsupp.single (0 : ℤ) (1 : ZRing)) k ≠ 0 at hk
  rw [Finsupp.single_apply] at hk
  split_ifs at hk with h
  · subst h; exact ⟨le_rfl, le_rfl⟩
  · exact absurd rfl hk

theorem vBound_unlinkPoly (m : ℕ) :
    VBound (-((m - 1 : ℕ) : ℤ)) ((m - 1 : ℕ) : ℤ) (unlinkPoly m) := by
  have hbase : VBound (-1) 1 (varZInv • (varVInv - varV)) := by
    refine vBound_smul varZInv (vBound_sub ?_ ?_)
    · intro k hk
      dsimp only [varVInv] at hk
      change (Finsupp.single (-1 : ℤ) (1 : ZRing)) k ≠ 0 at hk
      rw [Finsupp.single_apply] at hk
      split_ifs at hk with h
      · subst h; omega
      · exact absurd rfl hk
    · intro k hk
      dsimp only [varV] at hk
      change (Finsupp.single (1 : ℤ) (1 : ZRing)) k ≠ 0 at hk
      rw [Finsupp.single_apply] at hk
      split_ifs at hk with h
      · subst h; omega
      · exact absurd rfl hk
  dsimp only [unlinkPoly]
  induction (m - 1) with
  | zero =>
    simp only [Nat.cast_zero, neg_zero, pow_zero]
    exact vBound_one
  | succ r ih =>
    rw [pow_succ]
    have hmul := vBound_mul ih hbase
    refine vBound_mono (by push_cast; omega) (by push_cast; omega) hmul

/-- Minimum `v`-degree of a nonzero HOMFLY-PT polynomial `p : HOMFLYR`. -/
noncomputable def vMinDeg {p : HOMFLYR} (hp : p ≠ 0) : ℤ :=
  p.coeff.support.min' (Finsupp.support_nonempty_iff.mpr (by
    intro h0; exact hp (LaurentPolynomial.ext fun a => by rw [h0]; rfl)))

/-- Maximum `v`-degree of a nonzero HOMFLY-PT polynomial `p : HOMFLYR`. -/
noncomputable def vMaxDeg {p : HOMFLYR} (hp : p ≠ 0) : ℤ :=
  p.coeff.support.max' (Finsupp.support_nonempty_iff.mpr (by
    intro h0; exact hp (LaurentPolynomial.ext fun a => by rw [h0]; rfl)))

theorem vMinDeg_le_vMaxDeg {p : HOMFLYR} (hp : p ≠ 0) :
    vMinDeg hp ≤ vMaxDeg hp := by
  have hmem : vMinDeg hp ∈ p.coeff.support := Finset.min'_mem _ _
  exact Finset.le_max' _ _ hmem

theorem vBound_implies_deg_bounds {a b : ℤ} {p : HOMFLYR} (hp : p ≠ 0)
    (hb : VBound a b p) :
    a ≤ vMinDeg hp ∧ vMaxDeg hp ≤ b := by
  have hmin_mem : vMinDeg hp ∈ p.coeff.support := Finset.min'_mem _ _
  have hmax_mem : vMaxDeg hp ∈ p.coeff.support := Finset.max'_mem _ _
  rw [Finsupp.mem_support_iff] at hmin_mem hmax_mem
  exact ⟨(hb _ hmin_mem).1, (hb _ hmax_mem).2⟩

/-- Abstract HOMFLY-PT skein system on diagrams/closed braids `D`, capturing
the HOMFLY-PT skein relation `v⁻¹ P(L_+) - v P(L_-) = z P(L_0)` and the
descending/unlink base case `P(U_m) = ((v⁻¹ - v) / z)^{m-1}` with `1 ≤ m ≤ seifert d`
and `|writhe d| ≤ seifert d - m`. -/
structure HOMFLYSkeinSystem (D : Type*) where
  seifert : D → ℕ
  seifert_pos : ∀ d, 1 ≤ seifert d
  writhe : D → ℤ
  crossings : D → ℕ
  defect : D → ℕ
  P : D → HOMFLYR
  base_case : ∀ d, defect d = 0 →
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ seifert d ∧ |writhe d| ≤ (seifert d : ℤ) - m ∧
      P d = unlinkPoly m
  skein_step : ∀ d, 0 < defect d →
    ∃ d_opp d_smooth : D,
      seifert d_opp = seifert d ∧
      seifert d_smooth = seifert d ∧
      crossings d_opp = crossings d ∧
      defect d_opp < defect d ∧
      crossings d_smooth < crossings d ∧
      ((writhe d_opp = writhe d - 2 ∧ writhe d_smooth = writhe d - 1 ∧
          varVInv * P d - varV * P d_opp = varZ • P d_smooth) ∨
       (writhe d_opp = writhe d + 2 ∧ writhe d_smooth = writhe d + 1 ∧
          varVInv * P d_opp - varV * P d = varZ • P d_smooth))

/-- **Morton's degree bound** for any closed `n`-strand braid / diagram `d`:
all nonzero `v^k`-coefficients of `P(d)` satisfy
`writhe d - (seifert d - 1) ≤ k ≤ writhe d + (seifert d - 1)`. -/
theorem morton_vBound {D : Type*} (S : HOMFLYSkeinSystem D) (d : D) :
    VBound (S.writhe d - ((S.seifert d : ℤ) - 1))
      (S.writhe d + ((S.seifert d : ℤ) - 1)) (S.P d) := by
  have hlex : ∀ p : ℕ × ℕ, ∀ d : D, S.crossings d = p.1 → S.defect d = p.2 →
      VBound (S.writhe d - ((S.seifert d : ℤ) - 1))
        (S.writhe d + ((S.seifert d : ℤ) - 1)) (S.P d) := by
    intro p
    induction p using (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf).induction with
    | h p ih =>
      intro d hc hd
      by_cases h0 : S.defect d = 0
      · obtain ⟨m, hm1, hms, hw, hP⟩ := S.base_case d h0
        rw [hP]
        have hbase := vBound_unlinkPoly m
        have habs := abs_le.mp hw
        have h1 : S.writhe d - ((S.seifert d : ℤ) - 1) ≤ -((m - 1 : ℕ) : ℤ) := by
          have : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
          linarith
        have h2 : ((m - 1 : ℕ) : ℤ) ≤ S.writhe d + ((S.seifert d : ℤ) - 1) := by
          have : (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) := by omega
          linarith
        exact vBound_mono h1 h2 hbase
      · have hpos : 0 < S.defect d := Nat.pos_of_ne_zero h0
        obtain ⟨d_opp, d_smooth, hso, hss, hco, hdo, hcs, hrel⟩ := S.skein_step d hpos
        have ih_opp : VBound (S.writhe d_opp - ((S.seifert d_opp : ℤ) - 1))
            (S.writhe d_opp + ((S.seifert d_opp : ℤ) - 1)) (S.P d_opp) :=
          ih (S.crossings d_opp, S.defect d_opp)
            (by rcases p with ⟨p1, p2⟩; dsimp at hc hd; subst hc hd; rw [hco]; exact Prod.Lex.right _ hdo)
            d_opp rfl rfl
        have ih_smooth : VBound (S.writhe d_smooth - ((S.seifert d_smooth : ℤ) - 1))
            (S.writhe d_smooth + ((S.seifert d_smooth : ℤ) - 1)) (S.P d_smooth) :=
          ih (S.crossings d_smooth, S.defect d_smooth)
            (by rcases p with ⟨p1, p2⟩; dsimp at hc hd; subst hc hd; exact Prod.Lex.left _ _ hcs)
            d_smooth rfl rfl
        rw [hso] at ih_opp
        rw [hss] at ih_smooth
        rcases hrel with ⟨hwo, hws, hskein⟩ | ⟨hwo, hws, hskein⟩
        · have hPd : S.P d = LaurentPolynomial.T 2 * S.P d_opp +
              varZ • (LaurentPolynomial.T 1 * S.P d_smooth) := by
            have h1 := congrArg (varV * ·) hskein
            have hvv : varV * varVInv = 1 := by
              dsimp only [varV, varVInv]
              rw [← LaurentPolynomial.T_add]
              simp
            have hv2 : varV * varV = LaurentPolynomial.T 2 := by
              dsimp only [varV]
              rw [← LaurentPolynomial.T_add]
              simp
            rw [mul_sub, ← mul_assoc, hvv, one_mul, ← mul_assoc, hv2] at h1
            have hsmul : varV * (varZ • S.P d_smooth) =
                varZ • (LaurentPolynomial.T 1 * S.P d_smooth) := by
              dsimp only [varV]
              rw [Algebra.mul_smul_comm]
            rw [hsmul] at h1
            exact sub_eq_iff_eq_add'.mp h1
          rw [hPd]
          refine vBound_add ?_ ?_
          · rw [hwo] at ih_opp
            have ht := vBound_T_mul 2 ih_opp
            refine vBound_mono (by omega) (by omega) ht
          · rw [hws] at ih_smooth
            have ht := vBound_smul varZ (vBound_T_mul 1 ih_smooth)
            refine vBound_mono (by omega) (by omega) ht
        · have hPd : S.P d = LaurentPolynomial.T (-2) * S.P d_opp -
              varZ • (LaurentPolynomial.T (-1) * S.P d_smooth) := by
            have h1 := congrArg (varVInv * ·) hskein
            have hvv : varVInv * varV = 1 := by
              dsimp only [varV, varVInv]
              rw [← LaurentPolynomial.T_add]
              simp
            have hv2 : varVInv * varVInv = LaurentPolynomial.T (-2) := by
              dsimp only [varVInv]
              rw [← LaurentPolynomial.T_add]
              norm_num
            rw [mul_sub, ← mul_assoc, hv2, ← mul_assoc, hvv, one_mul] at h1
            have hsmul : varVInv * (varZ • S.P d_smooth) =
                varZ • (LaurentPolynomial.T (-1) * S.P d_smooth) := by
              dsimp only [varVInv]
              rw [Algebra.mul_smul_comm]
            rw [hsmul] at h1
            exact eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp h1).symm
          rw [hPd]
          refine vBound_sub ?_ ?_
          · rw [hwo] at ih_opp
            have ht := vBound_T_mul (-2) ih_opp
            refine vBound_mono (by omega) (by omega) ht
          · rw [hws] at ih_smooth
            have ht := vBound_smul varZ (vBound_T_mul (-1) ih_smooth)
            refine vBound_mono (by omega) (by omega) ht
  exact hlex (S.crossings d, S.defect d) d rfl rfl

/-- **Morton-Franks-Williams inequality**:
For any diagram/closed `n`-strand braid `d` with `P(d) ≠ 0`,
`w(d) - (n - 1) ≤ e_min(P(d))` and `e_max(P(d)) ≤ w(d) + (n - 1)`. -/
theorem morton_inequality {D : Type*} (S : HOMFLYSkeinSystem D) (d : D)
    (hp : S.P d ≠ 0) :
    S.writhe d - ((S.seifert d : ℤ) - 1) ≤ vMinDeg hp ∧
      vMaxDeg hp ≤ S.writhe d + ((S.seifert d : ℤ) - 1) :=
  vBound_implies_deg_bounds hp (morton_vBound S d)

/-- **Morton's braid-index lower bound**:
`(1 / 2) * (e_max(P(d)) - e_min(P(d))) + 1 ≤ n` (number of strands / Seifert circles). -/
theorem morton_braid_index {D : Type*} (S : HOMFLYSkeinSystem D) (d : D)
    (hp : S.P d ≠ 0) :
    (1 / 2 : ℚ) * ((vMaxDeg hp : ℚ) - (vMinDeg hp : ℚ)) + 1 ≤ (S.seifert d : ℚ) := by
  obtain ⟨hmin, hmax⟩ := morton_inequality S d hp
  have h1 : ((vMinDeg hp : ℤ) : ℚ) ≥ (S.writhe d : ℚ) - ((S.seifert d : ℚ) - 1) := by
    exact_mod_cast hmin
  have h2 : ((vMaxDeg hp : ℤ) : ℚ) ≤ (S.writhe d : ℚ) + ((S.seifert d : ℚ) - 1) := by
    exact_mod_cast hmax
  linarith

end MortonBraidIndex
