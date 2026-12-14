module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Cartan-Hadamard Theorem (Bruhat-Tits / CAT(0) Hadamard Spaces)

This file formalizes the **Cartan-Hadamard theorem** for complete geodesic metric spaces
`(X, d)` satisfying the **Bruhat-Tits CN inequality**:
for any `x, y, z : X` and any midpoint `m` of `x` and `y` (`dist x m = dist x y / 2` and
`dist m y = dist x y / 2`),
`dist m z ^ 2 ≤ (1 / 2) * dist x z ^ 2 + (1 / 2) * dist y z ^ 2 - (1 / 4) * dist x y ^ 2`.

We prove:
1. `midpoint_unique`: uniqueness of midpoints between any two points `x, y : X`.
2. `geodesic_unique`: uniqueness of constant-speed geodesics `γ : ℝ → X` on `[0, 1]` between `x` and `y`.
3. `dist_midpoint_le`: midpoint convexity of `z ↦ dist (·) z`, and `dist_geodesic_convex`:
   convexity of `t ↦ dist (γ t) z` along any geodesic `γ`.
4. `circumcenter_exists_unique`: existence and uniqueness of the circumcenter of any bounded
   nonempty set `S ⊆ X` (Bruhat-Tits fixed-point / center lemma, using completeness).
5. `geodesic_homotopy_lipschitz` and `contractible_to_basepoint`: global contractibility of `X`
   to any basepoint `x₀ : X` via the continuous geodesic contraction `H : I × X → X`.
-/

public section

namespace CartanHadamard

open Set Filter

/-- `IsMidpoint x y m` means `m` is a metric midpoint of `x` and `y`. -/
def IsMidpoint {X : Type*} [PseudoMetricSpace X] (x y m : X) : Prop :=
  dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

/-- `IsGeodesic x y γ` means `γ : ℝ → X` is a constant-speed geodesic segment on `[0, 1]`
from `x` to `y`. -/
def IsGeodesic {X : Type*} [PseudoMetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
    dist (γ s) (γ t) = |s - t| * dist x y

/-- A `BruhatTitsSpace` is a geodesic metric space satisfying the Bruhat-Tits CN inequality
for midpoints. -/
class BruhatTitsSpace (X : Type*) [MetricSpace X] : Prop where
  geodesic_exists : ∀ x y : X, ∃ γ : ℝ → X, IsGeodesic x y γ
  cn_ineq : ∀ x y m z : X, IsMidpoint x y m →
    dist m z ^ 2 ≤ (1 / 2 : ℝ) * dist x z ^ 2 + (1 / 2 : ℝ) * dist y z ^ 2 -
      (1 / 4 : ℝ) * dist x y ^ 2

section Basic

variable {X : Type*} [MetricSpace X] [BruhatTitsSpace X]

omit [BruhatTitsSpace X] in
/-- Any geodesic `γ` from `x` to `y` is continuous on `[0, 1]`. -/
lemma isGeodesic_continuousOn {x y : X} {γ : ℝ → X} (hγ : IsGeodesic x y γ) :
    ContinuousOn γ (Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  refine ⟨ε / (dist x y + 1), div_pos hε (by positivity), fun s hs hst => ?_⟩
  rw [Real.dist_eq] at hst
  rw [hγ.2.2 s hs t ht]
  have h1 : |s - t| * dist x y ≤ (ε / (dist x y + 1)) * dist x y :=
    mul_le_mul_of_nonneg_right hst.le dist_nonneg
  have h2 : (ε / (dist x y + 1)) * dist x y < (ε / (dist x y + 1)) * (dist x y + 1) :=
    mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
  rw [div_mul_cancel₀ _ (by positivity)] at h2
  linarith

omit [BruhatTitsSpace X] in
/-- Along a geodesic `γ`, `γ ((s + t) / 2)` is a midpoint of `γ s` and `γ t`. -/
lemma isGeodesic_midpoint {x y : X} {γ : ℝ → X} (hγ : IsGeodesic x y γ)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) :
    IsMidpoint (γ s) (γ t) (γ ((s + t) / 2)) := by
  have hm : (s + t) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  refine ⟨?_, ?_⟩
  · rw [hγ.2.2 s hs ((s + t) / 2) hm, hγ.2.2 s hs t ht]
    have h_abs : |s - (s + t) / 2| = |s - t| / 2 := by
      have : s - (s + t) / 2 = (s - t) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h_abs, div_mul_eq_mul_div]
  · rw [hγ.2.2 ((s + t) / 2) hm t ht, hγ.2.2 s hs t ht]
    have h_abs : |(s + t) / 2 - t| = |s - t| / 2 := by
      have : (s + t) / 2 - t = (s - t) / 2 := by ring
      rw [this, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [h_abs, div_mul_eq_mul_div]

/-- **Uniqueness of midpoints** in a Bruhat-Tits / CAT(0) space. -/
theorem midpoint_unique {x y m₁ m₂ : X}
    (hm₁ : IsMidpoint x y m₁) (hm₂ : IsMidpoint x y m₂) : m₁ = m₂ := by
  have hcn := BruhatTitsSpace.cn_ineq x y m₁ m₂ hm₁
  have h1 : dist x m₂ = dist x y / 2 := hm₂.1
  have h2 : dist y m₂ = dist x y / 2 := by rw [dist_comm]; exact hm₂.2
  rw [h1, h2] at hcn
  have hsq : dist m₁ m₂ ^ 2 ≤ 0 := by linarith
  have h0 : dist m₁ m₂ ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp h0)

private lemma exists_dyadic_approx {t C ε : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hC : 0 < C) (hε : 0 < ε) :
    ∃ (n k : ℕ), k ≤ 2 ^ n ∧ C / (2 : ℝ) ^ n < ε ∧ |t - (k : ℝ) / (2 : ℝ) ^ n| ≤ 1 / (2 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [one_div, inv_pow] at hn
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hCn : C / (2 : ℝ) ^ n < ε := by
    rw [div_eq_mul_inv]
    calc C * ((2 : ℝ) ^ n)⁻¹ < C * (ε / C) := mul_lt_mul_of_pos_left hn hC
      _ = ε := mul_div_cancel₀ ε hC.ne'
  let k : ℕ := Nat.floor (t * (2 : ℝ) ^ n)
  have hk_le : k ≤ 2 ^ n := by
    have h1 : t * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by nlinarith [ht.2, hpow]
    exact Nat.floor_le_of_le (by exact_mod_cast h1)
  have hlo : (k : ℝ) ≤ t * (2 : ℝ) ^ n := Nat.floor_le (by nlinarith [ht.1, hpow])
  have hhi : t * (2 : ℝ) ^ n < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hk_div : (k : ℝ) / (2 : ℝ) ^ n ≤ t := (div_le_iff₀ hpow).mpr hlo
  have ht_div : t < ((k : ℝ) + 1) / (2 : ℝ) ^ n := (lt_div_iff₀ hpow).mpr hhi
  have h_close : |t - (k : ℝ) / (2 : ℝ) ^ n| ≤ 1 / (2 : ℝ) ^ n := by
    rw [abs_le]
    have h_eq : ((k : ℝ) + 1) / (2 : ℝ) ^ n = (k : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n := by ring
    constructor <;> linarith
  exact ⟨n, k, hk_le, hCn, h_close⟩

/-- **Uniqueness of geodesics** between any two points `x, y : X` on `[0, 1]`. -/
theorem geodesic_unique {x y : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesic x y γ₁) (hγ₂ : IsGeodesic x y γ₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ₁ t = γ₂ t := by
  have h_dyadic : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n →
      γ₁ ((k : ℝ) / (2 : ℝ) ^ n) = γ₂ ((k : ℝ) / (2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp [hγ₁.1, hγ₂.1]
      · simp [hγ₁.2.1, hγ₂.2.1]
    | succ n ih =>
      intro k hk
      by_cases heven : Even k
      · obtain ⟨m, rfl⟩ := heven
        have hm : m ≤ 2 ^ n := by omega
        have h_eq : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; ring
        rw [h_eq]
        exact ih m hm
      · have hodd : k % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h => heven (Nat.even_iff.mpr h))
        let m := k / 2
        have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        have hs1 : (m : ℝ) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)⟩
        have hs2 : ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm2) (by positivity)⟩
        have h_mid_arg : (k : ℝ) / (2 : ℝ) ^ (n + 1) =
            ((m : ℝ) / (2 : ℝ) ^ n + ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) / 2 := by
          have hk_eq : k = 2 * m + 1 := by omega
          rw [hk_eq]
          push_cast
          rw [pow_succ]
          ring
        rw [h_mid_arg]
        have hm_1 := isGeodesic_midpoint hγ₁ hs1 hs2
        have hm_2 := isGeodesic_midpoint hγ₂ hs1 hs2
        rw [ih m hm1, ih (m + 1) hm2] at hm_1
        exact midpoint_unique hm_1 hm_2
  -- By continuity of `t ↦ dist (γ₁ t) (γ₂ t)` on `[0, 1]` and density of dyadics:
  have h_zero : dist (γ₁ t) (γ₂ t) = 0 := by
    refine le_antisymm ?_ dist_nonneg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨n, k, hk_le, hn, h_close⟩ :=
      exists_dyadic_approx ht (by positivity : 0 < dist x y + 1) (half_pos hε)
    have h_dy_mem : (k : ℝ) / (2 : ℝ) ^ n ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_le) (by positivity)⟩
    have h_eq := h_dyadic n k hk_le
    calc dist (γ₁ t) (γ₂ t)
        ≤ dist (γ₁ t) (γ₁ ((k : ℝ) / (2 : ℝ) ^ n)) +
            dist (γ₁ ((k : ℝ) / (2 : ℝ) ^ n)) (γ₂ ((k : ℝ) / (2 : ℝ) ^ n)) +
            dist (γ₂ ((k : ℝ) / (2 : ℝ) ^ n)) (γ₂ t) := dist_triangle4 _ _ _ _
      _ = |t - (k : ℝ) / (2 : ℝ) ^ n| * dist x y + 0 + |(k : ℝ) / (2 : ℝ) ^ n - t| * dist x y := by
          rw [hγ₁.2.2 t ht _ h_dy_mem, h_eq, dist_self, hγ₂.2.2 _ h_dy_mem t ht]
      _ = 2 * (|t - (k : ℝ) / (2 : ℝ) ^ n| * dist x y) := by
          rw [abs_sub_comm ((k : ℝ) / (2 : ℝ) ^ n) t]; ring
      _ ≤ 2 * ((1 / (2 : ℝ) ^ n) * dist x y) := by
          gcongr
      _ = 2 * (dist x y / (2 : ℝ) ^ n) := by ring
      _ ≤ 2 * ((dist x y + 1) / (2 : ℝ) ^ n) := by gcongr; linarith
      _ ≤ 2 * (ε / 2) := by linarith
      _ = ε := by ring
  exact dist_eq_zero.mp h_zero

/-- Midpoint convexity of the distance function `z ↦ dist (·) z` from the CN inequality
and the triangle inequality. -/
theorem dist_midpoint_le {x y m z : X} (hm : IsMidpoint x y m) :
    dist m z ≤ (1 / 2 : ℝ) * dist x z + (1 / 2 : ℝ) * dist y z := by
  have hcn := BruhatTitsSpace.cn_ineq x y m z hm
  have h_tri : (dist x z - dist y z) ^ 2 ≤ dist x y ^ 2 := by
    have h1 : |dist x z - dist y z| ≤ dist x y := abs_dist_sub_le x y z
    have h2 : |dist x z - dist y z| ^ 2 ≤ dist x y ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    simpa [sq_abs] using h2
  have hsq : dist m z ^ 2 ≤ ((1 / 2 : ℝ) * dist x z + (1 / 2 : ℝ) * dist y z) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * dist x z + (1 / 2 : ℝ) * dist y z := by positivity
  exact le_of_sq_le_sq hsq hnonneg

/-- **Convexity of the distance function along geodesics**:
for any geodesic `γ` from `x` to `y`, any `z : X`, and `s, t, u ∈ [0, 1]`,
`dist (γ ((1 - u) * s + u * t)) z ≤ (1 - u) * dist (γ s) z + u * dist (γ t) z`. -/
theorem dist_geodesic_convex {x y z : X} {γ : ℝ → X} (hγ : IsGeodesic x y γ)
    {s t u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (γ ((1 - u) * s + u * t)) z ≤ (1 - u) * dist (γ s) z + u * dist (γ t) z := by
  have h_dy : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n →
      let q : ℝ := (k : ℝ) / (2 : ℝ) ^ n
      dist (γ ((1 - q) * s + q * t)) z ≤ (1 - q) * dist (γ s) z + q * dist (γ t) z := by
    intro n
    induction n with
    | zero =>
      intro k hk q
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp [q]
      · simp [q]
    | succ n ih =>
      intro k hk q
      by_cases heven : Even k
      · obtain ⟨m, rfl⟩ := heven
        have hm : m ≤ 2 ^ n := by omega
        have hq : q = (m : ℝ) / (2 : ℝ) ^ n := by
          dsimp only [q]; push_cast; rw [pow_succ]; ring
        rw [hq]
        exact ih m hm
      · have hodd : k % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h => heven (Nat.even_iff.mpr h))
        let m := k / 2
        have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        let q1 : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        let q2 : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hq1_mem : q1 ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)⟩
        have hq2_mem : q2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm2) (by positivity)⟩
        have ha1 : (1 - q1) * s + q1 * t ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hq1_mem.1, hq1_mem.2]
        have ha2 : (1 - q2) * s + q2 * t ∈ Icc (0 : ℝ) 1 := by
          constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hq2_mem.1, hq2_mem.2]
        have hq_mid : q = (q1 + q2) / 2 := by
          have hk_eq : k = 2 * m + 1 := by omega
          dsimp only [q, q1, q2]
          rw [hk_eq]; push_cast; rw [pow_succ]; ring
        have h_arg : (1 - q) * s + q * t =
            (((1 - q1) * s + q1 * t) + ((1 - q2) * s + q2 * t)) / 2 := by
          rw [hq_mid]; ring
        rw [h_arg]
        have hmid := dist_midpoint_le (z := z) (isGeodesic_midpoint hγ ha1 ha2)
        have h1 := ih m hm1
        have h2 := ih (m + 1) hm2
        rw [hq_mid]
        linarith
  -- Pass from dyadics to arbitrary `u ∈ [0, 1]` by continuity:
  let f : ℝ → ℝ := fun v => dist (γ ((1 - v) * s + v * t)) z - ((1 - v) * dist (γ s) z + v * dist (γ t) z)
  have hf_le : f u ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    let C : ℝ := |t - s| * dist x y + |dist (γ t) z - dist (γ s) z| + 1
    obtain ⟨n, k, hk_le, hn, h_close⟩ := exists_dyadic_approx hu (by positivity : 0 < C) hε
    let q : ℝ := (k : ℝ) / (2 : ℝ) ^ n
    have hq_mem : q ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_le) (by positivity)⟩
    have hau : (1 - u) * s + u * t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hu.1, hu.2]
    have haq : (1 - q) * s + q * t ∈ Icc (0 : ℝ) 1 := by
      constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hq_mem.1, hq_mem.2]
    have h_dist_diff : dist (γ ((1 - u) * s + u * t)) z - dist (γ ((1 - q) * s + q * t)) z ≤
        |u - q| * (|t - s| * dist x y) := by
      have h1 : dist (γ ((1 - u) * s + u * t)) z - dist (γ ((1 - q) * s + q * t)) z ≤
          dist (γ ((1 - u) * s + u * t)) (γ ((1 - q) * s + q * t)) :=
        sub_le_iff_le_add.mpr (dist_triangle _ _ _)
      rw [hγ.2.2 _ hau _ haq] at h1
      have h_eq : ((1 - u) * s + u * t) - ((1 - q) * s + q * t) = (u - q) * (t - s) := by ring
      rw [h_eq, abs_mul, mul_assoc] at h1
      exact h1
    have h_lin_diff : ((1 - q) * dist (γ s) z + q * dist (γ t) z) -
        ((1 - u) * dist (γ s) z + u * dist (γ t) z) ≤ |u - q| * |dist (γ t) z - dist (γ s) z| := by
      have h_eq : ((1 - q) * dist (γ s) z + q * dist (γ t) z) -
          ((1 - u) * dist (γ s) z + u * dist (γ t) z) =
          -(u - q) * (dist (γ t) z - dist (γ s) z) := by ring
      rw [h_eq]
      calc -(u - q) * (dist (γ t) z - dist (γ s) z)
          ≤ |-(u - q) * (dist (γ t) z - dist (γ s) z)| := le_abs_self _
        _ = |u - q| * |dist (γ t) z - dist (γ s) z| := by rw [abs_mul, abs_neg]
    have hfq : f q ≤ 0 := sub_nonpos.mpr (h_dy n k hk_le)
    calc f u ≤ f u - f q := by linarith
      _ ≤ |u - q| * (|t - s| * dist x y) + |u - q| * |dist (γ t) z - dist (γ s) z| := by
          dsimp only [f]; linarith
      _ ≤ |u - q| * C := by
          have : 0 ≤ |u - q| := abs_nonneg _
          nlinarith [show |t - s| * dist x y + |dist (γ t) z - dist (γ s) z| ≤ C by dsimp only [C]; linarith]
      _ ≤ (1 / (2 : ℝ) ^ n) * C := by gcongr
      _ = C / (2 : ℝ) ^ n := by ring
      _ ≤ ε := hn.le
  exact sub_nonpos.mp hf_le

/-- **Existence and uniqueness of the circumcenter** (Bruhat-Tits center lemma) for every
bounded nonempty subset `S ⊆ X` in a complete Bruhat-Tits space. -/
theorem circumcenter_exists_unique [CompleteSpace X] {S : Set X}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    ∃! c : X, ∀ x : X, sSup (dist c '' S) ≤ sSup (dist x '' S) := by
  let r : X → ℝ := fun x => sSup (dist x '' S)
  have hr_bdd : ∀ x : X, BddAbove (dist x '' S) := by
    intro x
    obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall x
    refine ⟨C, ?_⟩
    rintro d ⟨s, hs, rfl⟩
    rw [dist_comm]
    exact hC hs
  have hr_nonneg : ∀ x : X, 0 ≤ r x := by
    intro x
    obtain ⟨s, hs⟩ := hS_ne
    exact le_csSup (hr_bdd x) ⟨s, hs, rfl⟩ |>.trans' dist_nonneg
  have hr_lip : ∀ x y : X, |r x - r y| ≤ dist x y := by
    intro x y
    rw [abs_le]
    have hxy : r x ≤ r y + dist x y := by
      apply csSup_le (hS_ne.image _)
      rintro d ⟨s, hs, rfl⟩
      calc dist x s ≤ dist x y + dist y s := dist_triangle x y s
        _ ≤ dist x y + r y := by gcongr; exact le_csSup (hr_bdd y) ⟨s, hs, rfl⟩
        _ = r y + dist x y := by ring
    have hyx : r y ≤ r x + dist x y := by
      apply csSup_le (hS_ne.image _)
      rintro d ⟨s, hs, rfl⟩
      calc dist y s ≤ dist y x + dist x s := dist_triangle y x s
        _ ≤ dist x y + r x := by rw [dist_comm y x]; gcongr; exact le_csSup (hr_bdd x) ⟨s, hs, rfl⟩
        _ = r x + dist x y := by ring
    constructor <;> linarith
  have : Nonempty X := ⟨hS_ne.some⟩
  let R₀ : ℝ := sInf (range r)
  have hR₀_bdd : BddBelow (range r) := ⟨0, by rintro _ ⟨x, rfl⟩; exact hr_nonneg x⟩
  have hR₀_nonneg : 0 ≤ R₀ := le_csInf (range_nonempty r) (by rintro _ ⟨x, rfl⟩; exact hr_nonneg x)
  have hR₀_le : ∀ x : X, R₀ ≤ r x := fun x => csInf_le hR₀_bdd ⟨x, rfl⟩
  have h_mid_sq : ∀ x y : X, (1 / 4 : ℝ) * dist x y ^ 2 ≤
      (1 / 2 : ℝ) * r x ^ 2 + (1 / 2 : ℝ) * r y ^ 2 - R₀ ^ 2 := by
    intro x y
    obtain ⟨γ, hγ⟩ := BruhatTitsSpace.geodesic_exists x y
    let m := γ (1 / 2)
    have hm : IsMidpoint x y m := by
      have := isGeodesic_midpoint hγ (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
      simpa [m, hγ.1, hγ.2.1] using this
    have hrm_sq : r m ^ 2 ≤ (1 / 2 : ℝ) * r x ^ 2 + (1 / 2 : ℝ) * r y ^ 2 - (1 / 4 : ℝ) * dist x y ^ 2 := by
      let M : ℝ := (1 / 2 : ℝ) * r x ^ 2 + (1 / 2 : ℝ) * r y ^ 2 - (1 / 4 : ℝ) * dist x y ^ 2
      have h_pt : ∀ s ∈ S, dist m s ^ 2 ≤ M := by
        intro s hs
        have hcn := BruhatTitsSpace.cn_ineq x y m s hm
        have hxs2 : dist x s ^ 2 ≤ r x ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (le_csSup (hr_bdd x) ⟨s, hs, rfl⟩) 2
        have hys2 : dist y s ^ 2 ≤ r y ^ 2 :=
          pow_le_pow_left₀ dist_nonneg (le_csSup (hr_bdd y) ⟨s, hs, rfl⟩) 2
        dsimp only [M]
        linarith
      by_contra hlt
      push Not at hlt
      obtain ⟨s₀, hs₀⟩ := hS_ne
      have hM_nonneg : 0 ≤ M := le_trans (sq_nonneg _) (h_pt s₀ hs₀)
      have hrm_pos : 0 < r m := by
        by_contra hle
        push Not at hle
        have h0 : r m = 0 := le_antisymm hle (hr_nonneg m)
        rw [h0] at hlt
        dsimp only [M] at hM_nonneg
        linarith
      let ε : ℝ := (r m ^ 2 - M) / (2 * r m + 1)
      have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
      have hε_lt : ε < r m := by
        rw [div_lt_iff₀ (by positivity)]
        nlinarith [hM_nonneg]
      obtain ⟨d, ⟨s, hs, rfl⟩, hds⟩ :=
        exists_lt_of_lt_csSup (⟨dist m s₀, ⟨s₀, hs₀, rfl⟩⟩ : (dist m '' S).Nonempty)
          (sub_lt_self (r m) hε_pos)
      have h_nonneg : 0 ≤ r m - ε := sub_nonneg.mpr hε_lt.le
      have h_sq_lt : (r m - ε) ^ 2 < dist m s ^ 2 := pow_lt_pow_left₀ hds h_nonneg (by norm_num)
      have h_sq_ge : M < (r m - ε) ^ 2 := by
        have h2 : 2 * r m * ε < r m ^ 2 - M := by
          dsimp only [ε]
          rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
          have h_diff_pos : 0 < r m ^ 2 - M := sub_pos.mpr hlt
          nlinarith
        nlinarith [sq_nonneg ε]
      linarith [h_pt s hs]
    have hR₀_sq : R₀ ^ 2 ≤ r m ^ 2 := pow_le_pow_left₀ hR₀_nonneg (hR₀_le m) 2
    linarith
  have h_seq : ∀ n : ℕ, ∃ x : X, r x < R₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : R₀ < R₀ + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (range_nonempty r) hlt
    exact ⟨x, hx⟩
  choose seq hseq using h_seq
  have h_cauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, (8 * R₀ + 4) / ((N : ℝ) + 1) < (ε / 2) ^ 2 := by
      have hpos : 0 < (ε / 2) ^ 2 := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt ((8 * R₀ + 4) / (ε / 2) ^ 2)
      refine ⟨N, ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hpos] at hN
      nlinarith
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm1 : r (seq m) < R₀ + 1 / ((N : ℝ) + 1) := by
      have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      linarith [hseq m]
    have hn1 : r (seq n) < R₀ + 1 / ((N : ℝ) + 1) := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
      linarith [hseq n]
    have hmid := h_mid_sq (seq m) (seq n)
    have h_diff_sq : dist (seq m) (seq n) ^ 2 < 4 * ((R₀ + 1 / ((N : ℝ) + 1)) ^ 2 - R₀ ^ 2) := by
      have hm_sq : r (seq m) ^ 2 < (R₀ + 1 / ((N : ℝ) + 1)) ^ 2 :=
        sq_lt_sq' (by linarith [hr_nonneg (seq m), hR₀_nonneg, show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]) hm1
      have hn_sq : r (seq n) ^ 2 < (R₀ + 1 / ((N : ℝ) + 1)) ^ 2 :=
        sq_lt_sq' (by linarith [hr_nonneg (seq n), hR₀_nonneg, show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]) hn1
      linarith
    have h_alg : 4 * ((R₀ + 1 / ((N : ℝ) + 1)) ^ 2 - R₀ ^ 2) ≤ (8 * R₀ + 4) / ((N : ℝ) + 1) := by
      have h1 : (1 : ℝ) / ((N : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      have h2 : (1 / ((N : ℝ) + 1)) ^ 2 ≤ 1 / ((N : ℝ) + 1) := by
        nlinarith [show (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) by positivity]
      have h3 : (8 * R₀ + 4) * (1 / ((N : ℝ) + 1)) = (8 * R₀ + 4) / ((N : ℝ) + 1) := by ring
      nlinarith
    have h_lt : dist (seq m) (seq n) ^ 2 < (ε / 2) ^ 2 := lt_of_lt_of_le (lt_of_lt_of_le h_diff_sq h_alg) hN.le
    have h_dist : dist (seq m) (seq n) < ε / 2 := by
      by_contra hge
      push Not at hge
      have := pow_le_pow_left₀ (by positivity) hge 2
      linarith
    linarith
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete h_cauchy
  have hrc : r c = R₀ := by
    refine le_antisymm ?_ (hR₀_le c)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [Metric.tendsto_atTop] at hc
    obtain ⟨N, hN⟩ := hc (ε / 2) (half_pos hε)
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    let k := max N M
    have hkN : dist (seq k) c < ε / 2 := hN k (le_max_left N M)
    have h1 : r c ≤ r (seq k) + dist (seq k) c := by
      have := (abs_le.mp (hr_lip (seq k) c)).1
      linarith
    have h2 : 1 / ((k : ℝ) + 1) < ε / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have hkM : (M : ℝ) ≤ k := by exact_mod_cast le_max_right N M
      rw [div_lt_iff₀ hε] at hM
      nlinarith
    linarith [hseq k]
  refine ⟨c, fun x => by dsimp only [r] at hrc hR₀_le; rw [hrc]; exact hR₀_le x, fun c' hc' => ?_⟩
  have hrc' : r c' = R₀ := le_antisymm (hc' c |>.trans_eq hrc) (hR₀_le c')
  have hmid := h_mid_sq c c'
  rw [hrc, hrc'] at hmid
  have hsq : dist c' c ^ 2 ≤ 0 := by rw [dist_comm]; linarith
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

/-- **Contraction property of geodesics sharing an endpoint**:
for any `x, y, z : X` and geodesics `γ₁` (`x → z`), `γ₂` (`y → z`),
`dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x y` for all `t ∈ [0, 1]`. -/
theorem geodesic_homotopy_lipschitz {x y z : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesic x z γ₁) (hγ₂ : IsGeodesic y z γ₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x y := by
  have h_mid_half : ∀ a b c m₁ m₂ : X,
      IsMidpoint a c m₁ → IsMidpoint b c m₂ → dist m₁ m₂ ≤ (1 / 2 : ℝ) * dist a b := by
    intro a b c m₁ m₂ hm₁ hm₂
    have h1 := BruhatTitsSpace.cn_ineq a c m₁ m₂ hm₁
    have h2 := BruhatTitsSpace.cn_ineq b c m₂ a hm₂
    have h_cm₂ : dist c m₂ = dist b c / 2 := by rw [dist_comm]; exact hm₂.2
    have h_am₂ : dist a m₂ ^ 2 ≤ (1 / 2 : ℝ) * dist a b ^ 2 + (1 / 2 : ℝ) * dist a c ^ 2 -
        (1 / 4 : ℝ) * dist b c ^ 2 := by
      rw [dist_comm b a, dist_comm c a, dist_comm m₂ a] at h2
      exact h2
    rw [h_cm₂] at h1
    have hsq : dist m₁ m₂ ^ 2 ≤ ((1 / 2 : ℝ) * dist a b) ^ 2 := by
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  -- Dyadic induction for `dist (γ₁ (k / 2^n)) (γ₂ (k / 2^n)) ≤ (1 - k / 2^n) * dist x y`:
  have h_dy : ∀ n : ℕ, ∀ k : ℕ, k ≤ 2 ^ n →
      dist (γ₁ ((k : ℝ) / (2 : ℝ) ^ n)) (γ₂ ((k : ℝ) / (2 : ℝ) ^ n)) ≤
        (1 - (k : ℝ) / (2 : ℝ) ^ n) * dist x y := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simp [hγ₁.1, hγ₂.1]
      · simp [hγ₁.2.1, hγ₂.2.1]
    | succ n ih =>
      intro k hk
      by_cases heven : Even k
      · obtain ⟨m, rfl⟩ := heven
        have hm : m ≤ 2 ^ n := by omega
        have h_eq : ((m + m : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (m : ℝ) / (2 : ℝ) ^ n := by
          push_cast; rw [pow_succ]; ring
        rw [h_eq]
        exact ih m hm
      · have hodd : k % 2 = 1 := Nat.mod_two_ne_zero.mp (fun h => heven (Nat.even_iff.mpr h))
        let m := k / 2
        have hm1 : m ≤ 2 ^ n := by omega
        have hm2 : m + 1 ≤ 2 ^ n := by omega
        let q1 : ℝ := (m : ℝ) / (2 : ℝ) ^ n
        let q2 : ℝ := ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n
        have hq1_mem : q1 ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm1) (by positivity)⟩
        have hq2_mem : q2 ∈ Icc (0 : ℝ) 1 :=
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hm2) (by positivity)⟩
        have h_mid_arg : (k : ℝ) / (2 : ℝ) ^ (n + 1) = (q1 + q2) / 2 := by
          have hk_eq : k = 2 * m + 1 := by omega
          dsimp only [q1, q2]; rw [hk_eq]; push_cast; rw [pow_succ]; ring
        rw [h_mid_arg]
        have hm₁ := isGeodesic_midpoint hγ₁ hq1_mem hq2_mem
        have hm₂ := isGeodesic_midpoint hγ₂ hq1_mem hq2_mem
        obtain ⟨γ', hγ'⟩ := BruhatTitsSpace.geodesic_exists (γ₂ q1) (γ₁ q2)
        let m' := γ' (1 / 2)
        have hm' : IsMidpoint (γ₂ q1) (γ₁ q2) m' := by
          have := isGeodesic_midpoint hγ' (by norm_num : (0 : ℝ) ∈ Icc 0 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1)
          simpa [m', hγ'.1, hγ'.2.1] using this
        have hd1 : dist (γ₁ ((q1 + q2) / 2)) m' ≤ (1 / 2 : ℝ) * dist (γ₁ q1) (γ₂ q1) :=
          h_mid_half (γ₁ q1) (γ₂ q1) (γ₁ q2) (γ₁ ((q1 + q2) / 2)) m' hm₁ hm'
        have hm'₂ : IsMidpoint (γ₁ q2) (γ₂ q1) m' :=
          ⟨by rw [dist_comm, dist_comm (γ₁ q2) (γ₂ q1)]; exact hm'.2,
           by rw [dist_comm m' (γ₂ q1), dist_comm (γ₁ q2) (γ₂ q1)]; exact hm'.1⟩
        have hm₂' : IsMidpoint (γ₂ q2) (γ₂ q1) (γ₂ ((q1 + q2) / 2)) :=
          ⟨by rw [dist_comm, dist_comm (γ₂ q2) (γ₂ q1)]; exact hm₂.2,
           by rw [dist_comm (γ₂ ((q1 + q2) / 2)) (γ₂ q1), dist_comm (γ₂ q2) (γ₂ q1)]; exact hm₂.1⟩
        have hd2 : dist m' (γ₂ ((q1 + q2) / 2)) ≤ (1 / 2 : ℝ) * dist (γ₁ q2) (γ₂ q2) :=
          h_mid_half (γ₁ q2) (γ₂ q2) (γ₂ q1) m' (γ₂ ((q1 + q2) / 2)) hm'₂ hm₂'
        have htri := dist_triangle (γ₁ ((q1 + q2) / 2)) m' (γ₂ ((q1 + q2) / 2))
        have h1 := ih m hm1
        have h2 := ih (m + 1) hm2
        have h_sum : (1 / 2 : ℝ) * ((1 - q1) * dist x y) + (1 / 2 : ℝ) * ((1 - q2) * dist x y) =
            (1 - (q1 + q2) / 2) * dist x y := by ring
        linarith
  -- Pass to arbitrary `t ∈ [0, 1]` by density of dyadics:
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let C : ℝ := dist x z + dist y z + dist x y + 1
  obtain ⟨n, k, hk_le, hn, h_close⟩ := exists_dyadic_approx ht (by positivity : 0 < C) hε
  let q : ℝ := (k : ℝ) / (2 : ℝ) ^ n
  have hq_mem : q ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk_le) (by positivity)⟩
  have htri := dist_triangle4 (γ₁ t) (γ₁ q) (γ₂ q) (γ₂ t)
  rw [hγ₁.2.2 t ht q hq_mem, hγ₂.2.2 q hq_mem t ht, abs_sub_comm q t] at htri
  have hq_le := h_dy n k hk_le
  have h_diff_t : (1 - q) * dist x y ≤ (1 - t) * dist x y + |t - q| * dist x y := by
    have h1 : t - q ≤ |t - q| := le_abs_self _
    have h2 := mul_le_mul_of_nonneg_right h1 (dist_nonneg (x := x) (y := y))
    ring_nf at h2 ⊢
    linarith
  calc dist (γ₁ t) (γ₂ t)
      ≤ |t - q| * dist x z + (1 - q) * dist x y + |t - q| * dist y z := by linarith [hq_le]
    _ ≤ (1 - t) * dist x y + |t - q| * dist x z + |t - q| * dist x y + |t - q| * dist y z := by
        have h_add := add_le_add_right (add_le_add_left h_diff_t (|t - q| * dist x z)) (|t - q| * dist y z)
        linarith [h_add]
    _ ≤ (1 - t) * dist x y + |t - q| * C := by
        have : 0 ≤ |t - q| := abs_nonneg _
        dsimp only [C]; nlinarith
    _ ≤ (1 - t) * dist x y + (1 / (2 : ℝ) ^ n) * C := by gcongr
    _ = (1 - t) * dist x y + C / (2 : ℝ) ^ n := by ring
    _ ≤ (1 - t) * dist x y + ε := by linarith

/-- **Global contractibility** of any Bruhat-Tits / CAT(0) space `X` to any basepoint `x₀ : X`
via a continuous homotopy `H : unitInterval × X → X` with `H (0, x) = x` and `H (1, x) = x₀`. -/
theorem contractible_to_basepoint (x₀ : X) :
    ∃ H : unitInterval × X → X,
      Continuous H ∧ (∀ x : X, H (0, x) = x) ∧ (∀ x : X, H (1, x) = x₀) := by
  let γ : X → ℝ → X := fun x => Classical.choose (BruhatTitsSpace.geodesic_exists x x₀)
  have hγ : ∀ x : X, IsGeodesic x x₀ (γ x) := fun x =>
    Classical.choose_spec (BruhatTitsSpace.geodesic_exists x x₀)
  refine ⟨fun p => γ p.2 (p.1 : ℝ), ?_, fun x => (hγ x).1, fun x => (hγ x).2.1⟩
  rw [Metric.continuous_iff]
  rintro ⟨t, x⟩ ε hε
  let δ := min (ε / (2 * (dist x x₀ + 1))) (ε / 2)
  have hδ : 0 < δ := lt_min (div_pos hε (by positivity)) (half_pos hε)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨s, y⟩ hdist
  have hts : dist s t < δ := lt_of_le_of_lt (le_max_left _ _) hdist
  have hxy : dist y x < δ := lt_of_le_of_lt (le_max_right _ _) hdist
  have hs_mem : (s : ℝ) ∈ Icc (0 : ℝ) 1 := s.2
  have ht_mem : (t : ℝ) ∈ Icc (0 : ℝ) 1 := t.2
  have h1 : dist (γ y (s : ℝ)) (γ x (s : ℝ)) ≤ (1 - (s : ℝ)) * dist y x :=
    geodesic_homotopy_lipschitz (hγ y) (hγ x) hs_mem
  have h2 : dist (γ x (s : ℝ)) (γ x (t : ℝ)) = |(s : ℝ) - (t : ℝ)| * dist x x₀ :=
    (hγ x).2.2 (s : ℝ) hs_mem (t : ℝ) ht_mem
  have h3 : (1 - (s : ℝ)) * dist y x < ε / 2 := by
    have h1s : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr hs_mem.2
    have h1s' : 1 - (s : ℝ) ≤ 1 := by linarith [hs_mem.1]
    have hlt : dist y x < ε / 2 := lt_of_lt_of_le hxy (min_le_right _ _)
    nlinarith [dist_nonneg (x := y) (y := x)]
  have h4 : |(s : ℝ) - (t : ℝ)| * dist x x₀ < ε / 2 := by
    have hst' : |(s : ℝ) - (t : ℝ)| < ε / (2 * (dist x x₀ + 1)) := by
      rw [← Real.dist_eq]
      exact lt_of_lt_of_le hts (min_le_left _ _)
    have hmul : |(s : ℝ) - (t : ℝ)| * dist x x₀ < (ε / (2 * (dist x x₀ + 1))) * (dist x x₀ + 1) := by
      nlinarith [abs_nonneg ((s : ℝ) - (t : ℝ)), dist_nonneg (x := x) (y := x₀)]
    have h_eq : (ε / (2 * (dist x x₀ + 1))) * (dist x x₀ + 1) = ε / 2 := by
      field_simp [show dist x x₀ + 1 ≠ 0 by positivity]
    linarith
  calc dist (γ y (s : ℝ)) (γ x (t : ℝ))
      ≤ dist (γ y (s : ℝ)) (γ x (s : ℝ)) + dist (γ x (s : ℝ)) (γ x (t : ℝ)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

end Basic

end CartanHadamard
