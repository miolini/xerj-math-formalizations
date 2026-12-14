module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Schwartz Kernel Theorem on Rapidly Decreasing Sequences `s(ℕ)`

Formalization of the Schwartz kernel theorem on the nuclear Fréchet sequence space `s(ℕ)`
of rapidly decreasing sequences:

1. `RapidSeq` (`s(ℕ)`): real sequences `a : ℕ → ℝ` such that
   `seminorm p a := ∑' n, (1 + n)^p * |a n| < ∞` for all `p : ℕ`.
2. **Kernel representation & uniqueness** (`schwartz_kernel_theorem`):
   any bilinear functional `B : RapidSeq →ₗ[ℝ] RapidSeq →ₗ[ℝ] ℝ` bounded by a pair of
   Schwartz seminorms `|B a b| ≤ C * seminorm p a * seminorm q b` is uniquely represented by
   the tempered double-sequence kernel `K m n := B (basisVec m) (basisVec n)` satisfying
   the polynomial growth bound `|K m n| ≤ C * (1 + m)^p * (1 + n)^q`, via the absolutely
   convergent series `B a b = ∑' m, ∑' n, K m n * a.toFun m * b.toFun n`.
3. **Converse** (`ofTemperedKernel`):
   every tempered double sequence `K : ℕ × ℕ → ℝ` with `|K m n| ≤ C * (1 + m)^p * (1 + n)^q`
   defines a continuous bilinear functional on `RapidSeq × RapidSeq` with
   `|B a b| ≤ C * seminorm p a * seminorm q b`.
-/

@[expose] public section

namespace SchwartzKernel

open Filter
open scoped Topology

/-- The nuclear sequence space `s(ℕ)` of rapidly decreasing real sequences. -/
@[ext]
structure RapidSeq where
  toFun : ℕ → ℝ
  rapid : ∀ p : ℕ, Summable fun n : ℕ => ((1 : ℝ) + n) ^ p * |toFun n|

namespace RapidSeq

instance : Zero RapidSeq where
  zero := ⟨0, fun p => by simp [summable_zero]⟩

instance : Neg RapidSeq where
  neg a := ⟨fun n => -a.toFun n, fun p => by simpa [abs_neg] using a.rapid p⟩

instance : Add RapidSeq where
  add a b := ⟨fun n => a.toFun n + b.toFun n, fun p => by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (abs_nonneg _))
      (fun n => ?_)
      ((a.rapid p).add (b.rapid p))
    calc ((1 : ℝ) + n) ^ p * |a.toFun n + b.toFun n|
        ≤ ((1 : ℝ) + n) ^ p * (|a.toFun n| + |b.toFun n|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
      _ = ((1 : ℝ) + n) ^ p * |a.toFun n| + ((1 : ℝ) + n) ^ p * |b.toFun n| := by ring⟩

instance : Sub RapidSeq where
  sub a b := ⟨fun n => a.toFun n - b.toFun n, fun p => by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (by positivity) (abs_nonneg _))
      (fun n => ?_)
      ((a.rapid p).add (b.rapid p))
    calc ((1 : ℝ) + n) ^ p * |a.toFun n - b.toFun n|
        ≤ ((1 : ℝ) + n) ^ p * (|a.toFun n| + |b.toFun n|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ = ((1 : ℝ) + n) ^ p * |a.toFun n| + ((1 : ℝ) + n) ^ p * |b.toFun n| := by ring⟩

instance : SMul ℝ RapidSeq where
  smul c a := ⟨fun n => c * a.toFun n, fun p => by
    have := (a.rapid p).mul_left |c|
    refine this.congr fun n => ?_
    rw [abs_mul]
    ring⟩

@[simp] lemma zero_toFun (n : ℕ) : (0 : RapidSeq).toFun n = 0 := rfl
@[simp] lemma neg_toFun (a : RapidSeq) (n : ℕ) : (-a).toFun n = -a.toFun n := rfl
@[simp] lemma add_toFun (a b : RapidSeq) (n : ℕ) : (a + b).toFun n = a.toFun n + b.toFun n := rfl
@[simp] lemma sub_toFun (a b : RapidSeq) (n : ℕ) : (a - b).toFun n = a.toFun n - b.toFun n := rfl
@[simp] lemma smul_toFun (c : ℝ) (a : RapidSeq) (n : ℕ) : (c • a).toFun n = c * a.toFun n := rfl

instance : AddCommGroup RapidSeq where
  add_assoc a b c := by ext n; simp [add_assoc]
  zero_add a := by ext n; simp
  add_zero a := by ext n; simp
  neg_add_cancel a := by ext n; simp
  add_comm a b := by ext n; simp [add_comm]
  sub_eq_add_neg a b := by ext n; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ RapidSeq where
  one_smul a := by ext n; simp
  mul_smul c d a := by ext n; simp [mul_assoc]
  smul_zero c := by ext n; simp
  smul_add c a b := by ext n; simp [mul_add]
  add_smul c d a := by ext n; simp [add_mul]
  zero_smul a := by ext n; simp

/-- Standard basis sequence `δ_k` (`1` at `k`, `0` elsewhere). -/
def basisVec (k : ℕ) : RapidSeq where
  toFun n := if n = k then 1 else 0
  rapid p := by
    refine summable_of_ne_finset_zero (s := {k}) fun n hn => ?_
    simp [Finset.mem_singleton.not.mp hn]

@[simp] lemma basisVec_apply (k n : ℕ) : (basisVec k).toFun n = if n = k then 1 else 0 := rfl

/-- The `p`-th Schwartz seminorm `‖a‖_p = ∑' n, (1 + n)^p * |a n|`. -/
noncomputable def seminorm (p : ℕ) (a : RapidSeq) : ℝ :=
  ∑' n : ℕ, ((1 : ℝ) + n) ^ p * |a.toFun n|

lemma seminorm_nonneg (p : ℕ) (a : RapidSeq) : 0 ≤ seminorm p a :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (abs_nonneg _)

@[simp] lemma seminorm_basisVec (p k : ℕ) :
    seminorm p (basisVec k) = ((1 : ℝ) + k) ^ p := by
  unfold seminorm
  rw [tsum_eq_single k]
  · simp
  · intro n hn
    simp [hn]

/-- Finite truncation `trunc a M = ∑ m ∈ Finset.range M, a m • δ_m`. -/
def trunc (a : RapidSeq) (M : ℕ) : RapidSeq :=
  ∑ m ∈ Finset.range M, a.toFun m • basisVec m

lemma trunc_toFun (a : RapidSeq) (M n : ℕ) :
    (trunc a M).toFun n = if n < M then a.toFun n else 0 := by
  unfold trunc
  have hsum : ∀ s : Finset ℕ, (∑ m ∈ s, a.toFun m • basisVec m).toFun n =
      ∑ m ∈ s, a.toFun m * (basisVec m).toFun n := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk, add_toFun, smul_toFun, ih]
  rw [hsum]
  by_cases hn : n < M
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      simp [Ne.symm hmn]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hn) hnot
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm => ?_
    have hne : n ≠ m := by
      have := Finset.mem_range.mp hm
      omega
    simp [hne]

lemma seminorm_trunc_le (p : ℕ) (a : RapidSeq) (M : ℕ) :
    seminorm p (trunc a M) ≤ seminorm p a := by
  refine ((trunc a M).rapid p).tsum_le_tsum (fun n => ?_) (a.rapid p)
  rw [trunc_toFun]
  split_ifs
  · exact le_rfl
  · simp only [abs_zero, mul_zero]
    exact mul_nonneg (by positivity) (abs_nonneg _)

/-- `trunc a M → a` in every Schwartz seminorm as `M → ∞`. -/
lemma tendsto_seminorm_sub_trunc (p : ℕ) (a : RapidSeq) :
    Tendsto (fun M : ℕ => seminorm p (a - trunc a M)) atTop (𝓝 0) := by
  have heq : ∀ M : ℕ, seminorm p (a - trunc a M) =
      (∑' n : ℕ, ((1 : ℝ) + n) ^ p * |a.toFun n|) -
        ∑ n ∈ Finset.range M, ((1 : ℝ) + n) ^ p * |a.toFun n| := by
    intro M
    have hsub : (fun n : ℕ => ((1 : ℝ) + n) ^ p * |(a - trunc a M).toFun n|) =
        fun n : ℕ => (((1 : ℝ) + n) ^ p * |a.toFun n|) -
          if n < M then ((1 : ℝ) + n) ^ p * |a.toFun n| else 0 := by
      ext n
      rw [sub_toFun, trunc_toFun]
      split_ifs <;> simp
    have hfin_sum : Summable (fun n : ℕ => if n < M then ((1 : ℝ) + n) ^ p * |a.toFun n| else 0) :=
      summable_of_ne_finset_zero (s := Finset.range M) fun n hn => by
        simp [Finset.mem_range.not.mp hn]
    have hfin_val : (∑' n : ℕ, if n < M then ((1 : ℝ) + n) ^ p * |a.toFun n| else 0) =
        ∑ n ∈ Finset.range M, ((1 : ℝ) + n) ^ p * |a.toFun n| := by
      rw [tsum_eq_sum (s := Finset.range M) fun n hn => by simp [Finset.mem_range.not.mp hn]]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [Finset.mem_range.mp hn]
    unfold seminorm
    rw [hsub, (a.rapid p).tsum_sub hfin_sum, hfin_val]
  simp_rw [heq]
  have hlim := (a.rapid p).hasSum.tendsto_sum_nat
  simpa using (tendsto_const_nhds (x := ∑' n : ℕ, ((1 : ℝ) + n) ^ p * |a.toFun n|)).sub hlim

end RapidSeq

section KernelTheorem

open RapidSeq

/-- Polynomial growth bound for the kernel `K m n = B (δ_m, δ_n)`. -/
theorem schwartz_kernel_growth
    (B : RapidSeq →ₗ[ℝ] RapidSeq →ₗ[ℝ] ℝ)
    {C : ℝ} {p q : ℕ}
    (hB : ∀ a b : RapidSeq, |B a b| ≤ C * seminorm p a * seminorm q b) :
    ∀ m n : ℕ, |B (basisVec m) (basisVec n)| ≤
      C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q := by
  intro m n
  have h := hB (basisVec m) (basisVec n)
  simpa only [seminorm_basisVec] using h

/-- Absolute summability of `K m n * a m * b n` over `ℕ × ℕ` for any tempered kernel `K`. -/
theorem schwartz_kernel_summable
    (K : ℕ → ℕ → ℝ) {C : ℝ} {p q : ℕ}
    (hK : ∀ m n : ℕ, |K m n| ≤ C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q)
    (a b : RapidSeq) :
    Summable (fun x : ℕ × ℕ => K x.1 x.2 * a.toFun x.1 * b.toFun x.2) := by
  have hC : 0 ≤ C := by
    have := hK 0 0
    simp only [Nat.cast_zero, add_zero, one_pow, mul_one] at this
    exact (abs_nonneg _).trans this
  refine Summable.of_norm ?_
  have hprod : Summable fun x : ℕ × ℕ =>
      (C * (((1 : ℝ) + x.1) ^ p * |a.toFun x.1|)) * (((1 : ℝ) + x.2) ^ q * |b.toFun x.2|) :=
    Summable.mul_of_nonneg ((a.rapid p).mul_left C) (b.rapid q)
      (fun _ => mul_nonneg hC (mul_nonneg (by positivity) (abs_nonneg _)))
      (fun _ => mul_nonneg (by positivity) (abs_nonneg _))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hprod
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  calc |K x.1 x.2| * |a.toFun x.1| * |b.toFun x.2|
      ≤ (C * ((1 : ℝ) + x.1) ^ p * ((1 : ℝ) + x.2) ^ q) * |a.toFun x.1| * |b.toFun x.2| := by
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (hK x.1 x.2) (abs_nonneg _)
    _ = C * (((1 : ℝ) + x.1) ^ p * |a.toFun x.1|) * (((1 : ℝ) + x.2) ^ q * |b.toFun x.2|) := by
        ring

private lemma tsum_prod_eq {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' m : ℕ, ∑' n : ℕ, f (m, n)) = ∑' x : ℕ × ℕ, f x :=
  (hf.tsum_prod' fun _ => hf.comp_injective fun _ _ h => (Prod.mk.inj h).2).symm

/-- **Schwartz Kernel Theorem (Representation and Uniqueness)**:
every continuous bilinear functional `B : s(ℕ) × s(ℕ) → ℝ` satisfying
`|B a b| ≤ C * seminorm p a * seminorm q b` is uniquely represented by the tempered
double-sequence kernel `K m n := B (basisVec m) (basisVec n)` with
`|K m n| ≤ C * (1 + m)^p * (1 + n)^q`, via the absolutely convergent series
`B a b = ∑' m, ∑' n, K m n * a.toFun m * b.toFun n`. -/
theorem schwartz_kernel_theorem
    (B : RapidSeq →ₗ[ℝ] RapidSeq →ₗ[ℝ] ℝ)
    {C : ℝ} (hC : 0 ≤ C) {p q : ℕ}
    (hB : ∀ a b : RapidSeq, |B a b| ≤ C * seminorm p a * seminorm q b) :
    ∃! K : ℕ → ℕ → ℝ,
      (∀ m n : ℕ, |K m n| ≤ C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q) ∧
      (∀ a b : RapidSeq, B a b = ∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * b.toFun n) := by
  let K : ℕ → ℕ → ℝ := fun m n => B (basisVec m) (basisVec n)
  have hK_growth : ∀ m n : ℕ, |K m n| ≤ C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q :=
    schwartz_kernel_growth B hB
  refine ⟨K, ⟨hK_growth, ?_⟩, ?_⟩
  · intro a b
    have hsum_MN : ∀ M N : ℕ,
        B (trunc a M) (trunc b N) =
          ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range N, K m n * a.toFun m * b.toFun n := by
      intro M N
      unfold trunc
      simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply, map_smul, LinearMap.smul_apply,
        smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      dsimp [K]
      ring
    -- Show `B (trunc a M) (trunc b M) → B a b` as `M → ∞`
    have hlim_B : Tendsto (fun M : ℕ => B (trunc a M) (trunc b M)) atTop (𝓝 (B a b)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hconv_a := Metric.tendsto_atTop.mp (tendsto_seminorm_sub_trunc p a)
      have hconv_b := Metric.tendsto_atTop.mp (tendsto_seminorm_sub_trunc q b)
      let D : ℝ := C * (seminorm p a + seminorm q b + 1)
      have hD_pos : 0 < D + 1 := by
        have := seminorm_nonneg p a
        have := seminorm_nonneg q b
        positivity
      obtain ⟨M₁, hM₁⟩ := hconv_a (ε / (2 * (D + 1))) (by positivity)
      obtain ⟨M₂, hM₂⟩ := hconv_b (ε / (2 * (D + 1))) (by positivity)
      refine ⟨max M₁ M₂, fun M hM => ?_⟩
      have ha_err : seminorm p (a - trunc a M) < ε / (2 * (D + 1)) := by
        have := hM₁ M (le_trans (le_max_left _ _) hM)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg _ _)] at this
      have hb_err : seminorm q (b - trunc b M) < ε / (2 * (D + 1)) := by
        have := hM₂ M (le_trans (le_max_right _ _) hM)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (seminorm_nonneg _ _)] at this
      have hdiff : B (trunc a M) (trunc b M) - B a b =
          -(B (a - trunc a M) (trunc b M) + B a (b - trunc b M)) := by
        have h1 : B a b - B (trunc a M) (trunc b M) =
            B (a - trunc a M) (trunc b M) + B a (b - trunc b M) := by
          simp only [map_sub, LinearMap.sub_apply]
          ring
        linarith
      rw [Real.dist_eq, hdiff, abs_neg]
      have h1 := hB (a - trunc a M) (trunc b M)
      have h2 := hB a (b - trunc b M)
      have htb : seminorm q (trunc b M) ≤ seminorm q b := seminorm_trunc_le q b M
      have h1' : |B (a - trunc a M) (trunc b M)| ≤
          (C * seminorm q b) * seminorm p (a - trunc a M) := by
        calc |B (a - trunc a M) (trunc b M)|
            ≤ C * seminorm p (a - trunc a M) * seminorm q (trunc b M) := h1
          _ ≤ C * seminorm p (a - trunc a M) * seminorm q b :=
              mul_le_mul_of_nonneg_left htb (mul_nonneg hC (seminorm_nonneg _ _))
          _ = (C * seminorm q b) * seminorm p (a - trunc a M) := by ring
      have h2' : |B a (b - trunc b M)| ≤ (C * seminorm p a) * seminorm q (b - trunc b M) := by
        linarith
      have hle_D1 : C * seminorm q b ≤ D := by
        have := seminorm_nonneg p a
        have := seminorm_nonneg q b
        dsimp [D]
        nlinarith
      have hle_D2 : C * seminorm p a ≤ D := by
        have := seminorm_nonneg p a
        have := seminorm_nonneg q b
        dsimp [D]
        nlinarith
      calc |B (a - trunc a M) (trunc b M) + B a (b - trunc b M)|
          ≤ |B (a - trunc a M) (trunc b M)| + |B a (b - trunc b M)| := abs_add_le _ _
        _ ≤ D * seminorm p (a - trunc a M) + D * seminorm q (b - trunc b M) :=
            add_le_add (h1'.trans (mul_le_mul_of_nonneg_right hle_D1 (seminorm_nonneg _ _)))
              (h2'.trans (mul_le_mul_of_nonneg_right hle_D2 (seminorm_nonneg _ _)))
        _ < (D + 1) * (ε / (2 * (D + 1))) + (D + 1) * (ε / (2 * (D + 1))) := by
            have hD0 : 0 ≤ D := by
              have := seminorm_nonneg p a; have := seminorm_nonneg q b; dsimp [D]; positivity
            have hlt1 : D * seminorm p (a - trunc a M) < (D + 1) * (ε / (2 * (D + 1))) :=
              mul_lt_mul_of_nonneg_of_pos' (by linarith) ha_err (seminorm_nonneg _ _) hD_pos
            have hlt2 : D * seminorm q (b - trunc b M) < (D + 1) * (ε / (2 * (D + 1))) :=
              mul_lt_mul_of_nonneg_of_pos' (by linarith) hb_err (seminorm_nonneg _ _) hD_pos
            exact add_lt_add hlt1 hlt2
        _ = ε := by field_simp [hD_pos.ne']; ring
    -- Show `∑_{m<M} ∑_{n<M} K m n * a m * b n → ∑' m, ∑' n, K m n * a m * b n`
    have hsum_all := schwartz_kernel_summable K hK_growth a b
    have hlim_S : Tendsto (fun M : ℕ =>
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, K m n * a.toFun m * b.toFun n)
        atTop (𝓝 (∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * b.toFun n)) := by
      have hprod_eq : (∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * b.toFun n) =
          ∑' x : ℕ × ℕ, K x.1 x.2 * a.toFun x.1 * b.toFun x.2 :=
        tsum_prod_eq hsum_all
      rw [hprod_eq]
      have hrect : ∀ M : ℕ,
          (∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, K m n * a.toFun m * b.toFun n) =
            ∑ x ∈ Finset.range M ×ˢ Finset.range M, K x.1 x.2 * a.toFun x.1 * b.toFun x.2 := by
        intro M
        rw [Finset.sum_product]
      simp_rw [hrect]
      have hcov : Tendsto (fun M : ℕ => Finset.range M ×ˢ Finset.range M) atTop atTop := by
        simp only [Filter.tendsto_atTop, Filter.eventually_atTop]
        intro s
        obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x ∈ s, x.1 < N ∧ x.2 < N := by
          refine ⟨(s.sup fun x => max x.1 x.2) + 1, fun x hx => ?_⟩
          have hle : max x.1 x.2 ≤ s.sup (fun x : ℕ × ℕ => max x.1 x.2) :=
            Finset.le_sup (f := fun x : ℕ × ℕ => max x.1 x.2) hx
          exact ⟨by omega, by omega⟩
        refine ⟨N, fun M hM => ?_⟩
        intro x hx
        have h1 := hN x hx
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      exact hsum_all.hasSum.comp hcov
    have hB_eq : ∀ M : ℕ, B (trunc a M) (trunc b M) =
        ∑ m ∈ Finset.range M, ∑ n ∈ Finset.range M, K m n * a.toFun m * b.toFun n :=
      fun M => hsum_MN M M
    simp_rw [hB_eq] at hlim_B
    exact tendsto_nhds_unique hlim_B hlim_S
  · rintro K' ⟨_, hK'_rep⟩
    ext m n
    have heq := hK'_rep (basisVec m) (basisVec n)
    dsimp [K]
    rw [heq]
    have hterm : ∀ i j : ℕ, K' i j * (basisVec m).toFun i * (basisVec n).toFun j =
        if i = m ∧ j = n then K' m n else 0 := by
      intro i j
      by_cases hi : i = m <;> by_cases hj : j = n <;> simp [hi, hj]
    simp_rw [hterm]
    rw [tsum_eq_single m]
    · simp
    · intro i hi
      simp [hi]

/-- **Converse of the Schwartz Kernel Theorem**:
every tempered double sequence `K : ℕ → ℕ → ℝ` with `|K m n| ≤ C * (1 + m)^p * (1 + n)^q`
defines a continuous bilinear functional `B : RapidSeq →ₗ[ℝ] RapidSeq →ₗ[ℝ] ℝ` satisfying
`|B a b| ≤ C * seminorm p a * seminorm q b`. -/
noncomputable def ofTemperedKernel
    (K : ℕ → ℕ → ℝ) {C : ℝ} (_hC : 0 ≤ C) {p q : ℕ}
    (hK : ∀ m n : ℕ, |K m n| ≤ C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q) :
    RapidSeq →ₗ[ℝ] RapidSeq →ₗ[ℝ] ℝ where
  toFun a :=
    { toFun := fun b => ∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * b.toFun n
      map_add' := fun b₁ b₂ => by
        have h1 := schwartz_kernel_summable K hK a b₁
        have h2 := schwartz_kernel_summable K hK a b₂
        have hsum : (∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * (b₁ + b₂).toFun n) =
            ∑' x : ℕ × ℕ, (K x.1 x.2 * a.toFun x.1 * b₁.toFun x.2 +
              K x.1 x.2 * a.toFun x.1 * b₂.toFun x.2) := by
          rw [tsum_prod_eq (schwartz_kernel_summable K hK a (b₁ + b₂))]
          congr 1; ext x; simp [mul_add]
        rw [hsum, h1.tsum_add h2, ← tsum_prod_eq h1, ← tsum_prod_eq h2]
      map_smul' := fun c b => by
        have h1 := schwartz_kernel_summable K hK a b
        have hsmul : (∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * (c • b).toFun n) =
            ∑' x : ℕ × ℕ, c * (K x.1 x.2 * a.toFun x.1 * b.toFun x.2) := by
          rw [tsum_prod_eq (schwartz_kernel_summable K hK a (c • b))]
          congr 1; ext x; simp; ring
        rw [hsmul, tsum_mul_left, ← tsum_prod_eq h1]
        rfl }
  map_add' a₁ a₂ := by
    ext b
    have h1 := schwartz_kernel_summable K hK a₁ b
    have h2 := schwartz_kernel_summable K hK a₂ b
    have hsum : (∑' m : ℕ, ∑' n : ℕ, K m n * (a₁ + a₂).toFun m * b.toFun n) =
        ∑' x : ℕ × ℕ, (K x.1 x.2 * a₁.toFun x.1 * b.toFun x.2 +
          K x.1 x.2 * a₂.toFun x.1 * b.toFun x.2) := by
      rw [tsum_prod_eq (schwartz_kernel_summable K hK (a₁ + a₂) b)]
      congr 1; ext x; simp [mul_add, add_mul]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [hsum, h1.tsum_add h2, ← tsum_prod_eq h1, ← tsum_prod_eq h2]
  map_smul' c a := by
    ext b
    have h1 := schwartz_kernel_summable K hK a b
    have hsmul : (∑' m : ℕ, ∑' n : ℕ, K m n * (c • a).toFun m * b.toFun n) =
        ∑' x : ℕ × ℕ, c * (K x.1 x.2 * a.toFun x.1 * b.toFun x.2) := by
      rw [tsum_prod_eq (schwartz_kernel_summable K hK (c • a) b)]
      congr 1; ext x; simp; ring
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul]
    rw [hsmul, tsum_mul_left, ← tsum_prod_eq h1]
    rfl

@[simp]
lemma ofTemperedKernel_apply
    (K : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) {p q : ℕ}
    (hK : ∀ m n : ℕ, |K m n| ≤ C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q)
    (a b : RapidSeq) :
    ofTemperedKernel K hC hK a b = ∑' m : ℕ, ∑' n : ℕ, K m n * a.toFun m * b.toFun n := rfl

theorem ofTemperedKernel_bound
    (K : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) {p q : ℕ}
    (hK : ∀ m n : ℕ, |K m n| ≤ C * ((1 : ℝ) + m) ^ p * ((1 : ℝ) + n) ^ q)
    (a b : RapidSeq) :
    |ofTemperedKernel K hC hK a b| ≤ C * seminorm p a * seminorm q b := by
  rw [ofTemperedKernel_apply]
  have hsum := schwartz_kernel_summable K hK a b
  rw [tsum_prod_eq hsum]
  let f : ℕ → ℝ := fun m => C * (((1 : ℝ) + m) ^ p * |a.toFun m|)
  let g : ℕ → ℝ := fun n => ((1 : ℝ) + n) ^ q * |b.toFun n|
  have hf : Summable f := (a.rapid p).mul_left C
  have hg : Summable g := b.rapid q
  have hprod : Summable fun x : ℕ × ℕ => f x.1 * g x.2 :=
    Summable.mul_of_nonneg hf hg
      (fun _ => mul_nonneg hC (mul_nonneg (by positivity) (abs_nonneg _)))
      (fun _ => mul_nonneg (by positivity) (abs_nonneg _))
  have hle : ∀ x : ℕ × ℕ, ‖K x.1 x.2 * a.toFun x.1 * b.toFun x.2‖ ≤ f x.1 * g x.2 := by
    intro x
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |K x.1 x.2| * |a.toFun x.1| * |b.toFun x.2|
        ≤ (C * ((1 : ℝ) + x.1) ^ p * ((1 : ℝ) + x.2) ^ q) * |a.toFun x.1| * |b.toFun x.2| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_mul_of_nonneg_right (hK x.1 x.2) (abs_nonneg _)
      _ = f x.1 * g x.2 := by
          dsimp [f, g]
          ring
  have hsum_norm : Summable fun x : ℕ × ℕ => ‖K x.1 x.2 * a.toFun x.1 * b.toFun x.2‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hprod
  have hf_norm : Summable fun m : ℕ => ‖f m‖ :=
    hf.congr fun m => (Real.norm_of_nonneg
      (mul_nonneg hC (mul_nonneg (by positivity) (abs_nonneg (a.toFun m))))).symm
  have hg_norm : Summable fun n : ℕ => ‖g n‖ :=
    hg.congr fun n => (Real.norm_of_nonneg
      (mul_nonneg (by positivity) (abs_nonneg (b.toFun n)))).symm
  rw [← Real.norm_eq_abs]
  calc ‖∑' x : ℕ × ℕ, K x.1 x.2 * a.toFun x.1 * b.toFun x.2‖
      ≤ ∑' x : ℕ × ℕ, ‖K x.1 x.2 * a.toFun x.1 * b.toFun x.2‖ :=
        norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' x : ℕ × ℕ, f x.1 * g x.2 :=
        hsum_norm.tsum_le_tsum hle hprod
    _ = (∑' m : ℕ, f m) * (∑' n : ℕ, g n) :=
        (tsum_mul_tsum_of_summable_norm hf_norm hg_norm).symm
    _ = C * seminorm p a * seminorm q b := by
        dsimp [f, g, seminorm]
        rw [tsum_mul_left, mul_assoc]

end KernelTheorem

end SchwartzKernel

end
