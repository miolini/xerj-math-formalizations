/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

/-!
# Wiener's 1/f Lemma and Wiener's Tauberian Theorem

This file formalizes Wiener's `1/f` lemma and Wiener's Tauberian theorem on the discrete Wiener
algebra `ℓ¹(ℤ, ℂ)` under convolution.

## Main results

* `WienerTauberian.WienerAlgebra`: The Banach algebra `ℓ¹(ℤ, ℂ)` under discrete convolution.
* `WienerTauberian.character_eq_fourierSeries`: Every multiplicative linear functional
  `φ : characterSpace ℂ WienerAlgebra` is evaluation of the Fourier series at some `θ : ℝ`.
* `WienerTauberian.wiener_one_over_f`: If `a : WienerAlgebra` has nonvanishing Fourier series
  `fourierSeries a θ ≠ 0` for all `θ : ℝ`, then `IsUnit a` (so `1 / f` has an absolutely
  convergent Fourier series).
* `WienerTauberian.wiener_tauberian_dense`: If `g : WienerAlgebra` has nonvanishing Fourier
  series, the closed linear span of its translates is all of `WienerAlgebra`.
* `WienerTauberian.wiener_tauberian`: Discrete Wiener Tauberian theorem: if `a : ℤ → ℂ` is bounded
  and `(g * a)(n) → L * ∑' k, g k` with `fourierSeries g θ ≠ 0` everywhere, then
  `(h * a)(n) → L * ∑' k, h k` for every `h : WienerAlgebra`.
-/

@[expose] public section

namespace WienerTauberian

noncomputable section

open Filter Topology Complex

/-- The underlying `ℓ¹(ℤ, ℂ)` sequence space. -/
abbrev l1Z : Type := lp (fun _ : ℤ => ℂ) 1

private lemma l1Z_summable_norm (a : l1Z) : Summable (fun k : ℤ => ‖a k‖) := by
  simpa using a.property.summable

private lemma l1Z_summable (a : l1Z) : Summable (fun k : ℤ => a k) :=
  (l1Z_summable_norm a).of_norm

private lemma l1Z_norm_eq (a : l1Z) : ‖a‖ = ∑' k : ℤ, ‖a k‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp

private lemma l1Z_coord_le_norm (a : l1Z) (k : ℤ) : ‖a k‖ ≤ ‖a‖ := by
  rw [l1Z_norm_eq]
  exact (l1Z_summable_norm a).le_tsum k fun _ _ => norm_nonneg _

private lemma summable_conv_at (a b : l1Z) (n : ℤ) :
    Summable (fun k : ℤ => ‖a k‖ * ‖b (n - k)‖) := by
  refine ((l1Z_summable_norm a).mul_right ‖b‖).of_nonneg_of_le
    (fun k => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun k => ?_)
  exact mul_le_mul_of_nonneg_left (l1Z_coord_le_norm b (n - k)) (norm_nonneg _)

private lemma summable_conv_val (a b : l1Z) (n : ℤ) :
    Summable (fun k : ℤ => a k * b (n - k)) := by
  refine (summable_conv_at a b n).of_norm_bounded (fun k => ?_)
  rw [norm_mul]

private def convEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 + p.2, p.1)
  invFun q := (q.2, q.1 - q.2)
  left_inv p := by ext <;> simp
  right_inv q := by ext <;> simp

private lemma summable_prod_conv (a b : l1Z) :
    Summable (fun q : ℤ × ℤ => ‖a q.2‖ * ‖b (q.1 - q.2)‖) := by
  have h_prod : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖) :=
    summable_mul_of_summable_norm
      (f := fun k : ℤ => ‖a k‖) (g := fun k : ℤ => ‖b k‖)
      (by simpa using l1Z_summable_norm a) (by simpa using l1Z_summable_norm b)
  exact (Equiv.summable_iff convEquiv).mp (h_prod.congr fun p => by simp [convEquiv])

lemma conv_memℓp (a b : l1Z) :
    Memℓp (fun n : ℤ => ∑' k : ℤ, a k * b (n - k)) 1 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one]
  have h_iter : Summable (fun n : ℤ => ∑' k : ℤ, ‖a k‖ * ‖b (n - k)‖) :=
    ((summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      (summable_prod_conv a b)).2
  refine h_iter.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
  exact (norm_tsum_le_tsum_norm (by simpa [norm_mul] using summable_conv_at a b n)).trans_eq
    (tsum_congr fun k => norm_mul _ _)

def convLp (a b : l1Z) : l1Z :=
  ⟨fun n : ℤ => ∑' k : ℤ, a k * b (n - k), conv_memℓp a b⟩

lemma convLp_apply (a b : l1Z) (n : ℤ) :
    convLp a b n = ∑' k : ℤ, a k * b (n - k) := rfl

lemma norm_convLp_le (a b : l1Z) : ‖convLp a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [l1Z_norm_eq]
  have h_prod : Summable (fun q : ℤ × ℤ => ‖a q.2‖ * ‖b (q.1 - q.2)‖) :=
    summable_prod_conv a b
  have h_sum_eq : (∑' n : ℤ, ∑' k : ℤ, ‖a k‖ * ‖b (n - k)‖) = ‖a‖ * ‖b‖ := by
    have h_mul_summ : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖b p.2‖) :=
      summable_mul_of_summable_norm
        (f := fun k : ℤ => ‖a k‖) (g := fun k : ℤ => ‖b k‖)
        (by simpa using l1Z_summable_norm a) (by simpa using l1Z_summable_norm b)
    calc (∑' n : ℤ, ∑' k : ℤ, ‖a k‖ * ‖b (n - k)‖)
        = ∑' q : ℤ × ℤ, ‖a q.2‖ * ‖b (q.1 - q.2)‖ :=
            Eq.symm (h_prod.tsum_prod' (fun n => summable_conv_at a b n))
      _ = ∑' p : ℤ × ℤ, ‖a p.1‖ * ‖b p.2‖ :=
          Eq.symm (Equiv.tsum_eq convEquiv (fun q : ℤ × ℤ => ‖a q.2‖ * ‖b (q.1 - q.2)‖)) |>.trans
            (tsum_congr fun p => by simp [convEquiv])
      _ = ‖a‖ * ‖b‖ := by
          have h1 := (l1Z_summable_norm a).tsum_mul_tsum (l1Z_summable_norm b) h_mul_summ
          rw [← l1Z_norm_eq, ← l1Z_norm_eq] at h1
          exact Eq.symm h1
  rw [← h_sum_eq]
  have h_iter : Summable (fun n : ℤ => ∑' k : ℤ, ‖a k‖ * ‖b (n - k)‖) :=
    ((summable_prod_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
      h_prod).2
  exact (l1Z_summable_norm (convLp a b)).tsum_le_tsum
    (fun n => (norm_tsum_le_tsum_norm (by simpa [norm_mul] using summable_conv_at a b n)).trans_eq
      (tsum_congr fun k => norm_mul _ _))
    h_iter

/-- The discrete Wiener algebra `ℓ¹(ℤ, ℂ)` equipped with convolution multiplication. -/
structure WienerAlgebra where
  toLp : l1Z

namespace WienerAlgebra

@[ext]
theorem ext {a b : WienerAlgebra} (h : a.toLp = b.toLp) : a = b := by
  cases a; cases b; congr 1

instance : Zero WienerAlgebra := ⟨⟨0⟩⟩
instance : One WienerAlgebra := ⟨⟨lp.single 1 0 1⟩⟩
instance : Add WienerAlgebra := ⟨fun a b => ⟨a.toLp + b.toLp⟩⟩
instance : Neg WienerAlgebra := ⟨fun a => ⟨-a.toLp⟩⟩
instance : Sub WienerAlgebra := ⟨fun a b => ⟨a.toLp - b.toLp⟩⟩
instance : SMul ℕ WienerAlgebra := ⟨fun n a => ⟨n • a.toLp⟩⟩
instance : SMul ℤ WienerAlgebra := ⟨fun n a => ⟨n • a.toLp⟩⟩
instance : Mul WienerAlgebra := ⟨fun a b => ⟨convLp a.toLp b.toLp⟩⟩

@[simp] lemma zero_toLp : (0 : WienerAlgebra).toLp = 0 := rfl
@[simp] lemma one_toLp : (1 : WienerAlgebra).toLp = lp.single 1 0 1 := rfl
@[simp] lemma add_toLp (a b : WienerAlgebra) : (a + b).toLp = a.toLp + b.toLp := rfl
@[simp] lemma neg_toLp (a : WienerAlgebra) : (-a).toLp = -a.toLp := rfl
@[simp] lemma sub_toLp (a b : WienerAlgebra) : (a - b).toLp = a.toLp - b.toLp := rfl
@[simp] lemma mul_toLp (a b : WienerAlgebra) : (a * b).toLp = convLp a.toLp b.toLp := rfl

lemma convLp_one_mul (a : l1Z) : convLp (lp.single 1 0 1) a = a := by
  ext n
  rw [convLp_apply]
  have h_eq : (fun k : ℤ => (lp.single (E := fun _ : ℤ => ℂ) 1 0 1 k) * a (n - k)) =
      fun k : ℤ => if k = 0 then a n else 0 := by
    ext k
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs with hk
    · subst hk; simp
    · simp
  rw [h_eq, tsum_ite_eq]

lemma convLp_comm (a b : l1Z) : convLp a b = convLp b a := by
  ext n
  rw [convLp_apply, convLp_apply]
  let e : ℤ ≃ ℤ := Equiv.subLeft n
  rw [← Equiv.tsum_eq e (fun k : ℤ => b k * a (n - k))]
  refine tsum_congr fun k => ?_
  dsimp only [e]
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

lemma convLp_add (a b c : l1Z) : convLp (a + b) c = convLp a c + convLp b c := by
  ext n
  rw [lp.coeFn_add, Pi.add_apply, convLp_apply, convLp_apply, convLp_apply]
  have h1 : (fun k : ℤ => (a + b) k * c (n - k)) =
      fun k : ℤ => a k * c (n - k) + b k * c (n - k) := by
    ext k; simp [add_mul]
  rw [h1, (summable_conv_val a c n).tsum_add (summable_conv_val b c n)]

lemma convLp_assoc (a b c : l1Z) :
    convLp (convLp a b) c = convLp a (convLp b c) := by
  ext n
  rw [convLp_apply, convLp_apply]
  have h_summ : Summable (fun p : ℤ × ℤ => a p.1 * b p.2 * c (n - p.1 - p.2)) := by
    have h1 : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * (‖b p.2‖ * ‖c‖)) :=
      summable_mul_of_summable_norm
        (f := fun k : ℤ => ‖a k‖) (g := fun k : ℤ => ‖b k‖ * ‖c‖)
        (by simpa using l1Z_summable_norm a) (by simpa using (l1Z_summable_norm b).mul_right ‖c‖)
    refine h1.of_norm_bounded (fun p => ?_)
    rw [norm_mul, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l1Z_coord_le_norm c _) (norm_nonneg _)) (norm_nonneg _)
  let eL : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun p => (p.1 + p.2, p.1)
      invFun := fun q => (q.2, q.1 - q.2)
      left_inv := fun p => by ext <;> simp
      right_inv := fun q => by ext <;> simp }
  have h_lhs : (∑' k : ℤ, convLp a b k * c (n - k)) =
      ∑' p : ℤ × ℤ, a p.1 * b p.2 * c (n - p.1 - p.2) := by
    have h_eq1 : (fun k : ℤ => convLp a b k * c (n - k)) =
        fun k : ℤ => ∑' i : ℤ, a i * b (k - i) * c (n - k) := by
      ext k
      rw [convLp_apply, ← (summable_conv_val a b k).tsum_mul_right]
    rw [h_eq1]
    have h_summ_eL : Summable (fun q : ℤ × ℤ => a q.2 * b (q.1 - q.2) * c (n - q.1)) :=
      (Equiv.summable_iff eL).mp (h_summ.congr fun p => by
        simp only [eL, Equiv.coe_fn_mk, Function.comp_apply, add_sub_cancel_left, sub_sub])
    have h_eL_inner : ∀ k : ℤ, Summable (fun i : ℤ => a i * b (k - i) * c (n - k)) := fun k =>
      (summable_conv_val a b k).mul_right _
    calc (∑' k : ℤ, ∑' i : ℤ, a i * b (k - i) * c (n - k))
        = ∑' q : ℤ × ℤ, a q.2 * b (q.1 - q.2) * c (n - q.1) :=
            Eq.symm (h_summ_eL.tsum_prod' h_eL_inner)
      _ = ∑' p : ℤ × ℤ, a p.1 * b p.2 * c (n - p.1 - p.2) :=
          Eq.symm (Equiv.tsum_eq eL (fun q : ℤ × ℤ => a q.2 * b (q.1 - q.2) * c (n - q.1))) |>.trans
            (tsum_congr fun p => by
              dsimp only [eL]
              simp only [Equiv.coe_fn_mk, add_sub_cancel_left, sub_sub])
  have h_rhs : (∑' i : ℤ, a i * convLp b c (n - i)) =
      ∑' p : ℤ × ℤ, a p.1 * b p.2 * c (n - p.1 - p.2) := by
    have h_eq2 : (fun i : ℤ => a i * convLp b c (n - i)) =
        fun i : ℤ => ∑' j : ℤ, a i * b j * c (n - i - j) := by
      ext i
      rw [convLp_apply, ← (summable_conv_val b c (n - i)).tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [mul_assoc, sub_sub]
    have h_rhs_inner : ∀ i : ℤ, Summable (fun j : ℤ => a i * b j * c (n - i - j)) := fun i => by
      have := (summable_conv_val b c (n - i)).mul_left (a i)
      refine this.congr fun j => ?_
      rw [mul_assoc, sub_sub]
    rw [h_eq2]
    exact Eq.symm (h_summ.tsum_prod' h_rhs_inner)
  rw [h_lhs, h_rhs]

lemma convLp_smul (r : ℂ) (a b : l1Z) : convLp (r • a) b = r • convLp a b := by
  ext n
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, convLp_apply, convLp_apply]
  have h1 : (fun k : ℤ => (r • a) k * b (n - k)) = fun k : ℤ => r * (a k * b (n - k)) := by
    ext k; simp [mul_assoc]
  rw [h1, (summable_conv_val a b n).tsum_mul_left]

instance : NormedCommRing WienerAlgebra :=
  { MetricSpace.induced toLp (fun _ _ h => ext h) (inferInstance : MetricSpace l1Z) with
    zero := 0
    one := 1
    add := (· + ·)
    neg := (-·)
    sub := (· - ·)
    nsmul := (· • ·)
    zsmul := (· • ·)
    mul := (· * ·)
    norm := fun a => ‖a.toLp‖
    add_assoc := fun a b c => ext (add_assoc a.toLp b.toLp c.toLp)
    zero_add := fun a => ext (zero_add a.toLp)
    add_zero := fun a => ext (add_zero a.toLp)
    nsmul_zero := fun a => ext (zero_nsmul a.toLp)
    nsmul_succ := fun n a => ext (succ_nsmul a.toLp n)
    zsmul_zero' := fun a => ext (zero_zsmul a.toLp)
    zsmul_succ' := fun n a => ext (SubNegMonoid.zsmul_succ' n a.toLp)
    zsmul_neg' := fun n a => ext (SubNegMonoid.zsmul_neg' n a.toLp)
    neg_add_cancel := fun a => ext (neg_add_cancel a.toLp)
    add_comm := fun a b => ext (add_comm a.toLp b.toLp)
    sub_eq_add_neg := fun a b => ext (sub_eq_add_neg a.toLp b.toLp)
    mul_assoc := fun a b c => ext (convLp_assoc a.toLp b.toLp c.toLp)
    one_mul := fun a => ext (convLp_one_mul a.toLp)
    mul_one := fun a => ext (by rw [mul_toLp, one_toLp, convLp_comm]; exact convLp_one_mul a.toLp)
    left_distrib := fun a b c => ext (by
      rw [mul_toLp, add_toLp, convLp_comm, convLp_add, convLp_comm b.toLp a.toLp,
        convLp_comm c.toLp a.toLp, add_toLp, mul_toLp, mul_toLp])
    right_distrib := fun a b c => ext (convLp_add a.toLp b.toLp c.toLp)
    zero_mul := fun a => ext (by ext n; rw [mul_toLp, zero_toLp, convLp_apply]; simp)
    mul_zero := fun a => ext (by ext n; rw [mul_toLp, zero_toLp, convLp_apply]; simp)
    mul_comm := fun a b => ext (convLp_comm a.toLp b.toLp)
    dist_eq := fun a b => by
      change dist a.toLp b.toLp = ‖(-a + b).toLp‖
      rw [dist_eq_norm, add_toLp, neg_toLp]
      exact (norm_sub_rev a.toLp b.toLp).trans (by rw [sub_eq_add_neg, add_comm])
    norm_mul_le := fun a b => norm_convLp_le a.toLp b.toLp }

lemma norm_def (a : WienerAlgebra) : ‖a‖ = ‖a.toLp‖ := rfl

instance : NormedAlgebra ℂ WienerAlgebra where
  smul c a := ⟨c • a.toLp⟩
  norm_smul_le c a := norm_smul_le c a.toLp
  algebraMap :=
    { toFun := fun c => ⟨c • (1 : WienerAlgebra).toLp⟩
      map_one' := ext (one_smul ℂ (1 : WienerAlgebra).toLp)
      map_mul' := fun c d => ext (by
        change (c * d) • (1 : WienerAlgebra).toLp =
          convLp (c • (1 : WienerAlgebra).toLp) (d • (1 : WienerAlgebra).toLp)
        rw [convLp_smul, one_toLp, convLp_one_mul, smul_smul])
      map_zero' := ext (zero_smul ℂ (1 : WienerAlgebra).toLp)
      map_add' := fun c d => ext (add_smul c d (1 : WienerAlgebra).toLp) }
  commutes' _ _ := mul_comm _ _
  smul_def' c x := ext (by
    change c • x.toLp = convLp (c • (1 : WienerAlgebra).toLp) x.toLp
    rw [convLp_smul, one_toLp, convLp_one_mul])

@[simp] lemma smul_toLp (c : ℂ) (a : WienerAlgebra) : (c • a).toLp = c • a.toLp := rfl

instance : IsScalarTower ℂ WienerAlgebra WienerAlgebra :=
  ⟨fun c a b => ext (convLp_smul c a.toLp b.toLp)⟩

/-- Isometry equivalence between `WienerAlgebra` and `l1Z`. -/
def toLpLI : WienerAlgebra ≃ₗᵢ[ℂ] l1Z where
  toFun := WienerAlgebra.toLp
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance : CompleteSpace WienerAlgebra :=
  Metric.complete_of_cauchySeq_tendsto fun u hu => by
    have hu' : CauchySeq (fun n => (u n).toLp) := by
      rw [Metric.cauchySeq_iff] at hu ⊢
      exact hu
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hu'
    refine ⟨⟨x⟩, ?_⟩
    rw [Metric.tendsto_atTop] at hx ⊢
    exact hx

lemma norm_one_eq : ‖(1 : WienerAlgebra)‖ = 1 := by
  rw [norm_def, one_toLp, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  simp

instance : Nontrivial WienerAlgebra where
  exists_pair_ne := ⟨1, 0, fun h => by
    have := congr_arg norm h
    rw [norm_one_eq, norm_zero] at this
    norm_num at this⟩

/-- Basis element `δ_k` in `WienerAlgebra` supported at `k : ℤ` with value `1`. -/
def delta (k : ℤ) : WienerAlgebra :=
  ⟨lp.single 1 k 1⟩

@[simp] lemma delta_zero : delta 0 = 1 := rfl

lemma norm_delta (k : ℤ) : ‖delta k‖ = 1 := by
  rw [norm_def, delta, lp.norm_single (by norm_num : (0 : ENNReal) < 1)]
  simp

lemma delta_add (j k : ℤ) : delta (j + k) = delta j * delta k := by
  apply ext
  ext n
  rw [mul_toLp, convLp_apply]
  dsimp only [delta]
  have h1 : (fun i : ℤ => lp.single (E := fun _ : ℤ => ℂ) 1 j 1 i *
      lp.single (E := fun _ : ℤ => ℂ) 1 k 1 (n - i)) =
      fun i : ℤ => if i = j then (if n = j + k then (1 : ℂ) else 0) else 0 := by
    ext i
    simp only [lp.single_apply, Pi.single_apply]
    split_ifs <;> simp_all; omega
  rw [h1, tsum_ite_eq]
  simp only [lp.single_apply, Pi.single_apply]

lemma delta_pow (n : ℕ) : delta (n : ℤ) = (delta 1) ^ n := by
  induction n with
  | zero => simp [delta_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, delta_add, ih, pow_succ']

lemma delta_neg_one_mul : delta 1 * delta (-1) = 1 := by
  rw [← delta_add, add_neg_cancel, delta_zero]

/-- Fourier series of `a : WienerAlgebra` evaluated at `θ : ℝ`. -/
noncomputable def fourierSeries (a : WienerAlgebra) (θ : ℝ) : ℂ :=
  ∑' n : ℤ, a.toLp n * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)

/-- Every continuous multiplicative linear functional `φ : WienerAlgebra →ₐ[ℂ] ℂ` is evaluation
of the Fourier series at some `θ : ℝ`. -/
theorem character_eq_fourierSeries (φ : WienerAlgebra →ₐ[ℂ] ℂ)
    (h_le_one : ∀ a : WienerAlgebra, ‖φ a‖ ≤ ‖a‖) :
    ∃ θ : ℝ, ∀ a : WienerAlgebra, φ a = fourierSeries a θ := by
  have h_mul1 : φ (delta 1) * φ (delta (-1)) = 1 := by
    rw [← map_mul, delta_neg_one_mul, map_one]
  have h_norm_one : ‖φ (delta 1)‖ = 1 := by
    have h1 : ‖φ (delta 1)‖ ≤ 1 := (h_le_one (delta 1)).trans_eq (norm_delta 1)
    have h2 : ‖φ (delta (-1))‖ ≤ 1 := (h_le_one (delta (-1))).trans_eq (norm_delta (-1))
    have h_prod : ‖φ (delta 1)‖ * ‖φ (delta (-1))‖ = 1 := by
      rw [← norm_mul, h_mul1, norm_one]
    nlinarith [norm_nonneg (φ (delta 1)), norm_nonneg (φ (delta (-1)))]
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff (φ (delta 1))).mp h_norm_one
  refine ⟨θ, fun a => ?_⟩
  have h_delta : ∀ n : ℤ, φ (delta n) = Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I) := by
    intro n
    induction n using Int.induction_on with
    | zero => simp [delta_zero]
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, add_mul, one_mul, Complex.exp_add,
        ← ih, hθ, add_comm (k : ℤ) 1, delta_add, map_mul, mul_comm]
    | pred k ih =>
      have h_eq : φ (delta (-k - 1)) * φ (delta 1) = φ (delta (-k)) := by
        rw [← map_mul, ← delta_add, show (-k - 1 : ℤ) + 1 = -k by ring]
      have h_exp : Complex.exp (((-k - 1 : ℤ) : ℂ) * (θ : ℂ) * Complex.I) *
          Complex.exp ((θ : ℂ) * Complex.I) =
          Complex.exp (((-k : ℤ) : ℂ) * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast; ring
      have h_ne : φ (delta 1) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at h_mul1; exact zero_ne_one h_mul1
      rw [← ih, hθ] at h_exp
      exact mul_right_cancel₀ h_ne (h_eq.trans h_exp.symm)
  have h_sum_lp : HasSum (fun n : ℤ => a.toLp n • delta n) a := by
    have hs := lp.hasSum_single (by norm_num : (1 : ENNReal) ≠ ⊤) a.toLp
    have hs' := hs.map (toLpLI.symm.toAddMonoidHom) toLpLI.symm.continuous
    change HasSum (fun n : ℤ => (⟨lp.single 1 n (a.toLp n)⟩ : WienerAlgebra)) a at hs'
    refine hs'.congr_fun fun n => ?_
    apply ext
    rw [smul_toLp]
    exact (lp.single_smul (E := fun _ : ℤ => ℂ) 1 n (a.toLp n) (1 : ℂ)).symm.trans
      (by simp)
  have h_cont : Continuous φ := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    rw [← map_sub]
    exact (h_le_one (y - x)).trans_lt hy
  have h_phi_sum := h_sum_lp.map φ.toAddMonoidHom h_cont
  change φ.toAddMonoidHom a = a.fourierSeries θ
  rw [← h_phi_sum.tsum_eq]
  dsimp only [fourierSeries]
  refine tsum_congr fun n => ?_
  let cn : ℂ := a.toLp n
  change φ (cn • delta n) = cn * Complex.exp ((n : ℂ) * (θ : ℂ) * Complex.I)
  rw [map_smul, smul_eq_mul, h_delta n]

/-- **Wiener's 1/f lemma**: if `a : WienerAlgebra` has nonvanishing Fourier series everywhere on
`ℝ`, then `a` is a unit in `WienerAlgebra` (so `1 / f` has an absolutely convergent Fourier
series). -/
theorem wiener_one_over_f (a : WienerAlgebra) (ha : ∀ θ : ℝ, fourierSeries a θ ≠ 0) :
    IsUnit a := by
  by_contra h_not
  obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero h_not
  have h_le_one : ∀ x : WienerAlgebra, ‖WeakDual.CharacterSpace.equivAlgHom φ x‖ ≤ ‖x‖ :=
    fun x => by
      have h1 := WeakDual.CharacterSpace.norm_toStrongDual_le_one φ
      have h2 := ContinuousLinearMap.le_opNorm (WeakDual.toStrongDual φ.1) x
      exact h2.trans (mul_le_of_le_one_left (norm_nonneg x) h1)
  obtain ⟨θ, hθ⟩ := character_eq_fourierSeries (WeakDual.CharacterSpace.equivAlgHom φ) h_le_one
  exact ha θ (by rw [← hθ a]; exact hφ)

/-- Translation of `g : WienerAlgebra` by `m : ℤ`: `(translate m g).toLp n = g.toLp (n - m)`. -/
def translate (m : ℤ) (g : WienerAlgebra) : WienerAlgebra :=
  delta m * g

lemma translate_apply (m : ℤ) (g : WienerAlgebra) (n : ℤ) :
    (translate m g).toLp n = g.toLp (n - m) := by
  rw [translate, mul_toLp, convLp_apply]
  have h1 : (fun k : ℤ => (delta m).toLp k * g.toLp (n - k)) =
      fun k : ℤ => if k = m then g.toLp (n - m) else 0 := by
    ext k
    by_cases hkm : k = m
    · subst hkm; simp [delta, lp.single_apply]
    · simp [delta, lp.single_apply, hkm]
  rw [h1, tsum_ite_eq]

/-- **Wiener's Tauberian density theorem**: if `g : WienerAlgebra` has nonvanishing Fourier series
everywhere on `ℝ`, then the closed linear span of its translates is all of `WienerAlgebra`. -/
theorem wiener_tauberian_dense (g : WienerAlgebra) (hg : ∀ θ : ℝ, fourierSeries g θ ≠ 0) :
    (Submodule.span ℂ (Set.range (fun m : ℤ => translate m g))).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro h _
  obtain ⟨b, hb⟩ := wiener_one_over_f g hg
  let c : WienerAlgebra := h * b.inv
  have h_eq_cg : h = c * g := by
    dsimp only [c]
    rw [mul_assoc, mul_comm b.inv g, ← hb, b.val_inv, mul_one]
  have h_sum_c : HasSum (fun m : ℤ => c.toLp m • delta m) c := by
    have hs := lp.hasSum_single (by norm_num : (1 : ENNReal) ≠ ⊤) c.toLp
    have hs' := hs.map (toLpLI.symm.toAddMonoidHom) toLpLI.symm.continuous
    change HasSum (fun m : ℤ => (⟨lp.single 1 m (c.toLp m)⟩ : WienerAlgebra)) c at hs'
    refine hs'.congr_fun fun m => ?_
    apply ext
    rw [smul_toLp]
    exact (lp.single_smul (E := fun _ : ℤ => ℂ) 1 m (c.toLp m) (1 : ℂ)).symm.trans
      (by simp)
  have h_mul_cont : Continuous (AddMonoidHom.mulRight g) :=
    continuous_id.mul (continuous_const (y := g))
  have h_sum_cg : HasSum (fun m : ℤ => c.toLp m • translate m g) h := by
    have hs := (h_sum_c.map (AddMonoidHom.mulRight g) h_mul_cont)
    change HasSum (fun m : ℤ => c.toLp m • delta m * g) (c * g) at hs
    rw [← h_eq_cg] at hs
    refine hs.congr_fun fun m => ?_
    dsimp only [translate]
    rw [smul_mul_assoc]
  have h_lim : Tendsto (fun s : Finset ℤ => ∑ m ∈ s, c.toLp m • translate m g) atTop (𝓝 h) :=
    h_sum_cg
  refine mem_closure_of_tendsto h_lim (Eventually.of_forall fun s => ?_)
  refine Submodule.sum_mem _ fun m _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)

/-- **Wiener's Tauberian theorem (discrete)**: if `g ∈ ℓ¹(ℤ, ℂ)` has nonvanishing Fourier series
`fourierSeries g θ ≠ 0` for all `θ : ℝ`, `a : ℤ → ℂ` is bounded, and
`(g * a)(n) → L * ∑' k, g k` as `n → +∞`, then `(h * a)(n) → L * ∑' k, h k` for every
`h : WienerAlgebra`. -/
theorem wiener_tauberian (g : WienerAlgebra) (hg : ∀ θ : ℝ, fourierSeries g θ ≠ 0)
    {a : ℤ → ℂ} {M : ℝ} (ha_bd : ∀ n : ℤ, ‖a n‖ ≤ M) {L : ℂ}
    (h_lim : Tendsto (fun n : ℤ => ∑' k : ℤ, g.toLp k * a (n - k)) atTop
      (𝓝 (L * ∑' k : ℤ, g.toLp k))) :
    ∀ h : WienerAlgebra,
      Tendsto (fun n : ℤ => ∑' k : ℤ, h.toLp k * a (n - k)) atTop
        (𝓝 (L * ∑' k : ℤ, h.toLp k)) := by
  let T : WienerAlgebra → ℤ → ℂ := fun h n => ∑' k : ℤ, h.toLp k * a (n - k)
  let S : WienerAlgebra → ℂ := fun h => ∑' k : ℤ, h.toLp k
  have hM_nn : 0 ≤ M := (norm_nonneg (a 0)).trans (ha_bd 0)
  have h_summ_T : ∀ h : WienerAlgebra, ∀ n : ℤ, Summable (fun k : ℤ => h.toLp k * a (n - k)) :=
    fun h n => ((l1Z_summable_norm h.toLp).mul_right M).of_norm_bounded fun k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (ha_bd _) (norm_nonneg _)
  have hT_add : ∀ h₁ h₂ : WienerAlgebra, ∀ n : ℤ, T (h₁ + h₂) n = T h₁ n + T h₂ n :=
    fun h₁ h₂ n => by
      dsimp only [T]
      have h1 : (fun k : ℤ => (h₁ + h₂).toLp k * a (n - k)) =
          fun k : ℤ => h₁.toLp k * a (n - k) + h₂.toLp k * a (n - k) := by
        ext k; simp [add_mul]
      rw [h1, (h_summ_T h₁ n).tsum_add (h_summ_T h₂ n)]
  have hT_smul : ∀ c : ℂ, ∀ h : WienerAlgebra, ∀ n : ℤ, T (c • h) n = c * T h n :=
    fun c h n => by
      dsimp only [T]
      have h1 : (fun k : ℤ => (c • h).toLp k * a (n - k)) =
          fun k : ℤ => c * (h.toLp k * a (n - k)) := by
        ext k; simp [mul_assoc]
      rw [h1, (h_summ_T h n).tsum_mul_left]
  have hS_add : ∀ h₁ h₂ : WienerAlgebra, S (h₁ + h₂) = S h₁ + S h₂ := fun h₁ h₂ => by
    dsimp only [S]
    have h1 : (fun k : ℤ => (h₁ + h₂).toLp k) = fun k : ℤ => h₁.toLp k + h₂.toLp k := by
      ext k; simp
    rw [h1, (l1Z_summable h₁.toLp).tsum_add (l1Z_summable h₂.toLp)]
  have hS_smul : ∀ c : ℂ, ∀ h : WienerAlgebra, S (c • h) = c * S h := fun c h => by
    dsimp only [S]
    have h1 : (fun k : ℤ => (c • h).toLp k) = fun k : ℤ => c * h.toLp k := by
      ext k; simp
    rw [h1, (l1Z_summable h.toLp).tsum_mul_left]
  have hT_bound : ∀ h : WienerAlgebra, ∀ n : ℤ, ‖T h n‖ ≤ M * ‖h‖ := fun h n => by
    dsimp only [T]
    have h1 : ‖∑' k : ℤ, h.toLp k * a (n - k)‖ ≤ ∑' k : ℤ, ‖h.toLp k‖ * M := by
      have hs1 : Summable (fun k : ℤ => ‖h.toLp k * a (n - k)‖) :=
        ((l1Z_summable_norm h.toLp).mul_right M).of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun k => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ha_bd _) (norm_nonneg _))
      exact (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum
        (fun k => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (ha_bd _) (norm_nonneg _))
        ((l1Z_summable_norm h.toLp).mul_right M))
    rw [tsum_mul_right, ← l1Z_norm_eq] at h1
    change ‖T h n‖ ≤ M * ‖h‖
    dsimp only [T]
    have h_norm_eq : ‖h.toLp‖ = ‖h‖ := rfl
    rw [h_norm_eq, mul_comm] at h1
    exact h1
  have hS_bound : ∀ h : WienerAlgebra, ‖S h‖ ≤ ‖h‖ := fun h => by
    dsimp only [S]
    exact lp.norm_tsum_le h.toLp
  -- Step 1: `T p n → L * S p` for all `p` in the span of translates of `g`
  let P : Submodule ℂ WienerAlgebra :=
    Submodule.span ℂ (Set.range (fun m : ℤ => translate m g))
  have h_span : ∀ p ∈ P, Tendsto (fun n : ℤ => T p n) atTop (𝓝 (L * S p)) := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      have hS_tr : S (translate m g) = S g := by
        dsimp only [S]
        have h1 : (fun k : ℤ => (translate m g).toLp k) = fun k : ℤ => g.toLp (k - m) := by
          ext k; exact translate_apply m g k
        rw [h1]
        exact Equiv.tsum_eq (Equiv.subRight m) (fun k : ℤ => g.toLp k)
      have hT_tr : (fun n : ℤ => T (translate m g) n) = fun n : ℤ => T g (n - m) := by
        ext n
        dsimp only [T]
        have h1 : (fun k : ℤ => (translate m g).toLp k * a (n - k)) =
            fun k : ℤ => g.toLp (k - m) * a (n - m - (k - m)) := by
          ext k
          rw [translate_apply m g k]
          congr 2; ring
        rw [h1]
        exact Equiv.tsum_eq (Equiv.subRight m) (fun k : ℤ => g.toLp k * a (n - m - k))
      rw [hS_tr, hT_tr]
      refine h_lim.comp ?_
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨b + m, fun n hn => by linarith⟩
    | zero =>
      simp only [T, S, zero_toLp, lp.coeFn_zero, Pi.zero_apply, zero_mul, tsum_zero, mul_zero]
      exact tendsto_const_nhds
    | add x y _ _ hx hy =>
      have h1 : (fun n : ℤ => T (x + y) n) = fun n : ℤ => T x n + T y n := by
        ext n; exact hT_add x y n
      rw [h1, hS_add, mul_add]
      exact hx.add hy
    | smul c x _ hx =>
      have h1 : (fun n : ℤ => T (c • x) n) = fun n : ℤ => c * T x n := by
        ext n; exact hT_smul c x n
      rw [h1, hS_smul, mul_left_comm]
      exact tendsto_const_nhds.mul hx
  -- Step 2: Density extends `T p n → L * S p` to all `h : WienerAlgebra`
  intro h
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h_dense : h ∈ P.topologicalClosure := by
    rw [wiener_tauberian_dense g hg]
    trivial
  let C : ℝ := M + ‖L‖ + 1
  have hC_pos : 0 < C := by positivity
  change h ∈ closure (P : Set WienerAlgebra) at h_dense
  rw [Metric.mem_closure_iff] at h_dense
  obtain ⟨p, hpP, hp_dist⟩ := h_dense (ε / (3 * C)) (by positivity)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (h_span p hpP)) (ε / 3) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hp_norm : ‖h - p‖ < ε / (3 * C) := by
    simpa [dist_eq_norm, norm_sub_rev] using hp_dist
  have h1 : ‖T h n - T p n‖ ≤ M * ‖h - p‖ := by
    have h_eq : T h n - T p n = T (h - p) n := by
      have := hT_add (h - p) p n
      rw [sub_add_cancel] at this
      exact (eq_sub_of_add_eq this.symm).symm
    rw [h_eq]
    exact hT_bound (h - p) n
  have h2 : ‖L * S p - L * S h‖ ≤ ‖L‖ * ‖h - p‖ := by
    have h_eq : S p - S h = -S (h - p) := by
      have := hS_add (h - p) p
      rw [sub_add_cancel] at this
      linear_combination -this
    rw [← mul_sub, norm_mul, h_eq, norm_neg]
    exact mul_le_mul_of_nonneg_left (hS_bound (h - p)) (norm_nonneg L)
  have h3 : ‖T p n - L * S p‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN n hn
  have h_tri : ‖T h n - L * S h‖ ≤ ‖T h n - T p n‖ + ‖T p n - L * S p‖ + ‖L * S p - L * S h‖ := by
    calc ‖T h n - L * S h‖
        = ‖(T h n - T p n) + (T p n - L * S p) + (L * S p - L * S h)‖ := by ring_nf
      _ ≤ ‖(T h n - T p n) + (T p n - L * S p)‖ + ‖L * S p - L * S h‖ := norm_add_le _ _
      _ ≤ ‖T h n - T p n‖ + ‖T p n - L * S p‖ + ‖L * S p - L * S h‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  have h_prod_bd : (M + ‖L‖) * ‖h - p‖ < ε / 3 := by
    calc (M + ‖L‖) * ‖h - p‖ ≤ C * ‖h - p‖ := by
          gcongr; dsimp only [C]; linarith
      _ < C * (ε / (3 * C)) := by gcongr
      _ = ε / 3 := by field_simp [hC_pos.ne']
  rw [dist_eq_norm]
  change ‖T h n - L * S h‖ < ε
  linarith

end WienerAlgebra

end

end WienerTauberian

