module

public import Mathlib

/-!
# Sharkovskii's Theorem

This file formalizes Sharkovskii's theorem on the coexistence of periodic points for
continuous self-maps of `ℝ`:

1. `Sharkovskii.sharkovskiiLt` (`m ≺_S n`): the Sharkovskii ordering on positive natural
   numbers:
   `3 ≺ 5 ≺ 7 ≺ ... ≺ 2·3 ≺ 2·5 ≺ ... ≺ 2^2·3 ≺ ... ≺ 2^3 ≺ 2^2 ≺ 2 ≺ 1`.
2. `Sharkovskii.fixed_point_of_covers`, `Sharkovskii.covers_pullback`, and
   `Sharkovskii.periodic_of_covers_cycle`: the interval-covering lemmas via the
   Intermediate Value Theorem.
3. `Sharkovskii.sharkovskii`: if `f : ℝ → ℝ` is continuous and has a periodic point of
   minimal period `m ≥ 1`, and `m ≺_S n`, then `f` has a periodic point of minimal
   period `n`.
4. `Sharkovskii.period_three_implies_all`: Li-Yorke / Sharkovskii period-3 corollary.
-/

public section

namespace Sharkovskii

open Set Function

/-! ### 1. The Sharkovskii Ordering -/

/-- The 2-adic exponent `n.factorization 2` and odd part `n / 2 ^ (n.factorization 2)`. -/
private def twoExponent (n : ℕ) : ℕ := n.factorization 2

private def oddPart (n : ℕ) : ℕ := n / 2 ^ twoExponent n

private lemma twoExponent_mul_oddPart {n : ℕ} (_hn : n ≠ 0) :
    2 ^ twoExponent n * oddPart n = n :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd n 2)

private lemma odd_oddPart {n : ℕ} (hn : n ≠ 0) : Odd (oddPart n) :=
  Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp (Nat.not_dvd_ordCompl Nat.prime_two hn))

private lemma oddPart_pos {n : ℕ} (hn : n ≠ 0) : 0 < oddPart n :=
  Nat.pos_of_ne_zero fun h => by
    have := twoExponent_mul_oddPart hn
    rw [h, mul_zero] at this
    exact hn this.symm

/-- Sharkovskii's strict ordering on positive natural numbers `m ≺_S n`
(`1 ≤ m`, `1 ≤ n`), ordered from strongest (`3`) to weakest (`1`):
`3 ≺ 5 ≺ 7 ≺ ... ≺ 2*3 ≺ 2*5 ≺ ... ≺ 2^e*3 ≺ ... ≺ 2^3 ≺ 2^2 ≺ 2 ≺ 1`. -/
def sharkovskiiLt (m n : ℕ) : Prop :=
  1 ≤ m ∧ 1 ≤ n ∧
  let em := m.factorization 2
  let om := m / 2 ^ em
  let en := n.factorization 2
  let on_ := n / 2 ^ en
  if 1 < om then
    if 1 < on_ then em < en ∨ (em = en ∧ om < on_)
    else True
  else
    if 1 < on_ then False
    else en < em

scoped[Sharkovskii] infixl:50 " ≺_S " => sharkovskiiLt

theorem three_sharkovskiiLt {n : ℕ} (hn : 1 ≤ n) (hn3 : n ≠ 3) :
    sharkovskiiLt 3 n := by
  refine ⟨by norm_num, hn, ?_⟩
  have h3e : (3 : ℕ).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  have h3o : (3 : ℕ) / 2 ^ 0 = 3 := by norm_num
  dsimp only
  rw [h3e, h3o]
  simp only [show (1 : ℕ) < 3 by decide, ↓reduceIte]
  split_ifs with hon
  · by_cases hen : n.factorization 2 = 0
    · right; refine ⟨hen.symm, ?_⟩
      rw [hen, pow_zero, Nat.div_one] at hon ⊢
      have hndvd : ¬ (2 ∣ n) := by
        rw [Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)]
        omega
      omega
    · left; exact Nat.pos_of_ne_zero hen

theorem sharkovskiiLt_irrefl (n : ℕ) : ¬ sharkovskiiLt n n := by
  rintro ⟨_, _, h⟩
  dsimp only at h
  split_ifs at h with h1 <;> omega

theorem sharkovskiiLt_trans {a b c : ℕ}
    (hab : sharkovskiiLt a b) (hbc : sharkovskiiLt b c) :
    sharkovskiiLt a c := by
  rcases hab with ⟨ha, hb, hab'⟩
  rcases hbc with ⟨_, hc, hbc'⟩
  refine ⟨ha, hc, ?_⟩
  dsimp only at hab' hbc' ⊢
  split_ifs at hab' hbc' ⊢ with ha1 hb1 hc1 <;> omega

/-! ### 2. Interval Covering and Periodic-Orbit Lemmas -/

/-- Interval `I` covers interval `J` under `f` (`I → J`) when `J ⊆ f '' I`. -/
def Covers (f : ℝ → ℝ) (I J : Set ℝ) : Prop := J ⊆ f '' I

/-- If `f` is continuous on `[a, b]` (`a ≤ b`) and `[a, b] ⊆ f '' [a, b]`,
then `f` has a fixed point in `[a, b]`. -/
theorem fixed_point_of_covers {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hcov : Covers f (Icc a b) (Icc a b)) :
    ∃ x ∈ Icc a b, f x = x := by
  obtain ⟨u, hu, hfu⟩ := hcov ⟨le_rfl, hab⟩
  obtain ⟨v, hv, hfv⟩ := hcov ⟨hab, le_rfl⟩
  let g : ℝ → ℝ := fun x => f x - x
  have hg : ContinuousOn g (Icc a b) := hf.sub continuousOn_id
  rcases le_total u v with huv | hvu
  · have hg_on : ContinuousOn g (Icc u v) := hg.mono (Icc_subset_Icc hu.1 hv.2)
    have hgu : g u ≤ 0 := by dsimp [g]; linarith [hu.1, hu.2]
    have hgv : 0 ≤ g v := by dsimp [g]; linarith [hv.1, hv.2]
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc huv hg_on ⟨hgu, hgv⟩
    exact ⟨x, Icc_subset_Icc hu.1 hv.2 hx, sub_eq_zero.mp hgx⟩
  · have hg_on : ContinuousOn g (Icc v u) := hg.mono (Icc_subset_Icc hv.1 hu.2)
    have hgv : 0 ≤ g v := by dsimp [g]; linarith [hv.1, hv.2]
    have hgu : g u ≤ 0 := by dsimp [g]; linarith [hu.1, hu.2]
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc' hvu hg_on ⟨hgu, hgv⟩
    exact ⟨x, Icc_subset_Icc hv.1 hu.2 hx, sub_eq_zero.mp hgx⟩

/-- If `f` is continuous on `[a, b]` (`a ≤ b`) and `[c, d] ⊆ f '' [a, b]` (`c ≤ d`),
then there exists a compact subinterval `[u, v] ⊆ [a, b]` (`u ≤ v`) such that
`f '' [u, v] = [c, d]`. -/
theorem covers_pullback {f : ℝ → ℝ} {a b c d : ℝ} (_hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn f (Icc a b)) (hcov : Covers f (Icc a b) (Icc c d)) :
    ∃ u v, a ≤ u ∧ u ≤ v ∧ v ≤ b ∧ f '' Icc u v = Icc c d := by
  obtain ⟨u₀, hu₀, hfu₀⟩ := hcov ⟨le_rfl, hcd⟩
  obtain ⟨v₀, hv₀, hfv₀⟩ := hcov ⟨hcd, le_rfl⟩
  by_cases hcd_eq : c = d
  · refine ⟨u₀, u₀, hu₀.1, le_rfl, hu₀.2, ?_⟩
    subst hcd_eq
    simp [Icc_self, hfu₀]
  have hcd_lt : c < d := lt_of_le_of_ne hcd hcd_eq
  rcases le_total u₀ v₀ with huv₀ | hvu₀
  · -- Case `u₀ ≤ v₀`: take `u = max {x ∈ [u₀, v₀] | f x = c}`, then `v = min {x ∈ [u, v₀] | f x = d}`.
    let S₁ : Set ℝ := {x ∈ Icc u₀ v₀ | f x = c}
    have hS₁_ne : S₁.Nonempty := ⟨u₀, ⟨le_rfl, huv₀⟩, hfu₀⟩
    have hS₁_bdd : BddAbove S₁ := ⟨v₀, fun _ hx => hx.1.2⟩
    have hS₁_closed : IsClosed S₁ :=
      (hf.mono (Icc_subset_Icc hu₀.1 hv₀.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    let u := sSup S₁
    have hu_mem : u ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
    have hu_ge : u₀ ≤ u := hu_mem.1.1
    have hu_le : u ≤ v₀ := hu_mem.1.2
    have hfu : f u = c := hu_mem.2
    let S₂ : Set ℝ := {x ∈ Icc u v₀ | f x = d}
    have hS₂_ne : S₂.Nonempty := ⟨v₀, ⟨hu_le, le_rfl⟩, hfv₀⟩
    have hS₂_bdd : BddBelow S₂ := ⟨u, fun _ hx => hx.1.1⟩
    have hS₂_closed : IsClosed S₂ :=
      (hf.mono (Icc_subset_Icc (hu₀.1.trans hu_ge) hv₀.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    let v := sInf S₂
    have hv_mem : v ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
    have huv : u ≤ v := hv_mem.1.1
    have hv_le : v ≤ v₀ := hv_mem.1.2
    have hfv : f v = d := hv_mem.2
    refine ⟨u, v, hu₀.1.trans hu_ge, huv, hv_le.trans hv₀.2, ?_⟩
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      by_cases hxc : f x = c
      · rw [hxc]; exact ⟨le_rfl, hcd⟩
      by_cases hxd : f x = d
      · rw [hxd]; exact ⟨hcd, le_rfl⟩
      have hxu : u < x := lt_of_le_of_ne hx.1 (fun h => hxc (by rw [← h, hfu]))
      have hxv : x < v := lt_of_le_of_ne hx.2 (fun h => hxd (by rw [h, hfv]))
      constructor
      · by_contra hlt
        have hle : f x ≤ c := le_of_not_ge hlt
        have hf_on : ContinuousOn f (Icc x v) :=
          hf.mono (Icc_subset_Icc ((hu₀.1.trans hu_ge).trans hx.1) (hv_le.trans hv₀.2))
        obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hxv.le hf_on ⟨hle, hfv ▸ hcd⟩
        have hy_S₁ : y ∈ S₁ := ⟨⟨(hu_ge.trans hx.1).trans hy.1, hy.2.trans hv_le⟩, hfy⟩
        have hy_le : y ≤ u := le_csSup hS₁_bdd hy_S₁
        linarith [hxu, hy.1]
      · by_contra hgt
        have hge : d ≤ f x := le_of_not_ge hgt
        have hf_on : ContinuousOn f (Icc u x) :=
          hf.mono (Icc_subset_Icc (hu₀.1.trans hu_ge) (hx.2.trans (hv_le.trans hv₀.2)))
        obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc hxu.le hf_on ⟨hfu ▸ hcd, hge⟩
        have hy_S₂ : y ∈ S₂ := ⟨⟨hy.1, hy.2.trans (hx.2.trans hv_le)⟩, hfy⟩
        have hv_le_y : v ≤ y := csInf_le hS₂_bdd hy_S₂
        linarith [hxv, hy.2]
    · intro y hy
      have hf_on : ContinuousOn f (Icc u v) :=
        hf.mono (Icc_subset_Icc (hu₀.1.trans hu_ge) (hv_le.trans hv₀.2))
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc huv hf_on (by rw [hfu, hfv]; exact hy)
      exact ⟨x, hx, hfx⟩
  · -- Case `v₀ ≤ u₀`: take `v = max {x ∈ [v₀, u₀] | f x = d}`, then `u = min {x ∈ [v, u₀] | f x = c}`.
    let S₂ : Set ℝ := {x ∈ Icc v₀ u₀ | f x = d}
    have hS₂_ne : S₂.Nonempty := ⟨v₀, ⟨le_rfl, hvu₀⟩, hfv₀⟩
    have hS₂_bdd : BddAbove S₂ := ⟨u₀, fun _ hx => hx.1.2⟩
    have hS₂_closed : IsClosed S₂ :=
      (hf.mono (Icc_subset_Icc hv₀.1 hu₀.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton
    let v := sSup S₂
    have hv_mem : v ∈ S₂ := hS₂_closed.csSup_mem hS₂_ne hS₂_bdd
    have hv_ge : v₀ ≤ v := hv_mem.1.1
    have hv_le : v ≤ u₀ := hv_mem.1.2
    have hfv : f v = d := hv_mem.2
    let S₁ : Set ℝ := {x ∈ Icc v u₀ | f x = c}
    have hS₁_ne : S₁.Nonempty := ⟨u₀, ⟨hv_le, le_rfl⟩, hfu₀⟩
    have hS₁_bdd : BddBelow S₁ := ⟨v, fun _ hx => hx.1.1⟩
    have hS₁_closed : IsClosed S₁ :=
      (hf.mono (Icc_subset_Icc (hv₀.1.trans hv_ge) hu₀.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    let u := sInf S₁
    have hu_mem : u ∈ S₁ := hS₁_closed.csInf_mem hS₁_ne hS₁_bdd
    have hvu : v ≤ u := hu_mem.1.1
    have hu_le : u ≤ u₀ := hu_mem.1.2
    have hfu : f u = c := hu_mem.2
    refine ⟨v, u, hv₀.1.trans hv_ge, hvu, hu_le.trans hu₀.2, ?_⟩
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      by_cases hxc : f x = c
      · rw [hxc]; exact ⟨le_rfl, hcd⟩
      by_cases hxd : f x = d
      · rw [hxd]; exact ⟨hcd, le_rfl⟩
      have hxv : v < x := lt_of_le_of_ne hx.1 (fun h => hxd (by rw [← h, hfv]))
      have hxu : x < u := lt_of_le_of_ne hx.2 (fun h => hxc (by rw [h, hfu]))
      constructor
      · by_contra hlt
        have hle : f x ≤ c := le_of_not_ge hlt
        have hf_on : ContinuousOn f (Icc v x) :=
          hf.mono (Icc_subset_Icc (hv₀.1.trans hv_ge) (hx.2.trans (hu_le.trans hu₀.2)))
        obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hxv.le hf_on ⟨hle, hfv ▸ hcd⟩
        have hy_S₁ : y ∈ S₁ := ⟨⟨hy.1, hy.2.trans (hx.2.trans hu_le)⟩, hfy⟩
        have hu_le_y : u ≤ y := csInf_le hS₁_bdd hy_S₁
        linarith [hxu, hy.2]
      · by_contra hgt
        have hge : d ≤ f x := le_of_not_ge hgt
        have hf_on : ContinuousOn f (Icc x u) :=
          hf.mono (Icc_subset_Icc ((hv₀.1.trans hv_ge).trans hx.1) (hu_le.trans hu₀.2))
        obtain ⟨y, hy, hfy⟩ := intermediate_value_Icc' hxu.le hf_on ⟨hfu ▸ hcd, hge⟩
        have hy_S₂ : y ∈ S₂ := ⟨⟨(hv_ge.trans hx.1).trans hy.1, hy.2.trans hu_le⟩, hfy⟩
        have hy_le : y ≤ v := le_csSup hS₂_bdd hy_S₂
        linarith [hxv, hy.1]
    · intro y hy
      have hf_on : ContinuousOn f (Icc v u) :=
        hf.mono (Icc_subset_Icc (hv₀.1.trans hv_ge) (hu_le.trans hu₀.2))
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hvu hf_on (by rw [hfu, hfv]; exact hy)
      exact ⟨x, hx, hfx⟩

/-- Chain pullback: if `I 0 → I 1 → ... → I k` is a chain of compact intervals under a
continuous function `f`, then there exists a compact subinterval `[u, v] ⊆ I 0` such that
`f^[k] '' [u, v] = I k` and `∀ i ≤ k, f^[i] '' [u, v] ⊆ I i`. -/
theorem covers_chain_pullback {f : ℝ → ℝ} (hf : Continuous f)
    {k : ℕ} {a b : ℕ → ℝ} (hab : ∀ i ≤ k, a i ≤ b i)
    (hcov : ∀ i < k, Covers f (Icc (a i) (b i)) (Icc (a (i + 1)) (b (i + 1)))) :
    ∃ u v, a 0 ≤ u ∧ u ≤ v ∧ v ≤ b 0 ∧
      f^[k] '' Icc u v = Icc (a k) (b k) ∧
      ∀ i ≤ k, f^[i] '' Icc u v ⊆ Icc (a i) (b i) := by
  induction k generalizing a b with
  | zero =>
    refine ⟨a 0, b 0, le_rfl, hab 0 le_rfl, le_rfl, by simp, ?_⟩
    intro i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    simp
  | succ k ih =>
    have hab' : ∀ i ≤ k, a (i + 1) ≤ b (i + 1) := fun i hi => hab (i + 1) (Nat.succ_le_succ hi)
    have hcov' : ∀ i < k, Covers f (Icc (a (i + 1)) (b (i + 1))) (Icc (a (i + 2)) (b (i + 2))) :=
      fun i hi => hcov (i + 1) (Nat.succ_lt_succ hi)
    obtain ⟨u₁, v₁, hu₁, huv₁, hv₁, himg₁, hsub₁⟩ := ih hab' hcov'
    obtain ⟨u₀, v₀, hu₀, huv₀, hv₀, himg₀⟩ :=
      covers_pullback (hab 0 (Nat.zero_le _)) huv₁ hf.continuousOn
        (Subset.trans (Icc_subset_Icc hu₁ hv₁) (hcov 0 (Nat.zero_lt_succ k)))
    refine ⟨u₀, v₀, hu₀, huv₀, hv₀, ?_, ?_⟩
    · rw [Function.iterate_succ, Set.image_comp, himg₀, himg₁]
    · intro i hi
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [Function.iterate_succ, Set.image_comp, himg₀, himg₁]
      · cases i with
        | zero => simp; exact Icc_subset_Icc hu₀ hv₀
        | succ i =>
          rw [Function.iterate_succ, Set.image_comp, himg₀]
          exact hsub₁ i (by omega)

/-- **Periodic-orbit interval-covering lemma**: if `I 0 → I 1 → ... → I k = I 0` is a
cycle of compact intervals (`k ≥ 1`) under a continuous map `f : ℝ → ℝ`, then there exists
`x ∈ I 0` such that `f^[k] x = x` and `∀ i ≤ k, f^[i] x ∈ I i`. -/
theorem periodic_of_covers_cycle {f : ℝ → ℝ} (hf : Continuous f)
    {k : ℕ} (_hk : 1 ≤ k) {a b : ℕ → ℝ} (hab : ∀ i ≤ k, a i ≤ b i)
    (hcov : ∀ i < k, Covers f (Icc (a i) (b i)) (Icc (a (i + 1)) (b (i + 1))))
    (hcyc : a k = a 0 ∧ b k = b 0) :
    ∃ x ∈ Icc (a 0) (b 0), f^[k] x = x ∧ ∀ i ≤ k, f^[i] x ∈ Icc (a i) (b i) := by
  obtain ⟨u, v, hu, huv, hv, himg, hsub⟩ := covers_chain_pullback hf hab hcov
  have hcov_k : Covers f^[k] (Icc u v) (Icc u v) := by
    dsimp [Covers]
    rw [himg, hcyc.1, hcyc.2]
    exact Icc_subset_Icc hu hv
  obtain ⟨x, hx, hfx⟩ := fixed_point_of_covers huv (hf.iterate k).continuousOn hcov_k
  refine ⟨x, Icc_subset_Icc hu hv hx, hfx, fun i hi => hsub i hi ⟨x, hx, rfl⟩⟩

/-! ### 3. Elementary Period Reductions (Period 1, Period 4 → 2, Powers of 2) -/

/-- Any continuous map `f : ℝ → ℝ` with a periodic point of period `m ≥ 2` has a fixed point
(minimal period `1`). -/
theorem period_one_of_period_ge_two {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} {m : ℕ} (hm : 2 ≤ m) (hper : minimalPeriod f x = m) :
    ∃ y : ℝ, minimalPeriod f y = 1 := by
  let S : Finset ℝ := (Finset.range m).image (fun i => f^[i] x)
  have hS_ne : S.Nonempty := ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩⟩
  let a := S.min' hS_ne
  let b := S.max' hS_ne
  have ha_mem : a ∈ S := Finset.min'_mem S hS_ne
  have hb_mem : b ∈ S := Finset.max'_mem S hS_ne
  have hfS : ∀ y ∈ S, f y ∈ S := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, hi, rfl⟩
    rw [Finset.mem_range] at hi
    rw [← Function.iterate_succ_apply' f i x]
    by_cases him : i + 1 = m
    · rw [Nat.succ_eq_add_one, him, ← hper, (isPeriodicPt_minimalPeriod f x).eq]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
    · exact Finset.mem_image.mpr ⟨i + 1, Finset.mem_range.mpr (by omega), rfl⟩
  have hfa : a ≤ f a := Finset.min'_le S (f a) (hfS a ha_mem)
  have hfb : f b ≤ b := Finset.le_max' S (f b) (hfS b hb_mem)
  have hab : a ≤ b := Finset.min'_le S b hb_mem
  let g : ℝ → ℝ := fun z => f z - z
  obtain ⟨y, _, hgy⟩ := intermediate_value_Icc' hab (hf.sub continuous_id).continuousOn
    ⟨show f b - b ≤ 0 by linarith, show 0 ≤ f a - a by linarith⟩
  have hfy : f y = y := sub_eq_zero.mp hgy
  exact ⟨y, minimalPeriod_eq_one_iff_isFixedPt.mpr hfy⟩

/-- Helper: sorted enumeration of a minimal-period-`m` orbit as `x : Fin m → ℝ` with `StrictMono x`
and a cyclic permutation `σ : Fin m → Fin m`. -/
private lemma sorted_orbit_of_minimalPeriod {f : ℝ → ℝ} {x₀ : ℝ} {m : ℕ}
    (hm : 1 ≤ m) (hper : minimalPeriod f x₀ = m) :
    ∃ (p : Fin m → ℝ) (σ : Fin m → Fin m),
      StrictMono p ∧ (∀ i : Fin m, f (p i) = p (σ i)) ∧
      (∀ i : Fin m, σ^[m] i = i) ∧ (∀ k, 0 < k → k < m → ∀ i : Fin m, σ^[k] i ≠ i) := by
  let S : Finset ℝ := (Finset.range m).image (fun i => f^[i] x₀)
  have hcard : S.card = m := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range m
    · intro i hi j hj hij
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      exact iterate_injOn_Iio_minimalPeriod (by rw [hper]; exact hi)
        (by rw [hper]; exact hj) hij
  let e := S.orderIsoOfFin hcard
  let p : Fin m → ℝ := fun i => (e i).1
  have hp_strict : StrictMono p := fun i j hij => e.strictMono hij
  have hp_mem : ∀ i : Fin m, p i ∈ S := fun i => (e i).2
  have hf_mem : ∀ i : Fin m, f (p i) ∈ S := by
    intro i
    rcases Finset.mem_image.mp (hp_mem i) with ⟨k, hk, hpk⟩
    rw [Finset.mem_range] at hk
    rw [← hpk, ← Function.iterate_succ_apply' f k x₀]
    by_cases hkm : k + 1 = m
    · rw [Nat.succ_eq_add_one, hkm, ← hper, (isPeriodicPt_minimalPeriod f x₀).eq]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm, rfl⟩
    · exact Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (by omega), rfl⟩
  let σ : Fin m → Fin m := fun i => e.symm ⟨f (p i), hf_mem i⟩
  have hfp : ∀ i : Fin m, f (p i) = p (σ i) := by
    intro i
    have := congrArg Subtype.val (e.apply_symm_apply ⟨f (p i), hf_mem i⟩)
    exact this.symm
  have hf_iter : ∀ k (i : Fin m), f^[k] (p i) = p (σ^[k] i) := by
    intro k i
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hfp, ih]
  refine ⟨p, σ, hp_strict, hfp, ?_, ?_⟩
  · intro i
    apply hp_strict.injective
    rw [← hf_iter]
    rcases Finset.mem_image.mp (hp_mem i) with ⟨j, _, hjp⟩
    rw [← hjp, ← Function.iterate_add_apply, Nat.add_comm m j, Function.iterate_add_apply,
      ← hper, (isPeriodicPt_minimalPeriod f x₀).eq]
  · intro k hk0 hkm i hfix
    have hfx : f^[k] (p i) = p i := by rw [hf_iter, hfix]
    rcases Finset.mem_image.mp (hp_mem i) with ⟨j, hj, hjp⟩
    have hper_j : IsPeriodicPt f k (f^[j] x₀) := by rwa [hjp]
    have hper_x₀ : IsPeriodicPt f k x₀ := by
      have : f^[j] (f^[k] x₀) = f^[j] x₀ := by
        rw [← Function.iterate_add_apply, Nat.add_comm j k, Function.iterate_add_apply]
        exact hper_j
      rw [Finset.mem_range] at hj
      have hm_per : f^[m] x₀ = x₀ := hper ▸ (isPeriodicPt_minimalPeriod f x₀).eq
      have h1 : f^[m - j] (f^[j] (f^[k] x₀)) = f^[m - j] (f^[j] x₀) := congrArg (f^[m - j]) this
      simp only [← Function.iterate_add_apply] at h1
      rw [← Nat.add_assoc, Nat.sub_add_cancel hj.le, Nat.add_comm m k,
        Function.iterate_add_apply, hm_per] at h1
      exact h1
    have hdvd : m ∣ k := hper ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp hper_x₀
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le_of_gt hkm)

/-! ### 4. Covering Helpers and Period 4 → Period 2 → Powers of 2 -/

private lemma covers_of_endpoints {f : ℝ → ℝ} (hf : Continuous f)
    {a b c d : ℝ} (hab : a ≤ b)
    (hc : min (f a) (f b) ≤ c) (hd : d ≤ max (f a) (f b)) :
    Covers f (Icc a b) (Icc c d) := by
  intro y hy
  by_cases hfab : f a ≤ f b
  · rw [min_eq_left hfab] at hc
    rw [max_eq_right hfab] at hd
    exact intermediate_value_Icc hab hf.continuousOn ⟨hc.trans hy.1, hy.2.trans hd⟩
  · have hfab' : f b ≤ f a := le_of_not_ge hfab
    rw [min_eq_right hfab'] at hc
    rw [max_eq_left hfab'] at hd
    exact intermediate_value_Icc' hab hf.continuousOn ⟨hc.trans hy.1, hy.2.trans hd⟩

private lemma two_cycle_of_nonfixed {f : ℝ → ℝ} (hf : Continuous f)
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    (hc₀ : Covers f (Icc a₀ b₀) (Icc a₁ b₁))
    (hc₁ : Covers f (Icc a₁ b₁) (Icc a₀ b₀))
    (hnf : ∀ z ∈ Icc a₀ b₀ ∩ Icc a₁ b₁, f z ≠ z) :
    ∃ y : ℝ, minimalPeriod f y = 2 := by
  let a : ℕ → ℝ := fun i => if i = 1 then a₁ else a₀
  let b : ℕ → ℝ := fun i => if i = 1 then b₁ else b₀
  have hab : ∀ i ≤ 2, a i ≤ b i := by
    intro i _
    dsimp [a, b]
    split_ifs <;> assumption
  have hcov : ∀ i < 2, Covers f (Icc (a i) (b i)) (Icc (a (i + 1)) (b (i + 1))) := by
    intro i hi
    interval_cases i
    · simpa [a, b] using hc₀
    · simpa [a, b] using hc₁
  obtain ⟨y, hy0, hy2, hyi⟩ := periodic_of_covers_cycle hf (by norm_num : 1 ≤ 2) hab hcov ⟨rfl, rfl⟩
  have hy1 : f y ∈ Icc a₁ b₁ := by
    have := hyi 1 (by norm_num)
    simpa [a, b] using this
  have hne : f y ≠ y := by
    intro hfix
    exact hnf y ⟨hy0, hfix ▸ hy1⟩ hfix
  have hper2 : IsPeriodicPt f 2 y := hy2
  have hdvd : minimalPeriod f y ∣ 2 := isPeriodicPt_iff_minimalPeriod_dvd.mp hper2
  have hpos : 0 < minimalPeriod f y :=
    Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd)
      omega)
  have hne1 : minimalPeriod f y ≠ 1 := fun h1 => hne (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
  have hle : minimalPeriod f y ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
  exact ⟨y, by omega⟩

private lemma covers_basic {f : ℝ → ℝ} (hf : Continuous f) {m : ℕ}
    {p : Fin m → ℝ} {σ : Fin m → Fin m} (hp : StrictMono p)
    (hfp : ∀ i : Fin m, f (p i) = p (σ i))
    (i j : ℕ) (hi : i + 1 < m) (hj : j + 1 < m)
    (hmin : min (σ ⟨i, by omega⟩).val (σ ⟨i + 1, hi⟩).val ≤ j)
    (hmax : j + 1 ≤ max (σ ⟨i, by omega⟩).val (σ ⟨i + 1, hi⟩).val) :
    Covers f (Icc (p ⟨i, by omega⟩) (p ⟨i + 1, hi⟩))
      (Icc (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩)) := by
  apply covers_of_endpoints hf (hp.monotone (by simp))
  · rw [hfp, hfp]
    rcases le_total (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) with h | h
    · rw [min_eq_left (hp.monotone h)]
      rw [min_eq_left (Fin.le_def.mp h)] at hmin
      exact hp.monotone hmin
    · rw [min_eq_right (hp.monotone h)]
      rw [min_eq_right (Fin.le_def.mp h)] at hmin
      exact hp.monotone hmin
  · rw [hfp, hfp]
    rcases le_total (σ ⟨i, by omega⟩) (σ ⟨i + 1, hi⟩) with h | h
    · rw [max_eq_right (hp.monotone h)]
      rw [max_eq_right (Fin.le_def.mp h)] at hmax
      exact hp.monotone hmax
    · rw [max_eq_left (hp.monotone h)]
      rw [max_eq_left (Fin.le_def.mp h)] at hmax
      exact hp.monotone hmax

/-- Any continuous map `f : ℝ → ℝ` with a periodic point of minimal period `4` has a
periodic point of minimal period `2`. -/
theorem period_two_of_period_four {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} (hper : minimalPeriod f x = 4) :
    ∃ y : ℝ, minimalPeriod f y = 2 := by
  obtain ⟨p, σ, hp, hfp, hσ4, hσ_lt⟩ := sorted_orbit_of_minimalPeriod (by norm_num) hper
  have h1 : σ 0 ≠ 0 := hσ_lt 1 (by norm_num) (by norm_num) 0
  have h2 : σ (σ 0) ≠ 0 := by simpa [Function.iterate_succ_apply'] using hσ_lt 2 (by norm_num) (by norm_num) 0
  have h3 : σ (σ (σ 0)) ≠ 0 := by simpa [Function.iterate_succ_apply'] using hσ_lt 3 (by norm_num) (by norm_num) 0
  have h4 : σ (σ (σ (σ 0))) = 0 := by simpa [Function.iterate_succ_apply'] using hσ4 0
  have h21 : σ (σ 0) ≠ σ 0 := hσ_lt 1 (by norm_num) (by norm_num) (σ 0)
  have h32 : σ (σ (σ 0)) ≠ σ (σ 0) := hσ_lt 1 (by norm_num) (by norm_num) (σ (σ 0))
  have h31 : σ (σ (σ 0)) ≠ σ 0 := by
    simpa [Function.iterate_succ_apply'] using hσ_lt 2 (by norm_num) (by norm_num) (σ 0)
  have hne_all : ∀ i : Fin 4, f (p i) ≠ p i := by
    intro i hi
    rw [hfp] at hi
    exact hσ_lt 1 (by norm_num) (by norm_num) i (hp.injective hi)
  have hdisjoint_02 : ∀ z ∈ Icc (p 0) (p 1) ∩ Icc (p 2) (p 3), f z ≠ z := by
    rintro z ⟨hz0, hz2⟩
    have : p 2 ≤ p 1 := hz2.1.trans hz0.2
    exact absurd (hp (by decide : (1 : Fin 4) < 2)) (not_lt_of_ge this)
  have hI01 : ∀ z ∈ Icc (p 0) (p 1) ∩ Icc (p 1) (p 2), f z ≠ z := by
    rintro z ⟨hz0, hz1⟩
    have : z = p 1 := le_antisymm hz0.2 hz1.1
    rw [this]; exact hne_all 1
  have hI12 : ∀ z ∈ Icc (p 1) (p 2) ∩ Icc (p 2) (p 3), f z ≠ z := by
    rintro z ⟨hz1, hz2⟩
    have : z = p 2 := le_antisymm hz1.2 hz2.1
    rw [this]; exact hne_all 2
  obtain ⟨a, ha⟩ : ∃ a, σ 0 = a := ⟨σ 0, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, σ a = b := ⟨σ a, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, σ b = c := ⟨σ b, rfl⟩
  rw [ha] at h1 h2 h3 h4 h21 h32 h31
  rw [hb] at h2 h3 h4 h21 h32 h31
  rw [hc] at h3 h4 h32 h31
  have ha0 : a ≠ 0 := h1
  have hb0 : b ≠ 0 := h2
  have hc0 : c ≠ 0 := h3
  have hba : b ≠ a := h21
  have hcb : c ≠ b := h32
  have hca : c ≠ a := h31
  fin_cases a
  · exact absurd rfl ha0
  · fin_cases b
    · exact absurd rfl hb0
    · exact absurd rfl hba
    · fin_cases c
      · exact absurd rfl hc0
      · exact absurd rfl hca
      · exact absurd rfl hcb
      · -- 0 → 1 → 2 → 3 → 0
        have hs1 : σ 1 = 2 := hb
        have hs2 : σ 2 = 3 := hc
        have hs3 : σ 3 = 0 := h4
        exact two_cycle_of_nonfixed hf (hp.monotone (by decide : (1 : Fin 4) ≤ 2))
          (hp.monotone (by decide : (2 : Fin 4) ≤ 3))
          (covers_basic hf hp hfp 1 2 (by omega) (by omega) (by simp [hs1, hs2]) (by simp [hs1, hs2]))
          (covers_basic hf hp hfp 2 1 (by omega) (by omega) (by simp [hs2, hs3]) (by simp [hs2, hs3]))
          hI12
    · fin_cases c
      · exact absurd rfl hc0
      · exact absurd rfl hca
      · -- 0 → 1 → 3 → 2 → 0
        have hs1 : σ 1 = 3 := hb
        have hs3 : σ 3 = 2 := hc
        have hs2 : σ 2 = 0 := h4
        exact two_cycle_of_nonfixed hf (hp.monotone (by decide : (0 : Fin 4) ≤ 1))
          (hp.monotone (by decide : (1 : Fin 4) ≤ 2))
          (covers_basic hf hp hfp 0 1 (by omega) (by omega) (by simp [ha, hs1]) (by simp [ha, hs1]))
          (covers_basic hf hp hfp 1 0 (by omega) (by omega) (by simp [hs1, hs2]) (by simp [hs1, hs2]))
          hI01
      · exact absurd rfl hcb
  · fin_cases b
    · exact absurd rfl hb0
    · fin_cases c
      · exact absurd rfl hc0
      · exact absurd rfl hcb
      · exact absurd rfl hca
      · -- 0 → 2 → 1 → 3 → 0
        have hs2 : σ 2 = 1 := hb
        have hs1 : σ 1 = 3 := hc
        have hs3 : σ 3 = 0 := h4
        exact two_cycle_of_nonfixed hf (hp.monotone (by decide : (0 : Fin 4) ≤ 1))
          (hp.monotone (by decide : (2 : Fin 4) ≤ 3))
          (covers_basic hf hp hfp 0 2 (by omega) (by omega) (by simp [ha, hs1]) (by simp [ha, hs1]))
          (covers_basic hf hp hfp 2 0 (by omega) (by omega) (by simp [hs2, hs3]) (by simp [hs2, hs3]))
          hdisjoint_02
    · exact absurd rfl hba
    · fin_cases c
      · exact absurd rfl hc0
      · -- 0 → 2 → 3 → 1 → 0
        have hs2 : σ 2 = 3 := hb
        have hs3 : σ 3 = 1 := hc
        have hs1 : σ 1 = 0 := h4
        exact two_cycle_of_nonfixed hf (hp.monotone (by decide : (0 : Fin 4) ≤ 1))
          (hp.monotone (by decide : (1 : Fin 4) ≤ 2))
          (covers_basic hf hp hfp 0 1 (by omega) (by omega) (by simp [ha, hs1]) (by simp [ha, hs1]))
          (covers_basic hf hp hfp 1 0 (by omega) (by omega) (by simp [hs1, hs2]) (by simp [hs1, hs2]))
          hI01
      · exact absurd rfl hca
      · exact absurd rfl hcb
  · fin_cases b
    · exact absurd rfl hb0
    · fin_cases c
      · exact absurd rfl hc0
      · exact absurd rfl hcb
      · -- 0 → 3 → 1 → 2 → 0
        have hs3 : σ 3 = 1 := hb
        have hs1 : σ 1 = 2 := hc
        have hs2 : σ 2 = 0 := h4
        exact two_cycle_of_nonfixed hf (hp.monotone (by decide : (0 : Fin 4) ≤ 1))
          (hp.monotone (by decide : (2 : Fin 4) ≤ 3))
          (covers_basic hf hp hfp 0 2 (by omega) (by omega) (by simp [ha, hs1]) (by simp [ha, hs1]))
          (covers_basic hf hp hfp 2 0 (by omega) (by omega) (by simp [hs2, hs3]) (by simp [hs2, hs3]))
          hdisjoint_02
      · exact absurd rfl hca
    · fin_cases c
      · exact absurd rfl hc0
      · -- 0 → 3 → 2 → 1 → 0
        have hs3 : σ 3 = 2 := hb
        have hs2 : σ 2 = 1 := hc
        have hs1 : σ 1 = 0 := h4
        exact two_cycle_of_nonfixed hf (hp.monotone (by decide : (0 : Fin 4) ≤ 1))
          (hp.monotone (by decide : (1 : Fin 4) ≤ 2))
          (covers_basic hf hp hfp 0 1 (by omega) (by omega) (by simp [ha, hs1]) (by simp [ha, hs1]))
          (covers_basic hf hp hfp 1 0 (by omega) (by omega) (by simp [hs1, hs2]) (by simp [hs1, hs2]))
          hI01
      · exact absurd rfl hcb
      · exact absurd rfl hca
    · exact absurd rfl hba

private lemma minimalPeriod_iterate_eq_four {f : ℝ → ℝ} {x : ℝ} {e : ℕ}
    (hper : minimalPeriod f x = 2 ^ (e + 2)) :
    minimalPeriod (f^[2 ^ e]) x = 4 := by
  have hper4 : IsPeriodicPt (f^[2 ^ e]) 4 x := by
    rw [IsPeriodicPt, ← Function.iterate_mul, show 2 ^ e * 4 = 2 ^ (e + 2) by ring]
    rw [← hper]
    exact (isPeriodicPt_minimalPeriod f x).eq
  have hdvd : minimalPeriod (f^[2 ^ e]) x ∣ 4 :=
    isPeriodicPt_iff_minimalPeriod_dvd.mp hper4
  have hpos : 0 < minimalPeriod (f^[2 ^ e]) x :=
    Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd)
      omega)
  have hle : minimalPeriod (f^[2 ^ e]) x ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  by_contra hne
  have hlt : minimalPeriod (f^[2 ^ e]) x < 4 := lt_of_le_of_ne hle hne
  have hper_f : IsPeriodicPt f (2 ^ e * minimalPeriod (f^[2 ^ e]) x) x := by
    rw [IsPeriodicPt, Function.iterate_mul]
    exact (isPeriodicPt_minimalPeriod (f^[2 ^ e]) x).eq
  have hdvd_f : 2 ^ (e + 2) ∣ 2 ^ e * minimalPeriod (f^[2 ^ e]) x :=
    hper ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp hper_f
  rw [show 2 ^ (e + 2) = 2 ^ e * 4 by ring] at hdvd_f
  have hdvd4 : 4 ∣ minimalPeriod (f^[2 ^ e]) x :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd_f
  exact absurd (Nat.le_of_dvd hpos hdvd4) (not_le_of_gt hlt)

/-- If a continuous map `f : ℝ → ℝ` has a periodic point of minimal period `2 ^ (e + 1)`,
then it has a periodic point of minimal period `2 ^ e`. -/
theorem period_power_two_pred {f : ℝ → ℝ} (hf : Continuous f) {e : ℕ}
    {x : ℝ} (hper : minimalPeriod f x = 2 ^ (e + 1)) :
    ∃ y : ℝ, minimalPeriod f y = 2 ^ e := by
  cases e with
  | zero =>
    simpa using period_one_of_period_ge_two hf (by norm_num : 2 ≤ 2 ^ 1) hper
  | succ e' =>
    have hg : Continuous (f^[2 ^ e']) := hf.iterate (2 ^ e')
    have hper_g : minimalPeriod (f^[2 ^ e']) x = 4 := minimalPeriod_iterate_eq_four hper
    obtain ⟨y, hy⟩ := period_two_of_period_four hg hper_g
    have hy_per : IsPeriodicPt f (2 ^ (e' + 1)) y := by
      have h2 : (f^[2 ^ e'])^[2] y = y := by
        have h2' := (isPeriodicPt_minimalPeriod (f^[2 ^ e']) y).eq
        rwa [hy] at h2'
      rwa [← Function.iterate_mul, show 2 ^ e' * 2 = 2 ^ (e' + 1) by ring] at h2
    have hdvd : minimalPeriod f y ∣ 2 ^ (e' + 1) :=
      isPeriodicPt_iff_minimalPeriod_dvd.mp hy_per
    obtain ⟨k, hk, hp_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    have hnot : ¬ (minimalPeriod f y ∣ 2 ^ e') := by
      intro hdvd_e
      have hy1 : (f^[2 ^ e'])^[1] y = y := by
        simpa using (isPeriodicPt_iff_minimalPeriod_dvd.mpr hdvd_e).eq
      have hdvd1 : minimalPeriod (f^[2 ^ e']) y ∣ 1 :=
        isPeriodicPt_iff_minimalPeriod_dvd.mp hy1
      rw [hy] at hdvd1
      omega
    have hk_eq : k = e' + 1 := by
      by_contra hkne
      have hkle : k ≤ e' := by omega
      exact hnot (hp_eq ▸ Nat.pow_dvd_pow 2 hkle)
    exact ⟨y, by rw [hp_eq, hk_eq]⟩

/-! ### 5. Odd Periods, Stefan Cycles, and Sharkovskii's Theorem -/

private lemma contiguous_cover (g : ℕ → ℕ) {l r k : ℕ} (_hlr : l < r)
    (hmin : ∃ u, l ≤ u ∧ u ≤ r ∧ g u ≤ k)
    (hmax : ∃ u, l ≤ u ∧ u ≤ r ∧ k + 1 ≤ g u) :
    ∃ u, l ≤ u ∧ u < r ∧ min (g u) (g (u + 1)) ≤ k ∧ k + 1 ≤ max (g u) (g (u + 1)) := by
  obtain ⟨u₁, hu₁l, hu₁r, hgu₁⟩ := hmin
  obtain ⟨u₂, hu₂l, hu₂r, hgu₂⟩ := hmax
  have hne : u₁ ≠ u₂ := fun h => by subst h; omega
  rcases lt_or_gt_of_ne hne with h12 | h21
  · let S := (Finset.Ico u₁ u₂).filter (fun u => g u ≤ k)
    have hS : S.Nonempty := ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h12⟩, hgu₁⟩⟩
    let u := S.max' hS
    have hu_mem := Finset.mem_filter.mp (S.max'_mem hS)
    have hu_ico := Finset.mem_Ico.mp hu_mem.1
    have hu_gt : k + 1 ≤ g (u + 1) := by
      by_cases hu1 : u + 1 = u₂
      · rw [hu1]; exact hgu₂
      · by_contra hle
        have hle' : g (u + 1) ≤ k := by omega
        have hmem : u + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hle'⟩
        have := Finset.le_max' S (u + 1) hmem
        omega
    exact ⟨u, by omega, by omega, min_le_of_left_le hu_mem.2, le_max_of_le_right hu_gt⟩
  · let S := (Finset.Ico u₂ u₁).filter (fun u => k + 1 ≤ g u)
    have hS : S.Nonempty := ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, h21⟩, hgu₂⟩⟩
    let u := S.max' hS
    have hu_mem := Finset.mem_filter.mp (S.max'_mem hS)
    have hu_ico := Finset.mem_Ico.mp hu_mem.1
    have hu_le : g (u + 1) ≤ k := by
      by_cases hu1 : u + 1 = u₁
      · rw [hu1]; exact hgu₁
      · by_contra hgt
        have hgt' : k + 1 ≤ g (u + 1) := by omega
        have hmem : u + 1 ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hgt'⟩
        have := Finset.le_max' S (u + 1) hmem
        omega
    exact ⟨u, by omega, by omega, min_le_of_right_le hu_le, le_max_of_le_left hu_mem.2⟩

private lemma cycle_orbit_surjective {m : ℕ} (_hm : 1 ≤ m) {σ : Fin m → Fin m}
    (_hσ_m : ∀ i, σ^[m] i = i) (hσ_lt : ∀ k, 0 < k → k < m → ∀ i, σ^[k] i ≠ i)
    (a : Fin m) : Function.Surjective (fun k : Fin m => σ^[k.val] a) := by
  apply Finite.injective_iff_surjective.mp
  intro k₁ k₂ hk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hdiff : σ^[k₂.val - k₁.val] (σ^[k₁.val] a) = σ^[k₁.val] a := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact hk.symm
    exact hσ_lt (k₂.val - k₁.val) (by omega) (by omega) (σ^[k₁.val] a) hdiff
  · have hdiff : σ^[k₁.val - k₂.val] (σ^[k₂.val] a) = σ^[k₂.val] a := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact hk
    exact hσ_lt (k₁.val - k₂.val) (by omega) (by omega) (σ^[k₂.val] a) hdiff

private lemma cycle_inj {m : ℕ} (hm : 1 ≤ m) {σ : Fin m → Fin m}
    (hσ_m : ∀ i, σ^[m] i = i) : Function.Injective σ := by
  intro i j hij
  have h := congrArg (σ^[m - 1]) hij
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, hσ_m] at h
  rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hm, hσ_m] at h
  exact h

private def OEdge {m : ℕ} (σ : Fin m → Fin m) (i j : ℕ) : Prop :=
  ∃ (hi : i + 1 < m) (_hj : j + 1 < m),
    min (σ ⟨i, by omega⟩).val (σ ⟨i + 1, hi⟩).val ≤ j ∧
    j + 1 ≤ max (σ ⟨i, by omega⟩).val (σ ⟨i + 1, hi⟩).val

private inductive OReach {m : ℕ} (σ : Fin m → Fin m) (a : ℕ) : ℕ → ℕ → Prop
  | zero : OReach σ a 0 a
  | step {t i j : ℕ} : OReach σ a t i → OEdge σ i j → OReach σ a (t + 1) j
  | stay {t j : ℕ} : OReach σ a t j → OReach σ a (t + 1) j

private lemma oreach_all {m₀ : ℕ} (hm3 : 3 ≤ m₀) (σ : Fin m₀ → Fin m₀)
    (hσ_m : ∀ i, σ^[m₀] i = i) (hσ_lt : ∀ k, 0 < k → k < m₀ → ∀ i, σ^[k] i ≠ i)
    {a : ℕ} (ha1 : a + 1 < m₀)
    (hsa : a + 1 ≤ (σ ⟨a, by omega⟩).val) (hsa1 : (σ ⟨a + 1, ha1⟩).val ≤ a)
    {j : ℕ} (hj : j + 1 < m₀) : ∃ t, OReach σ a t j := by
  classical
  let R : Finset ℕ := (Finset.range (m₀ - 1)).filter (fun u => ∃ t, OReach σ a t u)
  have haR : a ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), 0, .zero⟩
  have hR_closed : ∀ u ∈ R, ∀ v, OEdge σ u v → v ∈ R := by
    intro u hu v huv
    rcases Finset.mem_filter.mp hu with ⟨_, t, ht⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by obtain ⟨_, hv, _⟩ := huv; omega),
      t + 1, .step ht huv⟩
  let Lset := (Finset.range (a + 1)).filter (fun l => ∀ u, l ≤ u → u ≤ a → u ∈ R)
  have hL_ne : Lset.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    fun u h1 h2 => by rw [le_antisymm h2 h1]; exact haR⟩⟩
  let l := Lset.min' hL_ne
  have hl_mem := Finset.mem_filter.mp (Lset.min'_mem hL_ne)
  have hl_le_a : l ≤ a := by have := Finset.mem_range.mp hl_mem.1; omega
  let Rset := (Finset.Icc (a + 1) (m₀ - 1)).filter (fun r => ∀ u, a ≤ u → u < r → u ∈ R)
  have hR_ne : Rset.Nonempty := ⟨a + 1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
    fun u h1 h2 => by rw [show u = a by omega]; exact haR⟩⟩
  let r := Rset.max' hR_ne
  have hr_mem := Finset.mem_filter.mp (Rset.max'_mem hR_ne)
  have hr_icc := Finset.mem_Icc.mp hr_mem.1
  have hlr_R : ∀ u, l ≤ u → u < r → u ∈ R := fun u h1 h2 => by
    rcases le_or_gt u a with hua | hua
    · exact hl_mem.2 u h1 hua
    · exact hr_mem.2 u hua.le h2
  let V := Finset.Icc l r
  have hV_ne : V.Nonempty := ⟨a, Finset.mem_Icc.mpr ⟨hl_le_a, by omega⟩⟩
  let g : ℕ → ℕ := fun v => if hv : v < m₀ then (σ ⟨v, hv⟩).val else 0
  let Simg := V.image g
  have hSimg_ne : Simg.Nonempty := hV_ne.image g
  let mn := Simg.min' hSimg_ne
  let mx := Simg.max' hSimg_ne
  have hmn_mem : ∃ u, l ≤ u ∧ u ≤ r ∧ g u = mn := by
    obtain ⟨u, hu, hgu⟩ := Finset.mem_image.mp (Finset.min'_mem Simg hSimg_ne)
    exact ⟨u, (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2, hgu⟩
  have hmx_mem : ∃ u, l ≤ u ∧ u ≤ r ∧ g u = mx := by
    obtain ⟨u, hu, hgu⟩ := Finset.mem_image.mp (Finset.max'_mem Simg hSimg_ne)
    exact ⟨u, (Finset.mem_Icc.mp hu).1, (Finset.mem_Icc.mp hu).2, hgu⟩
  have hga : g a = (σ ⟨a, by omega⟩).val := by simp [g, show a < m₀ by omega]
  have hga1 : g (a + 1) = (σ ⟨a + 1, ha1⟩).val := by simp [g, ha1]
  have hmn_le_a : mn ≤ a :=
    (Finset.min'_le Simg (g (a + 1)) (Finset.mem_image.mpr
      ⟨a + 1, Finset.mem_Icc.mpr ⟨by omega, hr_icc.1⟩, rfl⟩)).trans (hga1 ▸ hsa1)
  have ha1_le_mx : a + 1 ≤ mx :=
    hsa.trans (hga ▸ Finset.le_max' Simg (g a) (Finset.mem_image.mpr
      ⟨a, Finset.mem_Icc.mpr ⟨hl_le_a, by omega⟩, rfl⟩))
  have hcov_mn_mx : ∀ k, mn ≤ k → k < mx → k ∈ R := by
    intro k hk1 hk2
    obtain ⟨u, hul, hur, hmin_u, hmax_u⟩ := contiguous_cover g (by omega : l < r)
      (by obtain ⟨u, hu1, hu2, hgu⟩ := hmn_mem; exact ⟨u, hu1, hu2, hgu ▸ hk1⟩)
      (by obtain ⟨u, hu1, hu2, hgu⟩ := hmx_mem; exact ⟨u, hu1, hu2, hgu ▸ hk2⟩)
    have hu_R : u ∈ R := hlr_R u hul hur
    have hgu_eq : g u = (σ ⟨u, by omega⟩).val := by simp [g, show u < m₀ by omega]
    have hgu1_eq : g (u + 1) = (σ ⟨u + 1, by omega⟩).val := by simp [g, show u + 1 < m₀ by omega]
    rw [hgu_eq, hgu1_eq] at hmin_u hmax_u
    exact hR_closed u hu_R k ⟨by omega, by omega, hmin_u, hmax_u⟩
  have hl_le_mn : l ≤ mn := by
    by_contra hlt
    have hmn_lt_l : mn < l := by omega
    have hl_gt_0 : 0 < l := by omega
    have hl1_mem : l - 1 ∈ Lset := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), fun u hu1 hu2 => by
        by_cases hul : u = l - 1
        · rw [hul]; exact hcov_mn_mx (l - 1) (by omega) (by omega)
        · exact hl_mem.2 u (by omega) hu2⟩
    have := Finset.min'_le Lset (l - 1) hl1_mem
    omega
  have hmx_lt : mx < m₀ := by
    obtain ⟨u, _, _, hgu⟩ := hmx_mem
    dsimp [g] at hgu
    split_ifs at hgu with hu
    · rw [← hgu]; exact (σ ⟨u, hu⟩).isLt
    · omega
  have hmx_le_r : mx ≤ r := by
    by_contra hlt
    have hr_lt_mx : r < mx := by omega
    have hr_lt_m : r < m₀ - 1 := by omega
    have hr1_mem : r + 1 ∈ Rset := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun u hu1 hu2 => by
        by_cases hur : u = r
        · rw [hur]; exact hcov_mn_mx r (by omega) (by omega)
        · exact hr_mem.2 u hu1 (by omega)⟩
    have := Finset.le_max' Rset (r + 1) hr1_mem
    omega
  have hinv : ∀ v : Fin m₀, l ≤ v.val ∧ v.val ≤ r → l ≤ (σ v).val ∧ (σ v).val ≤ r := by
    intro v ⟨hv1, hv2⟩
    have hgv : g v.val = (σ v).val := by simp [g, v.isLt]
    have hmem : (σ v).val ∈ Simg := hgv ▸ Finset.mem_image.mpr
      ⟨v.val, Finset.mem_Icc.mpr ⟨hv1, hv2⟩, rfl⟩
    exact ⟨hl_le_mn.trans (Finset.min'_le Simg _ hmem),
      (Finset.le_max' Simg _ hmem).trans hmx_le_r⟩
  have hiter : ∀ k : ℕ, l ≤ (σ^[k] ⟨a, by omega⟩).val ∧ (σ^[k] ⟨a, by omega⟩).val ≤ r := by
    intro k
    induction k with
    | zero => simpa using ⟨hl_le_a, by omega⟩
    | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have hj_V : l ≤ j ∧ j ≤ r := by
    obtain ⟨k, hk⟩ := cycle_orbit_surjective (by omega : 1 ≤ m₀) hσ_m hσ_lt
      ⟨a, by omega⟩ ⟨j, by omega⟩
    dsimp only at hk
    have := hiter k.val
    rw [hk] at this
    exact this
  have hj_lt_r : j < r := by
    by_contra hjr
    have hj_eq_r : j = r := by omega
    have hj1_V : l ≤ j + 1 ∧ j + 1 ≤ r := by
      obtain ⟨k, hk⟩ := cycle_orbit_surjective (by omega : 1 ≤ m₀) hσ_m hσ_lt
        ⟨a, by omega⟩ ⟨j + 1, hj⟩
      dsimp only at hk
      have := hiter k.val
      rw [hk] at this
      exact this
    omega
  exact (Finset.mem_filter.mp (hlr_R j hj_V.1 hj_lt_r)).2

private lemma exists_back_edge {m₀ : ℕ} (hm3 : 3 ≤ m₀) (hm_odd : Odd m₀)
    (σ : Fin m₀ → Fin m₀) (hσ_m : ∀ i, σ^[m₀] i = i)
    {a : ℕ} (ha1 : a + 1 < m₀)
    (hsa : a + 1 ≤ (σ ⟨a, by omega⟩).val) (hsa1 : (σ ⟨a + 1, ha1⟩).val ≤ a) :
    ∃ j, j + 1 < m₀ ∧ j ≠ a ∧ OEdge σ j a := by
  by_contra hno
  push Not at hno
  have hsame : ∀ k (hk : k + 1 < m₀), k ≠ a →
      (((σ ⟨k, by omega⟩).val ≤ a) ↔ ((σ ⟨k + 1, hk⟩).val ≤ a)) := by
    intro k hk hka
    have hnot := hno k hk hka
    simp only [OEdge, not_exists, not_and, not_le] at hnot
    by_cases h1 : (σ ⟨k, by omega⟩).val ≤ a <;> by_cases h2 : (σ ⟨k + 1, by omega⟩).val ≤ a
    · simp [h1, h2]
    · exfalso
      have hmin : min (σ ⟨k, by omega⟩).val (σ ⟨k + 1, hk⟩).val ≤ a := min_le_of_left_le h1
      have hmax : a + 1 ≤ max (σ ⟨k, by omega⟩).val (σ ⟨k + 1, hk⟩).val :=
        le_max_of_le_right (by omega)
      have hlt := hnot hk ha1 hmin
      omega
    · exfalso
      have hmin : min (σ ⟨k, by omega⟩).val (σ ⟨k + 1, hk⟩).val ≤ a := min_le_of_right_le h2
      have hmax : a + 1 ≤ max (σ ⟨k, by omega⟩).val (σ ⟨k + 1, hk⟩).val :=
        le_max_of_le_left (by omega)
      have hlt := hnot hk ha1 hmin
      omega
    · simp [h1, h2]
  have hleft : ∀ v, v ≤ a → ∀ hv : v < m₀, a + 1 ≤ (σ ⟨v, hv⟩).val := by
    intro v hv hv_lt
    obtain ⟨d, rfl⟩ : ∃ d, v = a - d := ⟨a - v, by omega⟩
    induction d with
    | zero => simpa using hsa
    | succ d ih =>
      by_cases hd : a < d + 1
      · have : a - (d + 1) = a - d := by omega
        have h_eq : (⟨a - (d + 1), hv_lt⟩ : Fin m₀) = ⟨a - d, by omega⟩ := Fin.ext this
        rw [h_eq]; exact ih (by omega) (by omega)
      · have h_eq := hsame (a - (d + 1)) (by omega) (by omega)
        have h_next : a - (d + 1) + 1 = a - d := by omega
        have ih' := ih (by omega) (by omega)
        simp only [h_next] at h_eq
        have h_fin : (⟨a - (d + 1), hv_lt⟩ : Fin m₀) = ⟨a - (d + 1), by omega⟩ := rfl
        omega
  have hright : ∀ v, a + 1 ≤ v → ∀ hv : v < m₀, (σ ⟨v, hv⟩).val ≤ a := by
    intro v hv hv_lt
    obtain ⟨d, rfl⟩ : ∃ d, v = a + 1 + d := ⟨v - (a + 1), by omega⟩
    induction d with
    | zero => simpa using hsa1
    | succ d ih =>
      have h_eq := hsame (a + 1 + d) (by omega) (by omega)
      have ih' := ih (by omega) (by omega)
      have h_prev : a + 1 + d + 1 = a + 1 + (d + 1) := by omega
      simp only [h_prev] at h_eq
      exact h_eq.mp ih'
  have hinj := cycle_inj (by omega : 1 ≤ m₀) hσ_m
  let A : Finset (Fin m₀) := Finset.univ.filter (fun v => v.val ≤ a)
  let B : Finset (Fin m₀) := Finset.univ.filter (fun v => a + 1 ≤ v.val)
  have hAB : A.image σ ⊆ B := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv' := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleft v.val hv' v.isLt⟩
  have hBA : B.image σ ⊆ A := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    have hv' := (Finset.mem_filter.mp hv).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hright v.val hv' v.isLt⟩
  have hcard_le1 : A.card ≤ B.card := by
    rw [← Finset.card_image_of_injective A hinj]
    exact Finset.card_le_card hAB
  have hcard_le2 : B.card ≤ A.card := by
    rw [← Finset.card_image_of_injective B hinj]
    exact Finset.card_le_card hBA
  have hAB_eq : A.card = B.card := le_antisymm hcard_le1 hcard_le2
  have hdisj : Disjoint A B := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
  have hunion : A ∪ B = Finset.univ := by
    ext v
    dsimp only [A, B]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases le_or_gt v.val a with h | h
    · exact Or.inl h
    · exact Or.inr (Nat.succ_le_of_lt h)
  have hsum : A.card + B.card = m₀ := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have h_even : Even (A.card + B.card) := by
    rw [hAB_eq]; exact ⟨B.card, by ring⟩
  rw [hsum] at h_even
  exact absurd hm_odd (Nat.not_odd_iff_even.mpr h_even)

private lemma oreach_le_of_edge {m₀ : ℕ} {σ : Fin m₀ → Fin m₀} {a u v t : ℕ}
    (hu : OReach σ a t u) (huv : OEdge σ u v) : OReach σ a (t + 1) v :=
  .step hu huv

private lemma odd_cycle_path {f : ℝ → ℝ} (hf : Continuous f) {m₀ : ℕ} (hm3 : 3 ≤ m₀)
    (hm_odd : Odd m₀)
    (hmin : ∀ k, 3 ≤ k → k < m₀ → Odd k → ¬ ∃ z : ℝ, minimalPeriod f z = k)
    {p : Fin m₀ → ℝ} {σ : Fin m₀ → Fin m₀} (hp : StrictMono p)
    (hfp : ∀ i : Fin m₀, f (p i) = p (σ i))
    (hσ_m : ∀ i, σ^[m₀] i = i) (hσ_lt : ∀ k, 0 < k → k < m₀ → ∀ i, σ^[k] i ≠ i)
    {a : ℕ} (ha1 : a + 1 < m₀)
    (hsa : a + 1 ≤ (σ ⟨a, by omega⟩).val) (hsa1 : (σ ⟨a + 1, ha1⟩).val ≤ a) :
    ∃ seq : ℕ → ℕ,
      seq 0 = a ∧
      (∀ t ≤ m₀ - 2, seq t + 1 < m₀) ∧
      (∀ t < m₀ - 2, OEdge σ (seq t) (seq (t + 1))) ∧
      OEdge σ (seq (m₀ - 2)) a ∧
      Function.Injective (fun t : Fin (m₀ - 1) => seq t.val) ∧
      (∀ t < m₀ - 2, ∀ u, OEdge σ (seq t) u →
        ∃ s ≤ t + 1, seq s = u) ∧
      (∀ t, 1 ≤ t → t < m₀ - 2 → ¬ OEdge σ (seq t) a) := by
  classical
  have hreach : ∀ j, j + 1 < m₀ → ∃ t, OReach σ a t j :=
    fun j hj => oreach_all hm3 σ hσ_m hσ_lt ha1 hsa hsa1 hj
  let dist : ∀ j, j + 1 < m₀ → ℕ := fun j hj => Nat.find (hreach j hj)
  have hdist_spec : ∀ j hj, OReach σ a (dist j hj) j := fun j hj => Nat.find_spec (hreach j hj)
  have hdist_min : ∀ j hj t, t < dist j hj → ¬ OReach σ a t j :=
    fun j hj t ht => Nat.find_min (hreach j hj) ht
  have hdist_a : dist a ha1 = 0 :=
    Nat.eq_zero_of_le_zero (Nat.find_min' (hreach a ha1) .zero)
  have hdist_edge : ∀ u hu v hv, OEdge σ u v → dist v hv ≤ dist u hu + 1 := by
    intro u hu v hv huv
    exact Nat.find_min' (hreach v hv) (.step (hdist_spec u hu) huv)
  have hpred : ∀ j hj, 0 < dist j hj →
      ∃ u, ∃ hu : u + 1 < m₀, dist u hu + 1 = dist j hj ∧ OEdge σ u j := by
    intro j hj hpos
    have hsp := hdist_spec j hj
    generalize hd_eq : dist j hj = d at hsp
    cases hsp with
    | zero => omega
    | stay hprev => exact absurd hprev (hdist_min j hj _ (by omega))
    | step hprev huv =>
      rename_i t u
      have hu : u + 1 < m₀ := by obtain ⟨hu, _⟩ := huv; exact hu
      have htu : dist u hu = t := by
        have h1 : dist u hu ≤ t := Nat.find_min' (hreach u hu) hprev
        have h2 : dist j hj ≤ dist u hu + 1 := hdist_edge u hu j hj huv
        omega
      exact ⟨u, hu, by omega, huv⟩
  have hpath_of : ∀ j hj, ∃ seq : ℕ → ℕ,
      seq 0 = a ∧ seq (dist j hj) = j ∧
      (∀ t ≤ dist j hj, ∃ ht : seq t + 1 < m₀, dist (seq t) ht = t) ∧
      (∀ t < dist j hj, OEdge σ (seq t) (seq (t + 1))) := by
    intro j hj
    obtain ⟨d, hd⟩ : ∃ d, dist j hj = d := ⟨dist j hj, rfl⟩
    induction d generalizing j with
    | zero =>
      have hja : j = a := by
        have := hd ▸ hdist_spec j hj
        cases this; rfl
      refine ⟨fun _ => a, rfl, by rw [hd, hja], ?_, ?_⟩
      · intro t ht; rw [hd] at ht; obtain rfl : t = 0 := by omega
        exact ⟨ha1, hdist_a⟩
      · intro t ht; rw [hd] at ht; omega
    | succ d ih =>
      obtain ⟨u, hu, hud, huv⟩ := hpred j hj (by omega)
      have hud' : dist u hu = d := by omega
      obtain ⟨seq₀, h0, hseqd, hdist_seq, hedges⟩ := ih u hu hud'
      refine ⟨fun t => if t = d + 1 then j else seq₀ t, by simp [h0], by simp [hd], ?_, ?_⟩
      · intro t ht
        rw [hd] at ht
        by_cases htd : t = d + 1
        · rw [htd]; simp; exact ⟨hj, hd⟩
        · simp only [htd, ↓reduceIte]
          exact hdist_seq t (by omega)
      · intro t ht
        rw [hd] at ht
        by_cases htd : t = d
        · rw [htd]
          rw [hud'] at hseqd
          dsimp only
          have h1 : (if d = d + 1 then j else seq₀ d) = u := by simp [hseqd]
          have h2 : (if d + 1 = d + 1 then j else seq₀ (d + 1)) = j := by simp
          rw [h1, h2]; exact huv
        · have h1 : t ≠ d + 1 := by omega
          have h2 : t + 1 ≠ d + 1 := by omega
          dsimp only
          simp only [h1, h2, ↓reduceIte]
          exact hedges t (by omega)
  have hdist_eq : ∀ j₁ h₁ j₂ h₂, j₁ = j₂ → dist j₁ h₁ = dist j₂ h₂ := by
    rintro j₁ h₁ j₂ h₂ rfl; rfl
  have hdist_le : ∀ j hj, dist j hj ≤ m₀ - 2 := by
    intro j hj
    obtain ⟨seq, _, _, hdist_seq, _⟩ := hpath_of j hj
    by_contra hgt
    have hge : m₀ - 1 ≤ dist j hj := by omega
    let f_inj : Fin m₀ → Fin (m₀ - 1) := fun t =>
      have ht := hdist_seq t.val (by omega)
      ⟨seq t.val, by have := ht.choose; omega⟩
    have hinj : Function.Injective f_inj := by
      intro t₁ t₂ ht
      have h1 := (hdist_seq t₁.val (by omega)).choose_spec
      have h2 := (hdist_seq t₂.val (by omega)).choose_spec
      have hseq_eq : seq t₁.val = seq t₂.val := congrArg Fin.val ht
      have hdeq : dist (seq t₁.val) (hdist_seq t₁.val (by omega)).choose =
          dist (seq t₂.val) (hdist_seq t₂.val (by omega)).choose :=
        hdist_eq (seq t₁.val) (hdist_seq t₁.val (by omega)).choose
          (seq t₂.val) (hdist_seq t₂.val (by omega)).choose hseq_eq
      exact Fin.ext (by omega)
    have := Fintype.card_le_of_injective f_inj hinj
    simp at this
    omega
  obtain ⟨j, hj, hja, hja_edge⟩ := exists_back_edge hm3 hm_odd σ hσ_m ha1 hsa hsa1
  have hdj_pos : 0 < dist j hj := by
    by_contra h0
    have h0' : dist j hj = 0 := by omega
    have := h0' ▸ hdist_spec j hj
    cases this
    exact hja rfl
  have hback_dist : ∀ j' (hj' : j' + 1 < m₀), j' ≠ a → OEdge σ j' a → dist j' hj' = m₀ - 2 := by
    intro j' hj' hj'a hj'_edge
    by_contra hne
    have hlt : dist j' hj' < m₀ - 2 := lt_of_le_of_ne (hdist_le j' hj') hne
    obtain ⟨seq, hseq0, hseqd, hdist_seq, hedges⟩ := hpath_of j' hj'
    let d := dist j' hj'
    have hdj'_pos : 0 < dist j' hj' := by
      by_contra h0
      have h0' : dist j' hj' = 0 := by omega
      have := h0' ▸ hdist_spec j' hj'
      cases this
      exact hj'a rfl
    have hne_fix : ∀ z ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) ∩
        Icc (p ⟨seq 1, by have := (hdist_seq 1 (by omega)).choose; omega⟩)
            (p ⟨seq 1 + 1, (hdist_seq 1 (by omega)).choose⟩), f z ≠ z := by
      intro z ⟨hz0, hz1⟩ hfz
      have hseq1_ne : seq 1 ≠ a := by
        intro h1a
        have h1 := (hdist_seq 1 (by omega)).choose_spec
        simp only [h1a] at h1
        rw [hdist_a] at h1
        omega
      have hz_end : z = p ⟨a, by omega⟩ ∨ z = p ⟨a + 1, ha1⟩ := by
        rcases lt_or_gt_of_ne hseq1_ne with hlt1 | hgt1
        · have : z = p ⟨a, by omega⟩ :=
            le_antisymm (hz1.2.trans (hp.monotone (by simp [Fin.le_def]; omega))) hz0.1
          exact Or.inl this
        · have : z = p ⟨a + 1, ha1⟩ :=
            le_antisymm hz0.2 ((hp.monotone (by simp [Fin.le_def]; omega)).trans hz1.1)
          exact Or.inr this
      rcases hz_end with rfl | rfl
      · rw [hfp] at hfz
        exact hσ_lt 1 (by norm_num) (by omega) ⟨a, by omega⟩ (hp.injective hfz)
      · rw [hfp] at hfz
        exact hσ_lt 1 (by norm_num) (by omega) ⟨a + 1, ha1⟩ (hp.injective hfz)
    by_cases hodd : Odd (d + 1)
    · have hk3 : 3 ≤ d + 1 := by
        have h2 : d + 1 ≠ 2 := by rintro h2; rw [h2] at hodd; exact absurd hodd (by decide)
        omega
      let A : ℕ → ℝ := fun t =>
        if t = d + 1 then p ⟨a, by omega⟩
        else if ht : t ≤ d then p ⟨seq t, by have := (hdist_seq t ht).choose; omega⟩
        else 0
      let B : ℕ → ℝ := fun t =>
        if t = d + 1 then p ⟨a + 1, ha1⟩
        else if ht : t ≤ d then p ⟨seq t + 1, (hdist_seq t ht).choose⟩
        else 0
      have hab : ∀ t ≤ d + 1, A t ≤ B t := by
        intro t ht
        dsimp [A, B]
        split_ifs with h1 h2
        · exact hp.monotone (by simp)
        · exact hp.monotone (by simp)
        · omega
      have hcov : ∀ t < d + 1, Covers f (Icc (A t) (B t)) (Icc (A (t + 1)) (B (t + 1))) := by
        intro t ht
        by_cases htd : t = d
        · subst htd
          have hA1 : A d = p ⟨j', by omega⟩ := by
            dsimp only [A]; split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; rw [hseqd]))
          have hB1 : B d = p ⟨j' + 1, hj'⟩ := by
            dsimp only [B]; split_ifs <;> first | omega | (congr 1; exact Fin.ext (by dsimp; rw [hseqd]))
          have hA2 : A (d + 1) = p ⟨a, by omega⟩ := by dsimp only [A]; split_ifs <;> first | rfl | omega
          have hB2 : B (d + 1) = p ⟨a + 1, ha1⟩ := by dsimp only [B]; split_ifs <;> first | rfl | omega
          rw [hA1, hB1, hA2, hB2]
          obtain ⟨_, _, hmn, hmx⟩ := hj'_edge
          exact covers_basic hf hp hfp j' a hj' ha1 hmn hmx
        · have htd_lt : t < d := by omega
          have h1 : t ≠ d + 1 := by omega
          have h2 : t + 1 ≠ d + 1 := by omega
          have ht_le : t ≤ d := htd_lt.le
          have ht1_le : t + 1 ≤ d := by omega
          have hA1 : A t = p ⟨seq t, by have := (hdist_seq t ht_le).choose; omega⟩ := by
            dsimp only [A]; simp only [h1, ↓reduceIte, ht_le, ↓reduceDIte]
          have hB1 : B t = p ⟨seq t + 1, (hdist_seq t ht_le).choose⟩ := by
            dsimp only [B]; simp only [h1, ↓reduceIte, ht_le, ↓reduceDIte]
          have hA2 : A (t + 1) = p ⟨seq (t + 1), by have := (hdist_seq (t + 1) ht1_le).choose; omega⟩ := by
            dsimp only [A]; simp only [h2, ↓reduceIte, ht1_le, ↓reduceDIte]
          have hB2 : B (t + 1) = p ⟨seq (t + 1) + 1, (hdist_seq (t + 1) ht1_le).choose⟩ := by
            dsimp only [B]; simp only [h2, ↓reduceIte, ht1_le, ↓reduceDIte]
          rw [hA1, hB1, hA2, hB2]
          obtain ⟨_, _, hmn, hmx⟩ := hedges t htd_lt
          exact covers_basic hf hp hfp (seq t) (seq (t + 1))
            (hdist_seq t ht_le).choose (hdist_seq (t + 1) ht1_le).choose hmn hmx
      have hcyc : A (d + 1) = A 0 ∧ B (d + 1) = B 0 := by simp [A, B, hseq0]
      obtain ⟨z, hz0, hzd1, hzi⟩ := periodic_of_covers_cycle hf (by omega : 1 ≤ d + 1) hab hcov hcyc
      have hz1 : f z ∈ Icc (A 1) (B 1) := hzi 1 (by omega)
      have hz0' : z ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by
        simpa [A, B, hseq0] using hz0
      have hz1' : f z ∈ Icc (p ⟨seq 1, by have := (hdist_seq 1 (by omega)).choose; omega⟩)
          (p ⟨seq 1 + 1, (hdist_seq 1 (by omega)).choose⟩) := by
        have h1ne : (1 : ℕ) ≠ d + 1 := by omega
        dsimp only [A, B] at hz1
        simp only [h1ne, ↓reduceIte, show (1 : ℕ) ≤ d by omega, ↓reduceDIte] at hz1
        exact hz1
      have hfz_ne : f z ≠ z := fun hfix => hne_fix z ⟨hz0', hfix ▸ hz1'⟩ hfix
      have hp_dvd : minimalPeriod f z ∣ d + 1 := isPeriodicPt_iff_minimalPeriod_dvd.mp hzd1
      have hp_pos : 0 < minimalPeriod f z := Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.eq_zero_of_zero_dvd (h0 ▸ hp_dvd); omega)
      have hp_ne1 : minimalPeriod f z ≠ 1 :=
        fun h1 => hfz_ne (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
      have hp_odd : Odd (minimalPeriod f z) := hodd.of_dvd_nat hp_dvd
      have hp_ge3 : 3 ≤ minimalPeriod f z := by
        have h2 : minimalPeriod f z ≠ 2 := fun h2 => by
          rw [h2] at hp_odd; exact absurd hp_odd (by decide)
        omega
      have hp_lt : minimalPeriod f z < m₀ := (Nat.le_of_dvd (by omega) hp_dvd).trans_lt (by omega)
      exact hmin (minimalPeriod f z) hp_ge3 hp_lt hp_odd ⟨z, rfl⟩
    · have hodd2 : Odd (d + 2) := by
        obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hodd
        exact ⟨k, by omega⟩
      let A : ℕ → ℝ := fun t =>
        if t = 0 ∨ t = d + 2 then p ⟨a, by omega⟩
        else if ht : t - 1 ≤ d then p ⟨seq (t - 1), by have := (hdist_seq (t - 1) ht).choose; omega⟩
        else 0
      let B : ℕ → ℝ := fun t =>
        if t = 0 ∨ t = d + 2 then p ⟨a + 1, ha1⟩
        else if ht : t - 1 ≤ d then p ⟨seq (t - 1) + 1, (hdist_seq (t - 1) ht).choose⟩
        else 0
      have hab : ∀ t ≤ d + 2, A t ≤ B t := by
        intro t ht
        dsimp [A, B]
        split_ifs <;> try exact hp.monotone (by simp)
        omega
      have hcov : ∀ t < d + 2, Covers f (Icc (A t) (B t)) (Icc (A (t + 1)) (B (t + 1))) := by
        intro t ht
        by_cases ht0 : t = 0
        · subst ht0
          have hA0 : A 0 = p ⟨a, by omega⟩ := by simp [A]
          have hB0 : B 0 = p ⟨a + 1, ha1⟩ := by simp [B]
          have hA1 : A 1 = p ⟨a, by omega⟩ := by simp [A, hseq0]
          have hB1 : B 1 = p ⟨a + 1, ha1⟩ := by simp [B, hseq0]
          rw [hA0, hB0, hA1, hB1]
          exact covers_basic hf hp hfp a a ha1 ha1 (min_le_of_right_le hsa1) (le_max_of_le_left hsa)
        · by_cases htd : t = d + 1
          · subst htd
            have hnot_d1 : ¬ (d + 1 = 0 ∨ d + 1 = d + 2) := by omega
            have hA1 : A (d + 1) = p ⟨j', by omega⟩ := by
              dsimp only [A]; simp only [hnot_d1, ↓reduceIte]
              simp only [Nat.add_sub_cancel, le_refl, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; rw [hseqd])
            have hB1 : B (d + 1) = p ⟨j' + 1, hj'⟩ := by
              dsimp only [B]; simp only [hnot_d1, ↓reduceIte]
              simp only [Nat.add_sub_cancel, le_refl, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; rw [hseqd])
            have hA2 : A (d + 2) = p ⟨a, by omega⟩ := by dsimp only [A]; split_ifs <;> first | rfl | omega
            have hB2 : B (d + 2) = p ⟨a + 1, ha1⟩ := by dsimp only [B]; split_ifs <;> first | rfl | omega
            rw [hA1, hB1, hA2, hB2]
            obtain ⟨_, _, hmn, hmx⟩ := hj'_edge
            exact covers_basic hf hp hfp j' a hj' ha1 hmn hmx
          · have htd_lt : t - 1 < d := by omega
            have ht_le : t - 1 ≤ d := htd_lt.le
            have ht1_le : t ≤ d := by omega
            have h1 : ¬ (t = 0 ∨ t = d + 2) := by omega
            have h2 : ¬ (t + 1 = 0 ∨ t + 1 = d + 2) := by omega
            have hA1 : A t = p ⟨seq (t - 1), by have := (hdist_seq (t - 1) ht_le).choose; omega⟩ := by
              dsimp only [A]; simp only [h1, ↓reduceIte]; simp only [ht_le, ↓reduceDIte]
            have hB1 : B t = p ⟨seq (t - 1) + 1, (hdist_seq (t - 1) ht_le).choose⟩ := by
              dsimp only [B]; simp only [h1, ↓reduceIte]; simp only [ht_le, ↓reduceDIte]
            have hA2 : A (t + 1) = p ⟨seq t, by have := (hdist_seq t ht1_le).choose; omega⟩ := by
              dsimp only [A]; simp only [h2, ↓reduceIte]; simp only [Nat.add_sub_cancel, ht1_le, ↓reduceDIte]
            have hB2 : B (t + 1) = p ⟨seq t + 1, (hdist_seq t ht1_le).choose⟩ := by
              dsimp only [B]; simp only [h2, ↓reduceIte]; simp only [Nat.add_sub_cancel, ht1_le, ↓reduceDIte]
            rw [hA1, hB1, hA2, hB2]
            obtain ⟨_, _, hmn, hmx⟩ := hedges (t - 1) htd_lt
            have h_succ : t - 1 + 1 = t := by omega
            simp only [h_succ] at hmn hmx
            exact covers_basic hf hp hfp (seq (t - 1)) (seq t)
              (hdist_seq (t - 1) ht_le).choose (hdist_seq t ht1_le).choose hmn hmx
      have hcyc : A (d + 2) = A 0 ∧ B (d + 2) = B 0 := by simp [A, B]
      obtain ⟨z, hz0, hzd2, hzi⟩ := periodic_of_covers_cycle hf (by omega : 1 ≤ d + 2) hab hcov hcyc
      have hz2 : f^[2] z ∈ Icc (A 2) (B 2) := hzi 2 (by omega)
      have hz0' : z ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by simpa [A, B] using hz0
      have hz2' : f^[2] z ∈ Icc (p ⟨seq 1, by have := (hdist_seq 1 (by omega)).choose; omega⟩)
          (p ⟨seq 1 + 1, (hdist_seq 1 (by omega)).choose⟩) := by
        have h2ne : ¬ ((2 : ℕ) = 0 ∨ (2 : ℕ) = d + 2) := by omega
        dsimp only [A, B] at hz2
        simp only [h2ne, ↓reduceIte, show (2 - 1 : ℕ) ≤ d by omega, ↓reduceDIte] at hz2
        exact hz2
      have hfz_ne : f z ≠ z := fun hfix => by
        have h2fix : f^[2] z = z := by simp [Function.iterate_succ_apply', hfix]
        exact hne_fix z ⟨hz0', h2fix ▸ hz2'⟩ hfix
      have hp_dvd : minimalPeriod f z ∣ d + 2 := isPeriodicPt_iff_minimalPeriod_dvd.mp hzd2
      have hp_pos : 0 < minimalPeriod f z := Nat.pos_of_ne_zero (fun h0 => by
        have := Nat.eq_zero_of_zero_dvd (h0 ▸ hp_dvd); omega)
      have hp_ne1 : minimalPeriod f z ≠ 1 :=
        fun h1 => hfz_ne (minimalPeriod_eq_one_iff_isFixedPt.mp h1)
      have hp_odd : Odd (minimalPeriod f z) := hodd2.of_dvd_nat hp_dvd
      have hp_ge3 : 3 ≤ minimalPeriod f z := by
        have h2 : minimalPeriod f z ≠ 2 := fun h2 => by
          rw [h2] at hp_odd; exact absurd hp_odd (by decide)
        omega
      have hp_lt : minimalPeriod f z < m₀ := (Nat.le_of_dvd (by omega) hp_dvd).trans_lt (by omega)
      exact hmin (minimalPeriod f z) hp_ge3 hp_lt hp_odd ⟨z, rfl⟩
  have hdj_eq : dist j hj = m₀ - 2 := hback_dist j hj hja hja_edge
  obtain ⟨seq, hseq0, hseqd, hdist_seq, hedges⟩ := hpath_of j hj
  rw [hdj_eq] at hseqd hdist_seq hedges
  refine ⟨seq, hseq0, fun t ht => (hdist_seq t ht).choose, hedges, hseqd ▸ hja_edge, ?_, ?_, ?_⟩
  · intro t₁ t₂ ht
    have h1 := (hdist_seq t₁.val (by omega)).choose_spec
    have h2 := (hdist_seq t₂.val (by omega)).choose_spec
    have hdeq : dist (seq t₁.val) (hdist_seq t₁.val (by omega)).choose =
        dist (seq t₂.val) (hdist_seq t₂.val (by omega)).choose :=
      hdist_eq (seq t₁.val) (hdist_seq t₁.val (by omega)).choose
        (seq t₂.val) (hdist_seq t₂.val (by omega)).choose ht
    exact Fin.ext (by omega)
  · intro t ht u huv
    have hu_lt : u + 1 < m₀ := huv.2.1
    have hdu : dist u hu_lt ≤ t + 1 := by
      have h1 := (hdist_seq t (by omega)).choose_spec
      have h2 := hdist_edge (seq t) (hdist_seq t (by omega)).choose u hu_lt huv
      omega
    let g : Fin (m₀ - 1) → Fin (m₀ - 1) := fun s =>
      ⟨seq s.val, by have := (hdist_seq s.val (by omega)).choose; omega⟩
    have hginj : Function.Injective g := by
      intro t₁ t₂ h
      have h1 := (hdist_seq t₁.val (by omega)).choose_spec
      have h2 := (hdist_seq t₂.val (by omega)).choose_spec
      have hseq_eq : seq t₁.val = seq t₂.val := congrArg Fin.val h
      have hdeq : dist (seq t₁.val) (hdist_seq t₁.val (by omega)).choose =
          dist (seq t₂.val) (hdist_seq t₂.val (by omega)).choose :=
        hdist_eq (seq t₁.val) (hdist_seq t₁.val (by omega)).choose
          (seq t₂.val) (hdist_seq t₂.val (by omega)).choose hseq_eq
      exact Fin.ext (by omega)
    obtain ⟨s, hs⟩ := Finite.injective_iff_surjective.mp hginj ⟨u, by omega⟩
    have hsu : seq s.val = u := congrArg Fin.val hs
    have hs_dist := (hdist_seq s.val (by omega)).choose_spec
    have hs_le : s.val ≤ t + 1 := by
      have hdeq : dist (seq s.val) (hdist_seq s.val (by omega)).choose = dist u hu_lt :=
        hdist_eq (seq s.val) (hdist_seq s.val (by omega)).choose u hu_lt hsu
      omega
    exact ⟨s.val, hs_le, hsu⟩
  · intro t ht1 ht2 hta
    have ht_ne : seq t ≠ a := by
      intro hta_eq
      have h1 := (hdist_seq t (by omega)).choose_spec
      simp only [hta_eq] at h1
      rw [hdist_a] at h1
      omega
    have hd_eq := hback_dist (seq t) (hdist_seq t (by omega)).choose ht_ne hta
    have h1 := (hdist_seq t (by omega)).choose_spec
    omega

private lemma period_of_minimal_odd_ge {f : ℝ → ℝ} (hf : Continuous f) {m₀ : ℕ}
    (hm3 : 3 ≤ m₀) {p : Fin m₀ → ℝ} {σ : Fin m₀ → Fin m₀} (hp : StrictMono p)
    (hfp : ∀ i : Fin m₀, f (p i) = p (σ i))
    (hσ_m : ∀ i, σ^[m₀] i = i) (hσ_lt : ∀ k, 0 < k → k < m₀ → ∀ i, σ^[k] i ≠ i)
    {a : ℕ} (ha1 : a + 1 < m₀)
    (hsa : a + 1 ≤ (σ ⟨a, by omega⟩).val) (hsa1 : (σ ⟨a + 1, ha1⟩).val ≤ a)
    {seq : ℕ → ℕ} (hseq0 : seq 0 = a)
    (hseq_lt : ∀ t ≤ m₀ - 2, seq t + 1 < m₀)
    (hseq_edges : ∀ t < m₀ - 2, OEdge σ (seq t) (seq (t + 1)))
    (hseq_back : OEdge σ (seq (m₀ - 2)) a)
    (hseq_inj : Function.Injective (fun t : Fin (m₀ - 1) => seq t.val))
    {n : ℕ} (hn : m₀ - 1 ≤ n) (hn_ne : n ≠ m₀) :
    ∃ y : ℝ, minimalPeriod f y = n := by
  let k := n - (m₀ - 1)
  have hnk : n = k + (m₀ - 1) := by omega
  let idx : ℕ → ℕ := fun t => if t = n ∨ t ≤ k then a else seq (t - k)
  have hidx_lt : ∀ t ≤ n, idx t + 1 < m₀ := by
    intro t ht
    dsimp [idx]
    split_ifs with h
    · exact ha1
    · exact hseq_lt (t - k) (by omega)
  let A : ℕ → ℝ := fun t => if ht : t ≤ n then p ⟨idx t, by have := hidx_lt t ht; omega⟩ else 0
  let B : ℕ → ℝ := fun t => if ht : t ≤ n then p ⟨idx t + 1, hidx_lt t ht⟩ else 0
  have hab : ∀ t ≤ n, A t ≤ B t := by
    intro t ht
    simp only [A, B, ht, ↓reduceDIte]
    exact hp.monotone (by simp)
  have hcov : ∀ t < n, Covers f (Icc (A t) (B t)) (Icc (A (t + 1)) (B (t + 1))) := by
    intro t ht
    simp only [A, B, ht.le, show t + 1 ≤ n by omega, ↓reduceDIte]
    by_cases htk : t < k
    · have h1 : t = n ∨ t ≤ k := Or.inr htk.le
      have h2 : t + 1 = n ∨ t + 1 ≤ k := Or.inr htk
      simp only [idx, h1, h2, ↓reduceIte]
      exact covers_basic hf hp hfp a a ha1 ha1 (min_le_of_right_le hsa1) (le_max_of_le_left hsa)
    · by_cases htn : t = n - 1
      · have h1 : ¬ (t = n ∨ t ≤ k) := by omega
        have h2 : t + 1 = n ∨ t + 1 ≤ k := Or.inl (by omega)
        have htk' : t - k = m₀ - 2 := by omega
        simp only [idx, h1, h2, ↓reduceIte, htk']
        obtain ⟨_, _, hmn, hmx⟩ := hseq_back
        exact covers_basic hf hp hfp (seq (m₀ - 2)) a (hseq_lt (m₀ - 2) (by omega)) ha1 hmn hmx
      · have h1 : idx t = seq (t - k) := by
          dsimp [idx]
          split_ifs with h
          · rcases h with h | h
            · omega
            · have : t = k := by omega
              subst this; simp [hseq0]
          · rfl
        have h2 : idx (t + 1) = seq (t - k + 1) := by
          dsimp [idx]
          split_ifs with h
          · omega
          · have : t + 1 - k = t - k + 1 := by omega
            rw [this]
        have h1' : (⟨idx t, by have := hidx_lt t ht.le; omega⟩ : Fin m₀) =
            ⟨seq (t - k), by have := hseq_lt (t - k) (by omega); omega⟩ := by
          ext; exact h1
        have h2' : (⟨idx t + 1, hidx_lt t ht.le⟩ : Fin m₀) =
            ⟨seq (t - k) + 1, hseq_lt (t - k) (by omega)⟩ := by
          ext; simp [h1]
        have h3' : (⟨idx (t + 1), by have := hidx_lt (t + 1) (by omega); omega⟩ : Fin m₀) =
            ⟨seq (t - k + 1), by have := hseq_lt (t - k + 1) (by omega); omega⟩ := by
          ext; exact h2
        have h4' : (⟨idx (t + 1) + 1, hidx_lt (t + 1) (by omega)⟩ : Fin m₀) =
            ⟨seq (t - k + 1) + 1, hseq_lt (t - k + 1) (by omega)⟩ := by
          ext; simp [h2]
        rw [h1', h2', h3', h4']
        obtain ⟨_, _, hmn, hmx⟩ := hseq_edges (t - k) (by omega)
        exact covers_basic hf hp hfp (seq (t - k)) (seq (t - k + 1))
          (hseq_lt (t - k) (by omega)) (hseq_lt (t - k + 1) (by omega)) hmn hmx
  have hcyc : A n = A 0 ∧ B n = B 0 := by
    have hn0 : idx n = a := by dsimp [idx]; simp
    have h00 : idx 0 = a := by dsimp [idx]; simp
    simp only [A, B, le_refl, ↓reduceDIte, Nat.zero_le]
    constructor <;> congr 1 <;> ext <;> simp [hn0, h00]
  obtain ⟨y, hy0, hyn, hyi⟩ := periodic_of_covers_cycle hf (by omega : 1 ≤ n) hab hcov hcyc
  have hy_not_orbit : ∀ i : Fin m₀, y ≠ p i := by
    intro i hyi_eq
    have hy0' : y ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by
      have : idx 0 = a := by dsimp [idx]; simp
      simpa [A, B, this] using hy0
    rw [hyi_eq] at hy0'
    have hia : i.val = a ∨ i.val = a + 1 := by
      have h1 : a ≤ i.val := (hp.le_iff_le.mp hy0'.1)
      have h2 : i.val ≤ a + 1 := (hp.le_iff_le.mp hy0'.2)
      omega
    have hf_iter : ∀ t : ℕ, f^[t] (p i) = p (σ^[t] i) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hfp, Function.iterate_succ_apply']
    have hσn : σ^[n] i = i := by
      apply hp.injective
      rw [← hf_iter n, ← hyi_eq]
      exact hyn
    by_cases hk0 : k = 0
    · have hn_eq : n = m₀ - 1 := by omega
      rw [hn_eq] at hσn
      exact hσ_lt (m₀ - 1) (by omega) (by omega) i hσn
    · by_cases hk2 : k = 2
      · have hn_eq : n = m₀ + 1 := by omega
        rw [hn_eq, Function.iterate_succ_apply', hσ_m] at hσn
        exact hσ_lt 1 (by norm_num) (by omega) i hσn
      · have hk3 : 3 ≤ k := by omega
        have hy1 : f y ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by
          have := hyi 1 (by omega)
          have hidx1 : idx 1 = a := by dsimp [idx]; simp [show (1 : ℕ) ≤ k by omega]
          simpa [A, B, show (1 : ℕ) ≤ n by omega, hidx1] using this
        have hy2 : f^[2] y ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by
          have := hyi 2 (by omega)
          have hidx2 : idx 2 = a := by dsimp [idx]; simp [show (2 : ℕ) ≤ k by omega]
          simpa [A, B, show (2 : ℕ) ≤ n by omega, hidx2] using this
        rw [hyi_eq] at hy1 hy2
        rw [← Function.iterate_one f, hf_iter 1, Function.iterate_one] at hy1
        rw [hf_iter 2] at hy2
        have hσ1 : (σ i).val = a ∨ (σ i).val = a + 1 := by
          have h1 := Fin.le_def.mp (hp.le_iff_le.mp hy1.1)
          have h2 := Fin.le_def.mp (hp.le_iff_le.mp hy1.2)
          dsimp at h1 h2; omega
        have hσ2 : (σ^[2] i).val = a ∨ (σ^[2] i).val = a + 1 := by
          have h1 : a ≤ (σ^[2] i).val := Fin.le_def.mp (hp.le_iff_le.mp hy2.1)
          have h2 : (σ^[2] i).val ≤ a + 1 := Fin.le_def.mp (hp.le_iff_le.mp hy2.2)
          omega
        rcases hia with hia | hia
        · have hi_eq : i = ⟨a, by omega⟩ := Fin.ext hia
          rw [hi_eq] at hσ1 hσ2
          have hσa_eq : (σ ⟨a, by omega⟩).val = a + 1 := by omega
          have hσa' : σ ⟨a, by omega⟩ = ⟨a + 1, ha1⟩ := Fin.ext hσa_eq
          have h2eq : σ^[2] ⟨a, by omega⟩ = σ ⟨a + 1, ha1⟩ := by
            rw [Function.iterate_succ_apply', Function.iterate_one, hσa']
          rw [h2eq] at hσ2
          have hσa1_eq : (σ ⟨a + 1, ha1⟩).val = a := by omega
          have hσa1' : σ ⟨a + 1, ha1⟩ = ⟨a, by omega⟩ := Fin.ext hσa1_eq
          have hfix2 : σ^[2] ⟨a, by omega⟩ = ⟨a, by omega⟩ := by rw [h2eq, hσa1']
          exact hσ_lt 2 (by norm_num) (by omega) ⟨a, by omega⟩ hfix2
        · have hi_eq : i = ⟨a + 1, ha1⟩ := Fin.ext hia
          rw [hi_eq] at hσ1 hσ2
          have hσa1_eq : (σ ⟨a + 1, ha1⟩).val = a := by omega
          have hσa1' : σ ⟨a + 1, ha1⟩ = ⟨a, by omega⟩ := Fin.ext hσa1_eq
          have h2eq : σ^[2] ⟨a + 1, ha1⟩ = σ ⟨a, by omega⟩ := by
            rw [Function.iterate_succ_apply', Function.iterate_one, hσa1']
          rw [h2eq] at hσ2
          have hσa_eq : (σ ⟨a, by omega⟩).val = a + 1 := by omega
          have hσa' : σ ⟨a, by omega⟩ = ⟨a + 1, ha1⟩ := Fin.ext hσa_eq
          have hfix2 : σ^[2] ⟨a + 1, ha1⟩ = ⟨a + 1, ha1⟩ := by rw [h2eq, hσa']
          exact hσ_lt 2 (by norm_num) (by omega) ⟨a + 1, ha1⟩ hfix2
  have hy_iter_not_orbit : ∀ t : ℕ, ∀ i : Fin m₀, f^[t] y ≠ p i := by
    intro t i hti
    have hf_iter : ∀ s : ℕ, f^[s] (p i) = p (σ^[s] i) := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih => rw [Function.iterate_succ_apply', ih, hfp, Function.iterate_succ_apply']
    have hper_y : ∀ s : ℕ, f^[s * n] y = y := by
      intro s
      induction s with
      | zero => simp
      | succ s ih =>
        rw [Nat.succ_mul, Function.iterate_add_apply, hyn, ih]
    obtain ⟨q, hq⟩ : ∃ q, t ≤ q * n := ⟨t, Nat.le_mul_of_pos_right t (by omega)⟩
    have hback : y = f^[q * n - t] (f^[t] y) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hq, hper_y q]
    rw [hti, hf_iter] at hback
    exact hy_not_orbit (σ^[q * n - t] i) hback
  have hper_n : IsPeriodicPt f n y := hyn
  have hdvd : minimalPeriod f y ∣ n := isPeriodicPt_iff_minimalPeriod_dvd.mp hper_n
  have hpos : 0 < minimalPeriod f y := Nat.pos_of_ne_zero (fun h0 => by
    have := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd); omega)
  have hle : minimalPeriod f y ≤ n := Nat.le_of_dvd (by omega) hdvd
  refine ⟨y, ?_⟩
  by_contra hne_q
  have hlt : minimalPeriod f y < n := lt_of_le_of_ne hle hne_q
  let q := minimalPeriod f y
  have hq_per : IsPeriodicPt f q y := isPeriodicPt_minimalPeriod f y
  have h2q : 2 * q ≤ n := by
    obtain ⟨c, hc⟩ := hdvd
    have hc2 : 2 ≤ c := by
      by_contra hlt2
      have : c = 0 ∨ c = 1 := by omega
      rcases this with rfl | rfl <;> simp at hc <;> omega
    nlinarith
  have hdisj_basic : ∀ j (hj : j + 1 < m₀), j ≠ a →
      ∀ z ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) ∩
            Icc (p ⟨j, by omega⟩) (p ⟨j + 1, hj⟩),
        ∃ i : Fin m₀, z = p i := by
    intro j hj hja z ⟨hz0, hzj⟩
    rcases lt_or_gt_of_ne hja with hlt_j | hgt_j
    · have hz_eq : z = p ⟨a, by omega⟩ :=
        le_antisymm (hzj.2.trans (hp.monotone (by simp [Fin.le_def]; omega))) hz0.1
      exact ⟨⟨a, by omega⟩, hz_eq⟩
    · have hz_eq : z = p ⟨a + 1, ha1⟩ :=
        le_antisymm hz0.2 ((hp.monotone (by simp [Fin.le_def]; omega)).trans hzj.1)
      exact ⟨⟨a + 1, ha1⟩, hz_eq⟩
  by_cases hqk : q ≤ k
  · let t₀ := (n - 1) % q
    have ht₀_le : t₀ ≤ k := (Nat.mod_lt _ hpos).le.trans (by omega)
    have hsame : f^[t₀] y = f^[n - 1] y := by
      have hdiv : n - 1 = q * ((n - 1) / q) + t₀ := (Nat.div_add_mod (n - 1) q).symm
      conv_rhs => rw [hdiv, add_comm, Function.iterate_add_apply,
        (IsPeriodicPt.mul_const hq_per _).eq]
    have ht₀_mem : f^[t₀] y ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by
      have := hyi t₀ (by omega)
      have hidx_t0 : idx t₀ = a := by dsimp [idx]; simp [ht₀_le]
      simpa [A, B, show t₀ ≤ n by omega, hidx_t0] using this
    have hn1_mem : f^[n - 1] y ∈ Icc (p ⟨seq (m₀ - 2), by have := hseq_lt (m₀ - 2) (by omega); omega⟩)
        (p ⟨seq (m₀ - 2) + 1, hseq_lt (m₀ - 2) (by omega)⟩) := by
      have h_mem := hyi (n - 1) (by omega)
      have hidx_n1 : idx (n - 1) = seq (m₀ - 2) := by
        dsimp [idx]
        split_ifs with h
        · omega
        · congr 1; omega
      simp only [A, B, show n - 1 ≤ n by omega, ↓reduceDIte] at h_mem
      have heq1 : (⟨idx (n - 1), by have := hidx_lt (n - 1) (by omega); omega⟩ : Fin m₀) =
          ⟨seq (m₀ - 2), by have := hseq_lt (m₀ - 2) (by omega); omega⟩ := Fin.ext hidx_n1
      have heq2 : (⟨idx (n - 1) + 1, hidx_lt (n - 1) (by omega)⟩ : Fin m₀) =
          ⟨seq (m₀ - 2) + 1, hseq_lt (m₀ - 2) (by omega)⟩ := Fin.ext (by simp [hidx_n1])
      rwa [heq1, heq2] at h_mem
    have hseq_ne : seq (m₀ - 2) ≠ a := by
      intro heq
      have h := hseq_inj (show (fun t : Fin (m₀ - 1) => seq t.val) ⟨m₀ - 2, by omega⟩ =
          (fun t : Fin (m₀ - 1) => seq t.val) ⟨0, by omega⟩ by simp [heq, hseq0])
      have : (m₀ - 2 : ℕ) = 0 := congrArg Fin.val h
      omega
    obtain ⟨i, hi⟩ := hdisj_basic (seq (m₀ - 2)) (hseq_lt (m₀ - 2) (by omega)) hseq_ne
      (f^[t₀] y) ⟨ht₀_mem, hsame ▸ hn1_mem⟩
    exact hy_iter_not_orbit t₀ i hi
  · have hnq_ge : k + 1 ≤ n - q := by omega
    have hnq_lt : n - q < n := by omega
    have hsame : y = f^[n - q] y := by
      have := (hq_per.eq)
      have hadd : n - q + q = n := by omega
      calc y = f^[n] y := hyn.symm
        _ = f^[n - q] (f^[q] y) := by rw [← Function.iterate_add_apply, hadd]
        _ = f^[n - q] y := by rw [this]
    have hy_mem : y ∈ Icc (p ⟨a, by omega⟩) (p ⟨a + 1, ha1⟩) := by
      have h00 : idx 0 = a := by dsimp [idx]; simp
      simpa [A, B, h00] using hy0
    have hnq_mem : f^[n - q] y ∈ Icc (p ⟨seq (n - q - k), by have := hseq_lt (n - q - k) (by omega); omega⟩)
        (p ⟨seq (n - q - k) + 1, hseq_lt (n - q - k) (by omega)⟩) := by
      have h_mem := hyi (n - q) (by omega)
      have hidx_nq : idx (n - q) = seq (n - q - k) := by
        dsimp [idx]
        split_ifs with h
        · omega
        · rfl
      simp only [A, B, show n - q ≤ n by omega, ↓reduceDIte] at h_mem
      have heq1 : (⟨idx (n - q), by have := hidx_lt (n - q) (by omega); omega⟩ : Fin m₀) =
          ⟨seq (n - q - k), by have := hseq_lt (n - q - k) (by omega); omega⟩ := Fin.ext hidx_nq
      have heq2 : (⟨idx (n - q) + 1, hidx_lt (n - q) (by omega)⟩ : Fin m₀) =
          ⟨seq (n - q - k) + 1, hseq_lt (n - q - k) (by omega)⟩ := Fin.ext (by simp [hidx_nq])
      rwa [heq1, heq2] at h_mem
    have hseq_ne : seq (n - q - k) ≠ a := by
      intro heq
      have h := hseq_inj (show (fun t : Fin (m₀ - 1) => seq t.val) ⟨n - q - k, by omega⟩ =
          (fun t : Fin (m₀ - 1) => seq t.val) ⟨0, by omega⟩ by simp [heq, hseq0])
      have : (n - q - k : ℕ) = 0 := congrArg Fin.val h
      omega
    obtain ⟨i, hi⟩ := hdisj_basic (seq (n - q - k)) (hseq_lt (n - q - k) (by omega)) hseq_ne
      y ⟨hy_mem, hsame.symm ▸ hnq_mem⟩
    exact hy_not_orbit i hi

set_option maxHeartbeats 400000 in
private lemma period_of_minimal_odd_even_lt_left {f : ℝ → ℝ} (hf : Continuous f) {m₀ : ℕ}
    (hm5 : 5 ≤ m₀) (hm_odd : Odd m₀)
    {p : Fin m₀ → ℝ} {σ : Fin m₀ → Fin m₀} (hp : StrictMono p)
    (hfp : ∀ i : Fin m₀, f (p i) = p (σ i))
    (hσ_m : ∀ i, σ^[m₀] i = i) (hσ_lt : ∀ k, 0 < k → k < m₀ → ∀ i, σ^[k] i ≠ i)
    {a : ℕ} (ha1 : a + 1 < m₀)
    (hsa : a + 1 ≤ (σ ⟨a, by omega⟩).val) (hsa1 : (σ ⟨a + 1, ha1⟩).val ≤ a)
    {seq : ℕ → ℕ} (hseq0 : seq 0 = a)
    (hseq_lt : ∀ t ≤ m₀ - 2, seq t + 1 < m₀)
    (hseq_edges : ∀ t < m₀ - 2, OEdge σ (seq t) (seq (t + 1)))
    (hseq_inj : Function.Injective (fun t : Fin (m₀ - 1) => seq t.val))
    (hseq_next : ∀ t < m₀ - 2, ∀ u, OEdge σ (seq t) u → ∃ s ≤ t + 1, seq s = u)
    (hseq_noback : ∀ t, 1 ≤ t → t < m₀ - 2 → ¬ OEdge σ (seq t) a)
    (hleft : seq 1 < a)
    {n : ℕ} (hn_even : Even n) (hn2 : 2 ≤ n) (hn_lt : n < m₀ - 1) :
    ∃ y : ℝ, minimalPeriod f y = n := by
  have hinj_σ : Function.Injective σ := cycle_inj (by omega : 1 ≤ m₀) hσ_m
  have hseq1_ne : seq 1 ≠ a := by omega
  have hσa_eq : (σ ⟨a, by omega⟩).val = a + 1 := by
    by_contra hne
    have hgt : a + 1 < (σ ⟨a, by omega⟩).val := by omega
    have hedge : OEdge σ a (a + 1) := ⟨ha1, by omega,
      min_le_of_right_le (by omega), le_max_of_le_left (by omega)⟩
    nth_rw 1 [← hseq0] at hedge
    obtain ⟨s, hs, hsu⟩ := hseq_next 0 (by omega) (a + 1) hedge
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · rw [hseq0] at hsu; omega
    · omega
  have hseq1_eq : seq 1 = a - 1 ∧ (σ ⟨a + 1, ha1⟩).val = a - 1 := by
    have ha_pos : 0 < a := by omega
    have h1_edge := hseq_edges 0 (by omega)
    rw [hseq0] at h1_edge
    obtain ⟨_, _, hmn, hmx⟩ := h1_edge
    rw [hσa_eq] at hmn hmx
    have hσa1_le : (σ ⟨a + 1, ha1⟩).val ≤ seq 1 := by
      have : min (a + 1) (σ ⟨a + 1, ha1⟩).val ≤ seq 1 := hmn
      omega
    have hσa1_ge : seq 1 = a - 1 := by
      by_contra hne
      have hlt_a1 : seq 1 < a - 1 := by omega
      have hedge : OEdge σ a (a - 1) := ⟨ha1, by omega,
        min_le_of_right_le (by omega), le_max_of_le_left (by omega)⟩
      nth_rw 1 [← hseq0] at hedge
      obtain ⟨s, hs, hsu⟩ := hseq_next 0 (by omega) (a - 1) hedge
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl
      · rw [hseq0] at hsu; omega
      · exact hne hsu
    have hσa1_eq : (σ ⟨a + 1, ha1⟩).val = a - 1 := by
      by_contra hne
      have hlt_a1 : (σ ⟨a + 1, ha1⟩).val < a - 1 := by omega
      have hedge : OEdge σ a (a - 2) := ⟨ha1, by omega,
        min_le_of_right_le (by omega), le_max_of_le_left (by omega)⟩
      nth_rw 1 [← hseq0] at hedge
      obtain ⟨s, hs, hsu⟩ := hseq_next 0 (by omega) (a - 2) hedge
      have : s = 0 ∨ s = 1 := by omega
      rcases this with rfl | rfl
      · rw [hseq0] at hsu; omega
      · omega
    exact ⟨hσa1_ge, hσa1_eq⟩
  have hstefan : ∀ k, 2 * k + 1 ≤ m₀ - 2 →
      k + 1 ≤ a ∧ a + k + 1 < m₀ ∧
      seq (2 * k) = a + k ∧ seq (2 * k + 1) = a - (k + 1) ∧
      (∀ hk1 : a + k + 1 < m₀, (σ ⟨a + k + 1, hk1⟩).val = a - (k + 1)) ∧
      (∀ hk0 : a - k < m₀, (σ ⟨a - k, hk0⟩).val = a + k + 1) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk_bound
      cases k with
      | zero =>
        refine ⟨by omega, ha1, hseq0, hseq1_eq.1, fun _ => hseq1_eq.2, fun _ => hσa_eq⟩
      | succ k =>
        obtain ⟨ha_k, hak_lt, hseq_2k, hseq_2k1, hσ_up, hσ_dn⟩ := ih k (by omega) (by omega)
        have h2k1_lt : 2 * k + 1 < m₀ - 2 := by omega
        have h2k2_lt : 2 * k + 2 < m₀ - 2 := by omega
        have hnoback1 : ¬ OEdge σ (seq (2 * k + 1)) a := hseq_noback (2 * k + 1) (by omega) h2k1_lt
        have hseq_2k1_lt := hseq_lt (2 * k + 1) (by omega)
        have h_dn_val : (σ ⟨a - (k + 1) + 1, by omega⟩).val = a + k + 1 := by
          have h_ak1 : a - (k + 1) + 1 = a - k := by
            have := ha_k; omega
          have h_eq : (⟨a - (k + 1) + 1, by omega⟩ : Fin m₀) = ⟨a - k, by omega⟩ :=
            Fin.ext h_ak1
          rw [h_eq]; exact hσ_dn (by omega)
        have hσ_dn_ge : a + 1 ≤ (σ ⟨a - (k + 1), by omega⟩).val := by
          by_contra hlt
          have hle : (σ ⟨a - (k + 1), by omega⟩).val ≤ a := by omega
          apply hnoback1
          refine ⟨hseq_2k1_lt, ha1, ?_, ?_⟩
          · have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
              ext; exact hseq_2k1
            rw [h1]; exact min_le_of_left_le hle
          · have h2 : (⟨seq (2 * k + 1) + 1, hseq_2k1_lt⟩ : Fin m₀) = ⟨a - (k + 1) + 1, by omega⟩ := by
              ext; simp [hseq_2k1]
            rw [h2, h_dn_val]; exact le_max_of_le_right (by omega)
        have hσ_dn_gt : a + k + 1 < (σ ⟨a - (k + 1), by omega⟩).val := by
          by_contra hle
          let r := (σ ⟨a - (k + 1), by omega⟩).val - (a + 1)
          have hr_le : r ≤ k := by omega
          obtain ⟨_, _, _, _, _, hσ_dn_r⟩ := ih r (by omega) (by omega)
          have hσ_eq : σ ⟨a - (k + 1), by omega⟩ = σ ⟨a - r, by omega⟩ := by
            ext; rw [hσ_dn_r (by omega)]; omega
          have hfin_eq := hinj_σ hσ_eq
          have : a - (k + 1) = a - r := congrArg Fin.val hfin_eq
          omega
        have hseq_2k2_lt_a : a + k + 1 ≤ seq (2 * k + 2) := by
          have h_edge := hseq_edges (2 * k + 1) h2k1_lt
          obtain ⟨_, _, hmn, _⟩ := h_edge
          have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
            ext; exact hseq_2k1
          have h2 : (⟨seq (2 * k + 1) + 1, hseq_2k1_lt⟩ : Fin m₀) = ⟨a - (k + 1) + 1, by omega⟩ := by
            ext; simp [hseq_2k1]
          rw [h1, h2, h_dn_val] at hmn
          have : a + k + 1 ≤ min (σ ⟨a - (k + 1), by omega⟩).val (a + k + 1) :=
            le_min hσ_dn_gt.le le_rfl
          exact this.trans hmn
        have h_prev_vals : ∀ s ≤ 2 * k + 1, seq s ≤ a + k := by
          intro s hs
          rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
          · obtain ⟨_, _, hsr, _, _, _⟩ := ih r (by omega) (by omega)
            rw [show s = 2 * r by omega, hsr]; omega
          · obtain ⟨_, _, _, hsr, _, _⟩ := ih r (by omega) (by omega)
            rw [show s = 2 * r + 1 by omega, hsr]; omega
        have hseq_2k2 : seq (2 * k + 2) = a + k + 1 := by
          by_contra hne
          have hgt : a + k + 1 < seq (2 * k + 2) := by omega
          have hσ_gt2 : a + k + 2 < (σ ⟨a - (k + 1), by omega⟩).val := by
            have h_edge := hseq_edges (2 * k + 1) h2k1_lt
            obtain ⟨_, _, _, hmx⟩ := h_edge
            have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
              ext; exact hseq_2k1
            have h2 : (⟨seq (2 * k + 1) + 1, hseq_2k1_lt⟩ : Fin m₀) = ⟨a - (k + 1) + 1, by omega⟩ := by
              ext; simp [hseq_2k1]
            rw [h1, h2, h_dn_val] at hmx
            rw [max_eq_left hσ_dn_gt.le, show 2 * k + 1 + 1 = 2 * k + 2 by omega] at hmx
            omega
          have hedge_new : OEdge σ (seq (2 * k + 1)) (a + k + 1) := by
            refine ⟨hseq_2k1_lt, by omega, ?_, ?_⟩
            · have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
                ext; exact hseq_2k1
              have h2 : (⟨seq (2 * k + 1) + 1, hseq_2k1_lt⟩ : Fin m₀) = ⟨a - (k + 1) + 1, by omega⟩ := by
                ext; simp [hseq_2k1]
              rw [h1, h2, h_dn_val]
              exact min_le_of_right_le le_rfl
            · have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
                ext; exact hseq_2k1
              rw [h1]
              exact le_max_of_le_left (by omega)
          obtain ⟨s, hs, hsu⟩ := hseq_next (2 * k + 1) h2k1_lt (a + k + 1) hedge_new
          by_cases hs_eq : s = 2 * k + 2
          · rw [hs_eq] at hsu; exact hne hsu
          · have := h_prev_vals s (by omega)
            omega
        have hσ_dn_eq : (σ ⟨a - (k + 1), by omega⟩).val = a + k + 2 := by
          by_contra hne
          have hgt : a + k + 2 < (σ ⟨a - (k + 1), by omega⟩).val := by omega
          have h_lt_m0 : a + k + 2 + 1 < m₀ :=
            lt_of_lt_of_le (Nat.succ_lt_succ hgt) (σ ⟨a - (k + 1), by omega⟩).isLt
          have hedge_new : OEdge σ (seq (2 * k + 1)) (a + k + 2) := by
            refine ⟨hseq_2k1_lt, h_lt_m0, ?_, ?_⟩
            · have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
                ext; exact hseq_2k1
              have h2 : (⟨seq (2 * k + 1) + 1, hseq_2k1_lt⟩ : Fin m₀) = ⟨a - (k + 1) + 1, by omega⟩ := by
                ext; simp [hseq_2k1]
              rw [h1, h2, h_dn_val]
              exact min_le_of_right_le (by omega)
            · have h1 : (⟨seq (2 * k + 1), by omega⟩ : Fin m₀) = ⟨a - (k + 1), by omega⟩ := by
                ext; exact hseq_2k1
              rw [h1]
              exact le_max_of_le_left (by omega)
          obtain ⟨s, hs, hsu⟩ := hseq_next (2 * k + 1) h2k1_lt (a + k + 2) hedge_new
          by_cases hs_eq : s = 2 * k + 2
          · rw [hs_eq, hseq_2k2] at hsu; omega
          · have := h_prev_vals s (by omega)
            omega
        have hak2_lt : a + k + 2 < m₀ := by
          have := hseq_lt (2 * k + 2) (by omega)
          omega
        have hnoback2 : ¬ OEdge σ (seq (2 * k + 2)) a := hseq_noback (2 * k + 2) (by omega) h2k2_lt
        have hseq_2k2_lt := hseq_lt (2 * k + 2) (by omega)
        have h_up_val : (σ ⟨a + k + 1, hak_lt⟩).val = a - (k + 1) := hσ_up hak_lt
        have hσ_up_le : (σ ⟨a + k + 2, hak2_lt⟩).val ≤ a := by
          by_contra hgt
          have hge : a + 1 ≤ (σ ⟨a + k + 2, hak2_lt⟩).val := by omega
          apply hnoback2
          refine ⟨hseq_2k2_lt, ha1, ?_, ?_⟩
          · have h1 : (⟨seq (2 * k + 2), by omega⟩ : Fin m₀) = ⟨a + k + 1, hak_lt⟩ := by
              ext; exact hseq_2k2
            rw [h1, h_up_val]; exact min_le_of_left_le (by omega)
          · have h2 : (⟨seq (2 * k + 2) + 1, hseq_2k2_lt⟩ : Fin m₀) = ⟨a + k + 2, hak2_lt⟩ := by
              ext; simp [hseq_2k2]
            rw [h2]; exact le_max_of_le_right hge
        have hσ_up_ne_a : (σ ⟨a + k + 2, hak2_lt⟩).val ≠ a := by
          intro h_eq_a
          have h_edge := hseq_edges (2 * k + 2) h2k2_lt
          obtain ⟨_, _, hmn, hmx⟩ := h_edge
          have h1 : (⟨seq (2 * k + 2), by omega⟩ : Fin m₀) = ⟨a + k + 1, hak_lt⟩ := by
            ext; exact hseq_2k2
          have h2 : (⟨seq (2 * k + 2) + 1, hseq_2k2_lt⟩ : Fin m₀) = ⟨a + k + 2, hak2_lt⟩ := by
            ext; simp [hseq_2k2]
          rw [h1, h2, h_up_val, h_eq_a, show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hmn hmx
          rw [min_eq_left (by omega)] at hmn
          rw [max_eq_right (by omega)] at hmx
          have h_in_range : seq (2 * k + 3) ≤ a + k + 1 := by omega
          have h_ge_range : a - (k + 1) ≤ seq (2 * k + 3) := by omega
          by_cases h_is_a : seq (2 * k + 3) = a
          · have : (⟨2 * k + 3, by omega⟩ : Fin (m₀ - 1)) = ⟨0, by omega⟩ :=
              hseq_inj (by simp [h_is_a, hseq0])
            have : (2 * k + 3 : ℕ) = 0 := congrArg Fin.val this
            omega
          · rcases lt_or_gt_of_ne h_is_a with h_lt_a | h_gt_a
            · let r := a - 1 - seq (2 * k + 3)
              have hr : r ≤ k := by omega
              obtain ⟨_, _, _, hsr, _, _⟩ := ih r (by omega) (by omega)
              have : (⟨2 * k + 3, by omega⟩ : Fin (m₀ - 1)) = ⟨2 * r + 1, by omega⟩ :=
                hseq_inj (by simp [hsr]; omega)
              have : (2 * k + 3 : ℕ) = 2 * r + 1 := congrArg Fin.val this
              omega
            · let r := seq (2 * k + 3) - a
              have hr : r ≤ k + 1 := by omega
              rcases eq_or_lt_of_le hr with hr_eq | hr_lt
              · have : (⟨2 * k + 3, by omega⟩ : Fin (m₀ - 1)) = ⟨2 * k + 2, by omega⟩ :=
                  hseq_inj (by simp [hseq_2k2]; omega)
                have : (2 * k + 3 : ℕ) = 2 * k + 2 := congrArg Fin.val this
                omega
              · obtain ⟨_, _, hsr, _, _, _⟩ := ih r (by omega) (by omega)
                have : (⟨2 * k + 3, by omega⟩ : Fin (m₀ - 1)) = ⟨2 * r, by omega⟩ :=
                  hseq_inj (by simp [hsr]; omega)
                have : (2 * k + 3 : ℕ) = 2 * r := congrArg Fin.val this
                omega
        have hσ_up_lt : (σ ⟨a + k + 2, hak2_lt⟩).val < a - (k + 1) := by
          by_contra hge
          let r := a - 1 - (σ ⟨a + k + 2, hak2_lt⟩).val
          have hr_le : r ≤ k := by omega
          obtain ⟨_, _, _, _, hσ_up_r, _⟩ := ih r (by omega) (by omega)
          have hσ_eq : σ ⟨a + k + 2, hak2_lt⟩ = σ ⟨a + r + 1, by omega⟩ := by
            ext; rw [hσ_up_r (by omega)]; omega
          have hfin_eq := hinj_σ hσ_eq
          have : a + k + 2 = a + r + 1 := congrArg Fin.val hfin_eq
          omega
        have ha_ge_k2 : k + 2 ≤ a := by omega
        have h_prev_vals2 : ∀ s ≤ 2 * k + 2, a - (k + 1) ≤ seq s := by
          intro s hs
          rcases eq_or_lt_of_le hs with rfl | hlt_s
          · rw [hseq_2k2]; omega
          · rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
            · obtain ⟨_, _, hsr, _, _, _⟩ := ih r (by omega) (by omega)
              rw [show s = 2 * r by omega, hsr]; omega
            · obtain ⟨_, _, _, hsr, _, _⟩ := ih r (by omega) (by omega)
              rw [show s = 2 * r + 1 by omega, hsr]; omega
        have hseq_2k3 : seq (2 * k + 3) = a - (k + 2) := by
          by_contra hne
          have h_edge := hseq_edges (2 * k + 2) h2k2_lt
          obtain ⟨_, _, _, hmx⟩ := h_edge
          have h1 : (⟨seq (2 * k + 2), by omega⟩ : Fin m₀) = ⟨a + k + 1, hak_lt⟩ := by
            ext; exact hseq_2k2
          have h2 : (⟨seq (2 * k + 2) + 1, hseq_2k2_lt⟩ : Fin m₀) = ⟨a + k + 2, hak2_lt⟩ := by
            ext; simp [hseq_2k2]
          rw [h1, h2, h_up_val, show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hmx
          have hmx_eq : max (a - (k + 1)) (σ ⟨a + k + 2, hak2_lt⟩).val = a - (k + 1) :=
            max_eq_left hσ_up_lt.le
          rw [hmx_eq] at hmx
          have hlt_2k3 : seq (2 * k + 3) < a - (k + 2) := by omega
          have h_le_a2 : a - (k + 2) + 1 ≤ a - (k + 1) := by omega
          have hedge_new : OEdge σ (seq (2 * k + 2)) (a - (k + 2)) := by
            refine ⟨hseq_2k2_lt, by omega, ?_, ?_⟩
            · rw [h1, h2, h_up_val]; exact min_le_of_right_le (by omega)
            · rw [h1, h2, h_up_val]; exact le_max_of_le_left h_le_a2
          obtain ⟨s, hs, hsu⟩ := hseq_next (2 * k + 2) h2k2_lt (a - (k + 2)) hedge_new
          by_cases hs_eq : s = 2 * k + 3
          · rw [hs_eq] at hsu; exact hne hsu
          · have := h_prev_vals2 s (by omega)
            omega
        have hσ_up_eq : (σ ⟨a + k + 2, hak2_lt⟩).val = a - (k + 2) := by
          by_contra hne
          have hlt_val : (σ ⟨a + k + 2, hak2_lt⟩).val < a - (k + 2) := by omega
          have ha_ge_k3 : k + 3 ≤ a := by omega
          have h_le_a3 : a - (k + 3) + 1 ≤ a - (k + 1) := by omega
          have hedge_new : OEdge σ (seq (2 * k + 2)) (a - (k + 3)) := by
            refine ⟨hseq_2k2_lt, by omega, ?_, ?_⟩
            · have h1 : (⟨seq (2 * k + 2), by omega⟩ : Fin m₀) = ⟨a + k + 1, hak_lt⟩ := by
                ext; exact hseq_2k2
              have h2 : (⟨seq (2 * k + 2) + 1, hseq_2k2_lt⟩ : Fin m₀) = ⟨a + k + 2, hak2_lt⟩ := by
                ext; simp [hseq_2k2]
              rw [h1, h2, h_up_val]; exact min_le_of_right_le (by omega)
            · have h1 : (⟨seq (2 * k + 2), by omega⟩ : Fin m₀) = ⟨a + k + 1, hak_lt⟩ := by
                ext; exact hseq_2k2
              have h2 : (⟨seq (2 * k + 2) + 1, hseq_2k2_lt⟩ : Fin m₀) = ⟨a + k + 2, hak2_lt⟩ := by
                ext; simp [hseq_2k2]
              rw [h1, h2, h_up_val]; exact le_max_of_le_left h_le_a3
          obtain ⟨s, hs, hsu⟩ := hseq_next (2 * k + 2) h2k2_lt (a - (k + 3)) hedge_new
          by_cases hs_eq : s = 2 * k + 3
          · rw [hs_eq, hseq_2k3] at hsu; omega
          · have := h_prev_vals2 s (by omega)
            omega
        refine ⟨ha_ge_k2, hak2_lt, hseq_2k2, hseq_2k3, fun _ => hσ_up_eq, fun _ => hσ_dn_eq⟩
  rcases hm_odd with ⟨h_half, hm_eq⟩
  have hh1 : 1 ≤ h_half := by omega
  let h := h_half - 1
  have hm0_eq : m₀ = 2 * h + 3 := by omega
  have hh_bound : 2 * h + 1 ≤ m₀ - 2 := by omega
  obtain ⟨ha_h, hah_lt, _, hseq_end, _, hσ_dn_h⟩ := hstefan h hh_bound
  have h_bounds : ∀ t ≤ m₀ - 2, a - (h + 1) ≤ seq t ∧ seq t ≤ a + h := by
    intro t ht
    rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
    · obtain ⟨_, _, hsr, _, _, _⟩ := hstefan r (by omega)
      rw [show t = 2 * r by omega, hsr]; omega
    · obtain ⟨_, _, _, hsr, _, _⟩ := hstefan r (by omega)
      rw [show t = 2 * r + 1 by omega, hsr]; omega
  have hsurj : Function.Surjective (fun t : Fin (m₀ - 1) =>
      (⟨seq t.val, by have := hseq_lt t.val (by omega); omega⟩ : Fin (m₀ - 1))) :=
    Finite.injective_iff_surjective.mp (fun t₁ t₂ ht =>
      hseq_inj (congrArg Fin.val ht))
  have ha_val : a = h + 1 := by
    obtain ⟨t0, ht0⟩ := hsurj ⟨0, by omega⟩
    have ht0_val : seq t0.val = 0 := congrArg Fin.val ht0
    have := (h_bounds t0.val (by omega)).1
    omega
  have hseq_last : seq (m₀ - 2) = 0 := by
    have : 2 * h + 1 = m₀ - 2 := by omega
    rw [← this, hseq_end, ha_val]; omega
  have hσ1_val : (σ ⟨1, by omega⟩).val = m₀ - 1 := by
    have h1_eq : (⟨1, by omega⟩ : Fin m₀) = ⟨a - h, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [h1_eq, hσ_dn_h (by omega)]
    omega
  have hσ0_val : (σ ⟨0, by omega⟩).val = a := by
    by_contra hne
    let v := (σ ⟨0, by omega⟩).val
    have hv_lt : v < m₀ := (σ ⟨0, by omega⟩).isLt
    have h_eq : ∃ w : Fin m₀, w.val ≠ 0 ∧ (σ w).val = v := by
      by_cases hva : v < a
      · let r := a - 1 - v
        have hr_h : r ≤ h := by omega
        have hr : 2 * r + 1 ≤ m₀ - 2 := by omega
        obtain ⟨ha_r, har_lt, _, _, hσ_up_r, _⟩ := hstefan r hr
        refine ⟨⟨a + r + 1, har_lt⟩, by dsimp; omega, ?_⟩
        rw [hσ_up_r har_lt]; dsimp [r]; omega
      · let r := v - (a + 1)
        have hr_h : r ≤ h := by omega
        have hr : 2 * r + 1 ≤ m₀ - 2 := by omega
        obtain ⟨ha_r, _, _, _, _, hσ_dn_r⟩ := hstefan r hr
        refine ⟨⟨a - r, by omega⟩, by dsimp; omega, ?_⟩
        rw [hσ_dn_r (by omega)]; dsimp [r]; omega
    obtain ⟨w, hw0, hwv⟩ := h_eq
    have hσ_eq : σ ⟨0, by omega⟩ = σ w := Fin.ext hwv.symm
    have := congrArg Fin.val (hinj_σ hσ_eq)
    exact hw0 this.symm
  let s₀ := m₀ - 1 - n
  have hs₀_even : Even s₀ := by
    obtain ⟨k₁, hk₁⟩ := hn_even
    exact ⟨h + 1 - k₁, by omega⟩
  obtain ⟨r₀, hr₀⟩ := hs₀_even
  have hs₀_eq : s₀ = 2 * r₀ := by omega
  have hr₀_bound : 2 * r₀ + 1 ≤ m₀ - 2 := by omega
  obtain ⟨_, _, hseq_2r₀, _, _, _⟩ := hstefan r₀ hr₀_bound
  have hback_even : OEdge σ (seq (m₀ - 2)) (seq s₀) := by
    rw [hseq_last, hs₀_eq, hseq_2r₀]
    refine ⟨by omega, by omega, ?_, ?_⟩
    · rw [hσ0_val, hσ1_val]; exact min_le_of_left_le (by omega)
    · rw [hσ0_val, hσ1_val]; exact le_max_of_le_right (by omega)
  let A : ℕ → ℝ := fun t =>
    if ht : t < n then p ⟨seq (s₀ + t), by have := hseq_lt (s₀ + t) (by omega); omega⟩
    else p ⟨seq s₀, by have := hseq_lt s₀ (by omega); omega⟩
  let B : ℕ → ℝ := fun t =>
    if ht : t < n then p ⟨seq (s₀ + t) + 1, hseq_lt (s₀ + t) (by omega)⟩
    else p ⟨seq s₀ + 1, hseq_lt s₀ (by omega)⟩
  have hab : ∀ t ≤ n, A t ≤ B t := by
    intro t _
    dsimp [A, B]
    split_ifs <;> exact hp.monotone (by simp)
  have hcov : ∀ t < n, Covers f (Icc (A t) (B t)) (Icc (A (t + 1)) (B (t + 1))) := by
    intro t ht
    by_cases htn : t + 1 = n
    · have h1 : t < n := ht
      have h2 : ¬ (t + 1 < n) := by omega
      have hs₀_t : s₀ + t = m₀ - 2 := by omega
      simp only [A, B, h1, h2, ↓reduceDIte, hs₀_t]
      obtain ⟨_, _, hmn, hmx⟩ := hback_even
      exact covers_basic hf hp hfp (seq (m₀ - 2)) (seq s₀)
        (hseq_lt (m₀ - 2) (by omega)) (hseq_lt s₀ (by omega)) hmn hmx
    · have h1 : t < n := ht
      have h2 : t + 1 < n := by omega
      simp only [A, B, h1, h2, ↓reduceDIte]
      obtain ⟨_, _, hmn, hmx⟩ := hseq_edges (s₀ + t) (by omega)
      have hsucc : s₀ + (t + 1) = s₀ + t + 1 := by omega
      simp only [hsucc]
      exact covers_basic hf hp hfp (seq (s₀ + t)) (seq (s₀ + t + 1))
        (hseq_lt (s₀ + t) (by omega)) (hseq_lt (s₀ + t + 1) (by omega)) hmn hmx
  have hcyc : A n = A 0 ∧ B n = B 0 := by
    simp [A, B, show 0 < n by omega]
  obtain ⟨y, hy0, hyn, hyi⟩ := periodic_of_covers_cycle hf (by omega : 1 ≤ n) hab hcov hcyc
  have hy_not_orbit : ∀ i : Fin m₀, y ≠ p i := by
    intro i hyi_eq
    have hf_iter : ∀ t : ℕ, f^[t] (p i) = p (σ^[t] i) := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih, hfp, Function.iterate_succ_apply']
    have hσn : σ^[n] i = i := by
      apply hp.injective
      rw [← hf_iter n, ← hyi_eq]
      exact hyn
    exact hσ_lt n (by omega) (by omega) i hσn
  have hdvd : minimalPeriod f y ∣ n := isPeriodicPt_iff_minimalPeriod_dvd.mp hyn
  have hpos : 0 < minimalPeriod f y := Nat.pos_of_ne_zero (fun h0 => by
    have := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd); omega)
  have hle : minimalPeriod f y ≤ n := Nat.le_of_dvd (by omega) hdvd
  refine ⟨y, ?_⟩
  by_contra hne_q
  obtain ⟨q, hq_def⟩ : ∃ q, minimalPeriod f y = q := ⟨_, rfl⟩
  rw [hq_def] at hle hne_q
  have hqt : q < n := lt_of_le_of_ne hle hne_q
  have hq_per : f^[q] y = y := by
    rw [← hq_def]; exact (isPeriodicPt_minimalPeriod f y).eq
  have hy_mem : y ∈ Icc (p ⟨seq s₀, by have := hseq_lt s₀ (by omega); omega⟩)
      (p ⟨seq s₀ + 1, hseq_lt s₀ (by omega)⟩) := by
    simpa [A, B, show 0 < n by omega] using hy0
  have hq_mem : f^[q] y ∈ Icc (p ⟨seq (s₀ + q), by have := hseq_lt (s₀ + q) (by omega); omega⟩)
      (p ⟨seq (s₀ + q) + 1, hseq_lt (s₀ + q) (by omega)⟩) := by
    simpa [A, B, hqt] using hyi q hqt.le
  rw [hq_per] at hq_mem
  have hseq_ne : seq s₀ ≠ seq (s₀ + q) := by
    intro heq
    have h : (⟨s₀, by omega⟩ : Fin (m₀ - 1)) = ⟨s₀ + q, by omega⟩ := hseq_inj heq
    have : s₀ = s₀ + q := congrArg Fin.val h
    omega
  rcases lt_or_gt_of_ne hseq_ne with h1 | h2
  · have h_le : (⟨seq s₀ + 1, hseq_lt s₀ (by omega)⟩ : Fin m₀) ≤
        ⟨seq (s₀ + q), by have := hseq_lt (s₀ + q) (by omega); omega⟩ := Fin.le_def.mpr h1
    have hy_eq : y = p ⟨seq (s₀ + q), by have := hseq_lt (s₀ + q) (by omega); omega⟩ :=
      le_antisymm (hy_mem.2.trans (hp.monotone h_le)) hq_mem.1
    exact hy_not_orbit _ hy_eq
  · have h_le : (⟨seq (s₀ + q) + 1, hseq_lt (s₀ + q) (by omega)⟩ : Fin m₀) ≤
        ⟨seq s₀, by have := hseq_lt s₀ (by omega); omega⟩ := Fin.le_def.mpr h2
    have hy_eq : y = p ⟨seq s₀, by have := hseq_lt s₀ (by omega); omega⟩ :=
      le_antisymm (hq_mem.2.trans (hp.monotone h_le)) hy_mem.1
    exact hy_not_orbit _ hy_eq

/-- If `m₀ ≥ 3` is the least odd period (`≥ 3`) of a continuous map `f : ℝ → ℝ`, then `f` has
periodic points of minimal period `n` for every `n` with `m₀ ≺_S n`. -/
theorem period_of_minimal_odd {f : ℝ → ℝ} (hf : Continuous f) {m₀ : ℕ}
    (hm3 : 3 ≤ m₀) (hm_odd : Odd m₀)
    (hmin : ∀ k, 3 ≤ k → k < m₀ → Odd k → ¬ ∃ z : ℝ, minimalPeriod f z = k)
    {x₀ : ℝ} (hper : minimalPeriod f x₀ = m₀)
    {n : ℕ} (hlt : sharkovskiiLt m₀ n) :
    ∃ y : ℝ, minimalPeriod f y = n := by
  by_cases hn1 : n = 1
  · subst hn1; exact period_one_of_period_ge_two hf (by omega : 2 ≤ m₀) hper
  have hn_ge2 : 2 ≤ n := by have := hlt.2.1; omega
  have hn_ne : n ≠ m₀ := fun h => sharkovskiiLt_irrefl m₀ (h ▸ hlt)
  obtain ⟨p, σ, hp, hfp, hσ_m, hσ_lt⟩ := sorted_orbit_of_minimalPeriod (by omega) hper
  let Sgt := (Finset.range m₀).filter (fun i => ∃ hi : i < m₀, i < (σ ⟨i, hi⟩).val)
  have h0_mem : 0 ∈ Sgt := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    ⟨by omega, by
      have h0 := hσ_lt 1 (by norm_num) (by omega) ⟨0, by omega⟩
      rw [Function.iterate_one] at h0
      have : (σ ⟨0, by omega⟩).val ≠ 0 := fun h => h0 (Fin.ext h)
      omega⟩⟩
  let a := Sgt.max' ⟨0, h0_mem⟩
  have ha_mem := Finset.mem_filter.mp (Sgt.max'_mem ⟨0, h0_mem⟩)
  obtain ⟨ha_lt, hsa_gt⟩ := ha_mem.2
  have ha1 : a + 1 < m₀ := by
    have := (σ ⟨a, ha_lt⟩).isLt
    omega
  have hsa1 : (σ ⟨a + 1, ha1⟩).val ≤ a := by
    have hnot : a + 1 ∉ Sgt := fun h => by
      have := Finset.le_max' Sgt (a + 1) h; omega
    simp only [Sgt, Finset.mem_filter, Finset.mem_range, not_and, not_exists, not_lt] at hnot
    have hle := hnot ha1 ha1
    have hne : σ ⟨a + 1, ha1⟩ ≠ ⟨a + 1, ha1⟩ := by
      simpa [Function.iterate_one] using hσ_lt 1 (by norm_num) (by omega) ⟨a + 1, ha1⟩
    have hne_val : (σ ⟨a + 1, ha1⟩).val ≠ a + 1 := fun h => hne (Fin.ext h)
    omega
  obtain ⟨seq, hseq0, hseq_lt, hseq_edges, hseq_back, hseq_inj, hseq_next, hseq_noback⟩ :=
    odd_cycle_path hf hm3 hm_odd hmin hp hfp hσ_m hσ_lt ha1 hsa_gt hsa1
  by_cases hn_ge : m₀ - 1 ≤ n
  · exact period_of_minimal_odd_ge hf hm3 hp hfp hσ_m hσ_lt ha1 hsa_gt hsa1
      hseq0 hseq_lt hseq_edges hseq_back hseq_inj hn_ge hn_ne
  · have hn_lt : n < m₀ - 1 := by omega
    have hm5 : 5 ≤ m₀ := by
      rcases hm_odd with ⟨k_odd, hk_odd⟩
      omega
    have hn_even : Even n := by
      have h := hlt.2.2
      have hm_e : m₀.factorization 2 = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hm_odd.not_two_dvd_nat
      dsimp only at h
      rw [hm_e, pow_zero, Nat.div_one] at h
      simp only [show 1 < m₀ by omega, ↓reduceIte] at h
      split_ifs at h with hon
      · by_cases hen : n.factorization 2 = 0
        · rcases h with h | ⟨_, h⟩
          · omega
          · rw [hen, pow_zero, Nat.div_one] at h; omega
        · exact even_iff_two_dvd.mpr ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
            (by omega)).mpr (by omega))
      · exact even_iff_two_dvd.mpr ((Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two
          (by omega)).mpr (by
            by_contra h0
            have h0' : n.factorization 2 = 0 := by omega
            rw [h0', pow_zero, Nat.div_one] at hon
            omega))
    by_cases hleft : seq 1 < a
    · exact period_of_minimal_odd_even_lt_left hf hm5 hm_odd hp hfp hσ_m hσ_lt ha1 hsa_gt hsa1
        hseq0 hseq_lt hseq_edges hseq_inj hseq_next hseq_noback hleft hn_even hn_ge2 hn_lt
    · have hseq1_ne : seq 1 ≠ a := by
        intro h1a
        have : (⟨1, by omega⟩ : Fin (m₀ - 1)) = ⟨0, by omega⟩ := hseq_inj (by simp [h1a, hseq0])
        have : (1 : ℕ) = 0 := congrArg Fin.val this
        omega
      have hright : a < seq 1 := by omega
      let g : ℝ → ℝ := fun x => - f (- x)
      have hg : Continuous g := hf.comp continuous_neg |>.neg
      have hg_iter : ∀ k z, g^[k] (- z) = - f^[k] z := by
        intro k z
        induction k with
        | zero => rfl
        | succ k ih => simp [Function.iterate_succ_apply', ih, g]
      have hg_per : ∀ z, minimalPeriod g (- z) = minimalPeriod f z := by
        intro z
        apply le_antisymm
        · by_cases hf0 : minimalPeriod f z = 0
          · have : minimalPeriod g (- z) = 0 := by
              by_contra hg0
              have hg_pos : 0 < minimalPeriod g (- z) := Nat.pos_of_ne_zero hg0
              have hg_pt := (isPeriodicPt_minimalPeriod g (- z)).eq
              rw [hg_iter] at hg_pt
              have hf_pt : IsPeriodicPt f (minimalPeriod g (- z)) z := neg_inj.mp hg_pt
              have := isPeriodicPt_iff_minimalPeriod_dvd.mp hf_pt
              rw [hf0] at this
              omega
            omega
          · have hf_pt := (isPeriodicPt_minimalPeriod f z).eq
            have hg_pt : IsPeriodicPt g (minimalPeriod f z) (- z) := by
              dsimp only [IsPeriodicPt, Function.IsFixedPt]
              rw [hg_iter, hf_pt]
            exact Nat.le_of_dvd (Nat.pos_of_ne_zero hf0)
              (isPeriodicPt_iff_minimalPeriod_dvd.mp hg_pt)
        · by_cases hg0 : minimalPeriod g (- z) = 0
          · have : minimalPeriod f z = 0 := by
              by_contra hf0
              have hf_pos : 0 < minimalPeriod f z := Nat.pos_of_ne_zero hf0
              have hf_pt := (isPeriodicPt_minimalPeriod f z).eq
              have hg_pt : IsPeriodicPt g (minimalPeriod f z) (- z) := by
                dsimp only [IsPeriodicPt, Function.IsFixedPt]
                rw [hg_iter, hf_pt]
              have := isPeriodicPt_iff_minimalPeriod_dvd.mp hg_pt
              rw [hg0] at this
              omega
            omega
          · have hg_pt := (isPeriodicPt_minimalPeriod g (- z)).eq
            rw [hg_iter] at hg_pt
            have hf_pt : IsPeriodicPt f (minimalPeriod g (- z)) z := neg_inj.mp hg_pt
            exact Nat.le_of_dvd (Nat.pos_of_ne_zero hg0)
              (isPeriodicPt_iff_minimalPeriod_dvd.mp hf_pt)
      let p' : Fin m₀ → ℝ := fun i => - p ⟨m₀ - 1 - i.val, by omega⟩
      let σ' : Fin m₀ → Fin m₀ := fun i =>
        ⟨m₀ - 1 - (σ ⟨m₀ - 1 - i.val, by omega⟩).val, by omega⟩
      have hp' : StrictMono p' := by
        intro i j hij
        dsimp [p']
        have := i.isLt; have := j.isLt
        exact neg_lt_neg (hp (by simp [Fin.lt_def]; omega))
      have hfp' : ∀ i : Fin m₀, g (p' i) = p' (σ' i) := by
        intro i
        dsimp [g, p', σ']
        rw [neg_neg, hfp]
        have := (σ ⟨m₀ - 1 - i.val, by omega⟩).isLt
        congr 1; exact congrArg p (Fin.ext (by dsimp; omega))
      have hσ'_iter : ∀ k (i : Fin m₀),
          (σ'^[k] i).val = m₀ - 1 - (σ^[k] ⟨m₀ - 1 - i.val, by omega⟩).val := by
        intro k i
        induction k with
        | zero =>
          have := i.isLt
          simp only [Function.iterate_zero, id_eq]
          omega
        | succ k ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          dsimp [σ']
          have := (σ^[k] ⟨m₀ - 1 - i.val, by omega⟩).isLt
          have h_sub : m₀ - 1 - (σ'^[k] i).val = (σ^[k] ⟨m₀ - 1 - i.val, by omega⟩).val := by
            rw [ih]; omega
          have h_eq : (⟨m₀ - 1 - (σ'^[k] i).val, by omega⟩ : Fin m₀) =
              σ^[k] ⟨m₀ - 1 - i.val, by omega⟩ := Fin.ext h_sub
          rw [h_eq]
      have hσ'_m : ∀ i, σ'^[m₀] i = i := by
        intro i; apply Fin.ext; rw [hσ'_iter, hσ_m]; have := i.isLt; dsimp; omega
      have hσ'_lt : ∀ k, 0 < k → k < m₀ → ∀ i, σ'^[k] i ≠ i := by
        intro k hk1 hk2 i hfix
        have heq := congrArg Fin.val hfix
        rw [hσ'_iter] at heq
        have := (σ^[k] ⟨m₀ - 1 - i.val, by omega⟩).isLt
        have := i.isLt
        have h_eq : (σ^[k] ⟨m₀ - 1 - i.val, by omega⟩).val = m₀ - 1 - i.val := by omega
        exact hσ_lt k hk1 hk2 ⟨m₀ - 1 - i.val, by omega⟩ (Fin.ext h_eq)
      let a' := m₀ - 2 - a
      have ha'1 : a' + 1 < m₀ := by omega
      have hsa' : a' + 1 ≤ (σ' ⟨a', by omega⟩).val := by
        dsimp [σ']
        have h_eq1 : (⟨m₀ - 1 - a', by omega⟩ : Fin m₀) = ⟨a + 1, ha1⟩ := Fin.ext (by dsimp [a']; omega)
        rw [h_eq1]
        have := (σ ⟨a + 1, ha1⟩).isLt
        dsimp [a']; omega
      have hsa'1 : (σ' ⟨a' + 1, ha'1⟩).val ≤ a' := by
        dsimp [σ']
        have h_eq : (⟨m₀ - 1 - (a' + 1), by omega⟩ : Fin m₀) = ⟨a, ha_lt⟩ :=
          Fin.ext (by dsimp [a']; omega)
        rw [h_eq]
        have := (σ ⟨a, ha_lt⟩).isLt
        have ha_le : a + 1 ≤ (σ ⟨a, ha_lt⟩).val := hsa_gt
        dsimp [a']; omega
      let seq' : ℕ → ℕ := fun t => m₀ - 2 - seq t
      have hseq'0 : seq' 0 = a' := by simp [seq', a', hseq0]
      have hseq'_lt : ∀ t ≤ m₀ - 2, seq' t + 1 < m₀ := by
        intro t ht; have := hseq_lt t ht; dsimp [seq']; omega
      have hOEdge' : ∀ u v, u + 1 < m₀ → v + 1 < m₀ →
          OEdge σ u v → OEdge σ' (m₀ - 2 - u) (m₀ - 2 - v) := by
        intro u v hu hv ⟨hu', hv', hmn, hmx⟩
        have h_idx1 : m₀ - 1 - (m₀ - 2 - u) = u + 1 := by omega
        have h_idx2 : m₀ - 1 - (m₀ - 2 - u + 1) = u := by omega
        have h_eq1 : (σ ⟨m₀ - 1 - (m₀ - 2 - u), by omega⟩).val = (σ ⟨u + 1, hu⟩).val :=
          congrArg Fin.val (congrArg σ (Fin.ext h_idx1))
        have h_eq2 : (σ ⟨m₀ - 1 - (m₀ - 2 - u + 1), by omega⟩).val = (σ ⟨u, by omega⟩).val :=
          congrArg Fin.val (congrArg σ (Fin.ext h_idx2))
        have h_lt1 := (σ ⟨u + 1, hu⟩).isLt
        have h_lt2 := (σ ⟨u, by omega⟩).isLt
        refine ⟨by omega, by omega, ?_, ?_⟩
        · dsimp [σ']; rw [h_eq1, h_eq2]
          rcases le_total (σ ⟨u, by omega⟩).val (σ ⟨u + 1, hu⟩).val with hxy | hxy
          · rw [max_eq_right hxy] at hmx
            rw [min_eq_left (by omega)]
            omega
          · rw [max_eq_left hxy] at hmx
            rw [min_eq_right (by omega)]
            omega
        · dsimp [σ']; rw [h_eq1, h_eq2]
          rcases le_total (σ ⟨u, by omega⟩).val (σ ⟨u + 1, hu⟩).val with hxy | hxy
          · rw [min_eq_left hxy] at hmn
            rw [max_eq_right (by omega)]
            omega
          · rw [min_eq_right hxy] at hmn
            rw [max_eq_left (by omega)]
            omega
      have hOEdge_back' : ∀ u v, u + 1 < m₀ → v + 1 < m₀ →
          OEdge σ' (m₀ - 2 - u) v → OEdge σ u (m₀ - 2 - v) := by
        intro u v hu hv ⟨hu', hv', hmn, hmx⟩
        have h_idx1 : m₀ - 1 - (m₀ - 2 - u) = u + 1 := by omega
        have h_idx2 : m₀ - 1 - (m₀ - 2 - u + 1) = u := by omega
        have h_eq1 : (σ ⟨m₀ - 1 - (m₀ - 2 - u), by omega⟩).val = (σ ⟨u + 1, hu⟩).val :=
          congrArg Fin.val (congrArg σ (Fin.ext h_idx1))
        have h_eq2 : (σ ⟨m₀ - 1 - (m₀ - 2 - u + 1), by omega⟩).val = (σ ⟨u, by omega⟩).val :=
          congrArg Fin.val (congrArg σ (Fin.ext h_idx2))
        have h_lt1 := (σ ⟨u + 1, hu⟩).isLt
        have h_lt2 := (σ ⟨u, by omega⟩).isLt
        dsimp [σ'] at hmn hmx
        rw [h_eq1, h_eq2] at hmn hmx
        refine ⟨hu, by omega, ?_, ?_⟩
        · rcases le_total (σ ⟨u, by omega⟩).val (σ ⟨u + 1, hu⟩).val with hxy | hxy
          · rw [max_eq_right (by omega)] at hmx
            rw [min_eq_left hxy]
            omega
          · rw [max_eq_left (by omega)] at hmx
            rw [min_eq_right hxy]
            omega
        · rcases le_total (σ ⟨u, by omega⟩).val (σ ⟨u + 1, hu⟩).val with hxy | hxy
          · rw [min_eq_left (by omega)] at hmn
            rw [max_eq_right hxy]
            omega
          · rw [min_eq_right (by omega)] at hmn
            rw [max_eq_left hxy]
            omega
      have hseq'_edges : ∀ t < m₀ - 2, OEdge σ' (seq' t) (seq' (t + 1)) := by
        intro t ht
        exact hOEdge' (seq t) (seq (t + 1)) (hseq_lt t ht.le) (hseq_lt (t + 1) (by omega))
          (hseq_edges t ht)
      have hseq'_inj : Function.Injective (fun t : Fin (m₀ - 1) => seq' t.val) := by
        intro t₁ t₂ ht
        have h1 := hseq_lt t₁.val (by omega)
        have h2 := hseq_lt t₂.val (by omega)
        dsimp [seq'] at ht
        exact hseq_inj (show seq t₁.val = seq t₂.val by omega)
      have hseq'_next : ∀ t < m₀ - 2, ∀ u, OEdge σ' (seq' t) u → ∃ s ≤ t + 1, seq' s = u := by
        intro t ht u hu
        have hu_lt : u + 1 < m₀ := by obtain ⟨_, hu', _⟩ := hu; exact hu'
        have h_orig := hOEdge_back' (seq t) u (hseq_lt t ht.le) hu_lt hu
        obtain ⟨s, hs, hsu⟩ := hseq_next t ht (m₀ - 2 - u) h_orig
        exact ⟨s, hs, by dsimp [seq']; omega⟩
      have hseq'_noback : ∀ t, 1 ≤ t → t < m₀ - 2 → ¬ OEdge σ' (seq' t) a' := by
        intro t ht1 ht2 h_edge
        have h_orig := hOEdge_back' (seq t) a' (hseq_lt t ht2.le) ha'1 h_edge
        have : m₀ - 2 - a' = a := by dsimp [a']; omega
        rw [this] at h_orig
        exact hseq_noback t ht1 ht2 h_orig
      have hleft' : seq' 1 < a' := by
        have h1_lt := hseq_lt 1 (by omega)
        dsimp [seq', a']; omega
      obtain ⟨y', hy'⟩ := period_of_minimal_odd_even_lt_left hg hm5 hm_odd hp' hfp' hσ'_m hσ'_lt
        ha'1 hsa' hsa'1 hseq'0 hseq'_lt hseq'_edges hseq'_inj hseq'_next hseq'_noback hleft'
        hn_even hn_ge2 hn_lt
      exact ⟨- y', by rw [← hg_per (- y'), neg_neg, hy']⟩

/-- If a continuous map `f : ℝ → ℝ` has a periodic point of odd minimal period `m ≥ 3`,
then `f` has periodic points of minimal period `n` for every `n` with `m ≺_S n`. -/
theorem period_of_odd {f : ℝ → ℝ} (hf : Continuous f) {m : ℕ}
    (hm3 : 3 ≤ m) (hm_odd : Odd m) {x : ℝ} (hper : minimalPeriod f x = m)
    {n : ℕ} (hlt : sharkovskiiLt m n) :
    ∃ y : ℝ, minimalPeriod f y = n := by
  classical
  let P : ℕ → Prop := fun k => 3 ≤ k ∧ Odd k ∧ ∃ z : ℝ, minimalPeriod f z = k
  have hex : ∃ k, P k := ⟨m, hm3, hm_odd, x, hper⟩
  let m₀ := Nat.find hex
  obtain ⟨hm0_3, hm0_odd, x₀, hx₀⟩ := Nat.find_spec hex
  have hm0_le : m₀ ≤ m := Nat.find_min' hex ⟨hm3, hm_odd, x, hper⟩
  have hmin : ∀ k, 3 ≤ k → k < m₀ → Odd k → ¬ ∃ z : ℝ, minimalPeriod f z = k := by
    intro k hk3 hkm hk_odd ⟨z, hz⟩
    exact Nat.find_min hex hkm ⟨hk3, hk_odd, z, hz⟩
  have hlt0 : sharkovskiiLt m₀ n := by
    rcases eq_or_lt_of_le hm0_le with rfl | hm0_lt
    · exact hlt
    · have hm0_lt_m : sharkovskiiLt m₀ m := by
        refine ⟨by omega, by omega, ?_⟩
        have e0 : m₀.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hm0_odd.not_two_dvd_nat
        have em : m.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hm_odd.not_two_dvd_nat
        dsimp only
        rw [e0, em, pow_zero, Nat.div_one, Nat.div_one]
        simp only [show 1 < m₀ by omega, show 1 < m by omega, ↓reduceIte]
        exact Or.inr ⟨trivial, hm0_lt⟩
      exact sharkovskiiLt_trans hm0_lt_m hlt
  exact period_of_minimal_odd hf hm0_3 hm0_odd hmin hx₀ hlt0

/-! ### 6. Main Theorem: Sharkovskii's Theorem and Period 3 Implies All Periods -/

private lemma minimalPeriod_iterate_odd {f : ℝ → ℝ} {x : ℝ} {e o : ℕ}
    (ho : 1 ≤ o) (hper : minimalPeriod f x = 2 ^ e * o) :
    minimalPeriod (f^[2 ^ e]) x = o := by
  have hper_o : IsPeriodicPt (f^[2 ^ e]) o x := by
    rw [IsPeriodicPt, ← Function.iterate_mul, ← hper]
    exact (isPeriodicPt_minimalPeriod f x).eq
  have hdvd : minimalPeriod (f^[2 ^ e]) x ∣ o :=
    isPeriodicPt_iff_minimalPeriod_dvd.mp hper_o
  have hpos : 0 < minimalPeriod (f^[2 ^ e]) x := Nat.pos_of_ne_zero (fun h0 => by
    have := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd); omega)
  have hle : minimalPeriod (f^[2 ^ e]) x ≤ o := Nat.le_of_dvd ho hdvd
  by_contra hne
  have hlt : minimalPeriod (f^[2 ^ e]) x < o := lt_of_le_of_ne hle hne
  have hper_f : IsPeriodicPt f (2 ^ e * minimalPeriod (f^[2 ^ e]) x) x := by
    rw [IsPeriodicPt, Function.iterate_mul]
    exact (isPeriodicPt_minimalPeriod (f^[2 ^ e]) x).eq
  have hdvd_f : 2 ^ e * o ∣ 2 ^ e * minimalPeriod (f^[2 ^ e]) x :=
    hper ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp hper_f
  have hdvd_o : o ∣ minimalPeriod (f^[2 ^ e]) x :=
    Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd_f
  exact absurd (Nat.le_of_dvd hpos hdvd_o) (not_le_of_gt hlt)

private lemma period_of_iterate_even_mul {f : ℝ → ℝ} {y : ℝ} {e k o : ℕ}
    (hk : 1 ≤ k) (ho_odd : Odd o)
    (hper_g : minimalPeriod (f^[2 ^ e]) y = 2 ^ k * o) :
    minimalPeriod f y = 2 ^ (e + k) * o := by
  have hy_per : IsPeriodicPt f (2 ^ (e + k) * o) y := by
    have h1 := (isPeriodicPt_minimalPeriod (f^[2 ^ e]) y).eq
    rw [hper_g] at h1
    rw [IsPeriodicPt]
    calc f^[2 ^ (e + k) * o] y
        = f^[2 ^ e * (2 ^ k * o)] y := by congr 1; ring
      _ = (f^[2 ^ e])^[2 ^ k * o] y := Function.iterate_mul f (2 ^ e) (2 ^ k * o) ▸ rfl
      _ = y := h1
  have hdvd : minimalPeriod f y ∣ 2 ^ (e + k) * o :=
    isPeriodicPt_iff_minimalPeriod_dvd.mp hy_per
  have hpos : 0 < minimalPeriod f y := Nat.pos_of_ne_zero (fun h0 => by
    have hmul : 2 ^ (e + k) * o = 0 := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd)
    have hmul_pos : 0 < 2 ^ (e + k) * o := Nat.mul_pos (by positivity) ho_odd.pos
    omega)
  have hp_decomp := Nat.ordProj_mul_ordCompl_eq_self (minimalPeriod f y) 2
  set ep := (minimalPeriod f y).factorization 2
  set op := (minimalPeriod f y) / 2 ^ ep
  have h2_ndvd_op : ¬ (2 ∣ op) := Nat.not_dvd_ordCompl Nat.prime_two hpos.ne'
  have hop_odd : Odd op := Nat.odd_iff.mpr (by omega)
  have hnot_dvd : ¬ (minimalPeriod f y ∣ 2 ^ (e + k - 1) * o) := by
    intro hdiv
    have h_iter : (f^[2 ^ e])^[2 ^ (k - 1) * o] y = y := by
      rw [← Function.iterate_mul]
      have hexp : 2 ^ e * (2 ^ (k - 1) * o) = 2 ^ (e + k - 1) * o := by
        rw [← mul_assoc, ← pow_add, show e + (k - 1) = e + k - 1 by omega]
      rw [hexp]
      exact (isPeriodicPt_iff_minimalPeriod_dvd.mpr hdiv).eq
    have hdvd_g := isPeriodicPt_iff_minimalPeriod_dvd.mp h_iter
    rw [hper_g] at hdvd_g
    have hpos_g : 0 < 2 ^ (k - 1) * o := Nat.mul_pos (by positivity) ho_odd.pos
    have hle := Nat.le_of_dvd hpos_g hdvd_g
    have : 2 ^ (k - 1) * o < 2 ^ k * o := by
      have hpow : 2 ^ (k - 1) < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) (by omega)
      exact Nat.mul_lt_mul_of_pos_right hpow ho_odd.pos
    omega
  have hep_ge : e + k ≤ ep := by
    by_contra hlt
    have hle : ep ≤ e + k - 1 := by omega
    have hop_dvd : op ∣ o := by
      rw [← hp_decomp] at hdvd
      have hcop : Nat.Coprime op (2 ^ (e + k)) := (Nat.Coprime.symm (Nat.coprime_two_left.mpr hop_odd)).pow_right _
      exact hcop.dvd_of_dvd_mul_left (dvd_trans (dvd_mul_left op (2 ^ ep)) hdvd)
    exact hnot_dvd (hp_decomp ▸ mul_dvd_mul (Nat.pow_dvd_pow 2 hle) hop_dvd)
  have hep_le : ep ≤ e + k := by
    rw [← hp_decomp] at hdvd
    have : 2 ^ ep ∣ 2 ^ (e + k) * o := dvd_trans (dvd_mul_right (2 ^ ep) op) hdvd
    have hcop : Nat.Coprime (2 ^ ep) o := (Nat.coprime_two_left.mpr ho_odd).pow_left ep
    have : 2 ^ ep ∣ 2 ^ (e + k) := hcop.dvd_of_dvd_mul_right this
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp this
  have hep_eq : ep = e + k := le_antisymm hep_le hep_ge
  have hop_eq : op = o := by
    apply Nat.dvd_antisymm
    · have : 2 ^ (e + k) * op ∣ 2 ^ (e + k) * o := by
        rw [← hp_decomp, hep_eq] at hdvd; exact hdvd
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) this
    · have h1 : (f^[2 ^ e])^[2 ^ k * op] y = y := by
        rw [← Function.iterate_mul]
        have hexp : 2 ^ e * (2 ^ k * op) = minimalPeriod f y := by
          rw [← mul_assoc, ← pow_add, ← hep_eq, hp_decomp]
        rw [hexp]
        exact (isPeriodicPt_minimalPeriod f y).eq
      have h2 : 2 ^ k * o ∣ 2 ^ k * op :=
        hper_g ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp h1
      exact Nat.dvd_of_mul_dvd_mul_left (by positivity) h2
  rw [← hp_decomp, hep_eq, hop_eq]

private lemma period_power_two_le {f : ℝ → ℝ} (hf : Continuous f) {a b : ℕ}
    (hab : b ≤ a) {x : ℝ} (hper : minimalPeriod f x = 2 ^ a) :
    ∃ y : ℝ, minimalPeriod f y = 2 ^ b := by
  obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
  induction d generalizing x with
  | zero => exact ⟨x, by simpa using hper⟩
  | succ d ih =>
    have hper' : minimalPeriod f x = 2 ^ ((b + d) + 1) := by simpa [add_assoc] using hper
    obtain ⟨y, hy⟩ := period_power_two_pred hf hper'
    exact ih (by omega) hy

/-- **Sharkovskii's theorem**: if `f : ℝ → ℝ` is continuous and has a periodic point of
minimal period `m`, and `m ≺_S n` in the Sharkovskii order, then `f` has a periodic point
of minimal period `n`. -/
theorem sharkovskii {f : ℝ → ℝ} (hf : Continuous f) {m n : ℕ}
    (hlt : sharkovskiiLt m n) {x : ℝ} (hper : minimalPeriod f x = m) :
    ∃ y : ℝ, minimalPeriod f y = n := by
  have hm1 : 1 ≤ m := hlt.1
  have hn1 : 1 ≤ n := hlt.2.1
  let em := m.factorization 2
  let om := m / 2 ^ em
  let en := n.factorization 2
  let on' := n / 2 ^ en
  have hm_eq : 2 ^ em * om = m := Nat.ordProj_mul_ordCompl_eq_self m 2
  have hn_eq : 2 ^ en * on' = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hom_pos : 1 ≤ om := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m 2)) (by positivity)
  have hon_pos : 1 ≤ on' := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n 2)) (by positivity)
  have hom_odd : Odd om := by
    have hnd : ¬ (2 ∣ om) := Nat.not_dvd_ordCompl Nat.prime_two (by omega : m ≠ 0)
    rw [Nat.dvd_iff_mod_eq_zero] at hnd
    exact Nat.odd_iff.mpr (by omega)
  have hon_odd : Odd on' := by
    have hnd : ¬ (2 ∣ on') := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n ≠ 0)
    rw [Nat.dvd_iff_mod_eq_zero] at hnd
    exact Nat.odd_iff.mpr (by omega)
  by_cases hom1 : om = 1
  · have hm_pow : m = 2 ^ em := by rw [← hm_eq, hom1, mul_one]
    have hon1 : on' = 1 ∧ en < em := by
      have h := hlt.2.2
      dsimp only at h
      change (if 1 < om then _ else _) at h
      simp only [show ¬ 1 < om by omega, ↓reduceIte] at h
      change (if 1 < on' then _ else _) at h
      split_ifs at h with hon
      exact ⟨by omega, h⟩
    have hn_pow : n = 2 ^ en := by rw [← hn_eq, hon1.1, mul_one]
    rw [hn_pow]
    exact period_power_two_le hf hon1.2.le (hm_pow ▸ hper)
  · have hom3 : 3 ≤ om := by
      obtain ⟨k, hk⟩ := hom_odd
      omega
    have hg : Continuous (f^[2 ^ em]) := hf.iterate (2 ^ em)
    have hper_g : minimalPeriod (f^[2 ^ em]) x = om := minimalPeriod_iterate_odd hom_pos (hm_eq ▸ hper)
    by_cases hon1 : on' = 1
    · have hn_pow : n = 2 ^ en := by rw [← hn_eq, hon1, mul_one]
      by_cases hen_le : en ≤ em
      · have hlt2 : sharkovskiiLt om 2 := by
          refine ⟨by omega, by norm_num, ?_⟩
          have e_om : om.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hom_odd.not_two_dvd_nat
          have e_2 : (2 : ℕ).factorization 2 = 1 := Nat.Prime.factorization_self Nat.prime_two
          dsimp only
          rw [e_om, e_2, pow_zero, pow_one, Nat.div_one, Nat.div_self (by norm_num)]
          simp [show 1 < om by omega]
        obtain ⟨y, hy⟩ := period_of_odd hg hom3 hom_odd hper_g hlt2
        have hy_f : minimalPeriod f y = 2 ^ (em + 1) := by
          have := period_of_iterate_even_mul (e := em) (k := 1) (o := 1) (by norm_num) odd_one
            (by simpa using hy)
          simpa using this
        rw [hn_pow]
        exact period_power_two_le hf (by omega) hy_f
      · have hen_gt : em < en := by omega
        let k := en - em
        have hk : 1 ≤ k := by omega
        have hlt_pow : sharkovskiiLt om (2 ^ k) := by
          refine ⟨by omega, by exact Nat.one_le_pow k 2 (by norm_num), ?_⟩
          have e_om : om.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hom_odd.not_two_dvd_nat
          have e_2k : (2 ^ k).factorization 2 = k := by
            rw [Nat.factorization_pow]
            simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
              Nat.Prime.factorization_self Nat.prime_two, mul_one]
          dsimp only
          rw [e_om, e_2k, pow_zero, Nat.div_one, Nat.div_self (by positivity)]
          simp only [show 1 < om by omega, show ¬ (1 : ℕ) < 1 by decide, ↓reduceIte]
        obtain ⟨y, hy⟩ := period_of_odd hg hom3 hom_odd hper_g hlt_pow
        have hy_f : minimalPeriod f y = 2 ^ (em + k) := by
          have := period_of_iterate_even_mul (e := em) (k := k) (o := 1) hk odd_one
            (by simpa using hy)
          simpa using this
        rw [hn_pow, show en = em + k by omega]
        exact ⟨y, hy_f⟩
    · have hon3 : 3 ≤ on' := by
        obtain ⟨k, hk⟩ := hon_odd
        omega
      have h_rel : em < en ∨ (em = en ∧ om < on') := by
        have h := hlt.2.2
        dsimp only at h
        change (if 1 < om then if 1 < on' then _ else _ else _) at h
        simp only [show 1 < om by omega, show 1 < on' by omega, ↓reduceIte] at h
        exact h
      rcases h_rel with hem_lt | ⟨hem_eq, hom_lt⟩
      · let k := en - em
        have hk : 1 ≤ k := by omega
        have hlt_q : sharkovskiiLt om (2 ^ k * on') := by
          refine ⟨by omega, Nat.mul_pos (by positivity) hon_pos, ?_⟩
          have e_om : om.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hom_odd.not_two_dvd_nat
          have e_q : (2 ^ k * on').factorization 2 = k := by
            have he_on : on'.factorization 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd hon_odd.not_two_dvd_nat
            rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_pow]
            simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one, he_on, add_zero]
          dsimp only
          rw [e_om, e_q, pow_zero, Nat.div_one, Nat.mul_div_cancel_left _ (by positivity)]
          simp only [show 1 < om by omega, show 1 < on' by omega, ↓reduceIte]
          exact Or.inl hk
        obtain ⟨y, hy⟩ := period_of_odd hg hom3 hom_odd hper_g hlt_q
        have hy_f := period_of_iterate_even_mul hk hon_odd hy
        rw [show em + k = en by omega, hn_eq] at hy_f
        exact ⟨y, hy_f⟩
      · have hlt_q : sharkovskiiLt om on' := by
          refine ⟨by omega, by omega, ?_⟩
          have e_om : om.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hom_odd.not_two_dvd_nat
          have e_on : on'.factorization 2 = 0 :=
            Nat.factorization_eq_zero_of_not_dvd hon_odd.not_two_dvd_nat
          dsimp only
          rw [e_om, e_on, pow_zero, Nat.div_one, Nat.div_one]
          simp only [show 1 < om by omega, show 1 < on' by omega, ↓reduceIte]
          exact Or.inr ⟨trivial, hom_lt⟩
        obtain ⟨y, hy⟩ := period_of_odd hg hom3 hom_odd hper_g hlt_q
        have hy_per_f : IsPeriodicPt f (2 ^ em * on') y := by
          rw [IsPeriodicPt, Function.iterate_mul, ← hy]
          exact (isPeriodicPt_minimalPeriod (f^[2 ^ em]) y).eq
        have hdvd_f : minimalPeriod f y ∣ 2 ^ em * on' :=
          isPeriodicPt_iff_minimalPeriod_dvd.mp hy_per_f
        have hpos_f : 0 < minimalPeriod f y := Nat.pos_of_ne_zero (fun h0 => by
          have hmul : 2 ^ em * on' = 0 := Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd_f)
          have hmul_pos : 0 < 2 ^ em * on' := Nat.mul_pos (by positivity) hon_pos
          omega)
        let ep := (minimalPeriod f y).factorization 2
        let op := (minimalPeriod f y) / 2 ^ ep
        have hp_eq := Nat.ordProj_mul_ordCompl_eq_self (minimalPeriod f y) 2
        have hop_pos : 1 ≤ op := Nat.div_pos (Nat.le_of_dvd hpos_f (Nat.ordProj_dvd _ 2)) (by positivity)
        have hop_odd : Odd op := by
          have hnd : ¬ (2 ∣ op) := Nat.not_dvd_ordCompl Nat.prime_two hpos_f.ne'
          rw [Nat.dvd_iff_mod_eq_zero] at hnd
          exact Nat.odd_iff.mpr (by omega)
        have hep_le : ep ≤ em := by
          have : 2 ^ ep ∣ 2 ^ em * on' := dvd_trans (hp_eq ▸ dvd_mul_right (2 ^ ep) op) hdvd_f
          have hcop : Nat.Coprime (2 ^ ep) on' := (Nat.coprime_two_left.mpr hon_odd).pow_left ep
          exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right this)
        have hop_eq : op = on' := by
          apply Nat.dvd_antisymm
          · have : op ∣ 2 ^ em * on' := dvd_trans (hp_eq ▸ dvd_mul_left op (2 ^ ep)) hdvd_f
            have hcop : Nat.Coprime op (2 ^ em) := (Nat.Coprime.symm (Nat.coprime_two_left.mpr hop_odd)).pow_right _
            exact hcop.dvd_of_dvd_mul_left this
          · have h1 : (f^[2 ^ em])^[op] y = y := by
              rw [← Function.iterate_mul]
              have hexp : 2 ^ em * op = 2 ^ (em - ep) * minimalPeriod f y := by
                have : ep + (em - ep) = em := by omega
                calc 2 ^ em * op = 2 ^ (em - ep + ep) * op := by congr 2; omega
                  _ = 2 ^ (em - ep) * (2 ^ ep * op) := by rw [pow_add, mul_assoc]
                  _ = 2 ^ (em - ep) * minimalPeriod f y := by rw [hp_eq]
              rw [hexp, mul_comm]
              exact (IsPeriodicPt.mul_const (isPeriodicPt_minimalPeriod f y) (2 ^ (em - ep))).eq
            exact hy ▸ isPeriodicPt_iff_minimalPeriod_dvd.mp h1
        by_cases hep_eq : ep = em
        · refine ⟨y, ?_⟩
          calc minimalPeriod f y = 2 ^ ep * op := hp_eq.symm
            _ = 2 ^ em * on' := by rw [hep_eq, hop_eq]
            _ = n := by rw [hem_eq, hn_eq]
        · have hep_lt : ep < em := lt_of_le_of_ne hep_le hep_eq
          let k := em - ep
          have hk : 1 ≤ k := by omega
          have hh : Continuous (f^[2 ^ ep]) := hf.iterate (2 ^ ep)
          have hper_h : minimalPeriod (f^[2 ^ ep]) y = on' :=
            minimalPeriod_iterate_odd hon_pos (by
              calc minimalPeriod f y = 2 ^ ep * op := hp_eq.symm
                _ = 2 ^ ep * on' := by rw [hop_eq])
          have hlt_h : sharkovskiiLt on' (2 ^ k * on') := by
            refine ⟨by omega, Nat.mul_pos (by positivity) hon_pos, ?_⟩
            have e_on : on'.factorization 2 = 0 :=
              Nat.factorization_eq_zero_of_not_dvd hon_odd.not_two_dvd_nat
            have e_q : (2 ^ k * on').factorization 2 = k := by
              rw [Nat.factorization_mul (by positivity) (by omega), Nat.factorization_pow]
              simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
                smul_eq_mul, Nat.Prime.factorization_self Nat.prime_two, mul_one, e_on, add_zero]
            dsimp only
            rw [e_on, e_q, pow_zero, Nat.div_one, Nat.mul_div_cancel_left _ (by positivity)]
            simp only [show 1 < on' by omega, ↓reduceIte]
            exact Or.inl hk
          obtain ⟨z, hz⟩ := period_of_odd hh hon3 hon_odd hper_h hlt_h
          have hz_f := period_of_iterate_even_mul hk hon_odd hz
          rw [show ep + k = em by omega, hem_eq, hn_eq] at hz_f
          exact ⟨z, hz_f⟩

/-- **Period 3 implies chaos (Li-Yorke / Sharkovskii corollary)**: if a continuous map
`f : ℝ → ℝ` has a periodic point of minimal period `3`, then it has periodic points of
minimal period `n` for every `n ≥ 1`. -/
theorem period_three_implies_all {f : ℝ → ℝ} (hf : Continuous f)
    {x : ℝ} (hper : minimalPeriod f x = 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ y : ℝ, minimalPeriod f y = n := by
  by_cases hn3 : n = 3
  · exact ⟨x, hn3 ▸ hper⟩
  · exact sharkovskii hf (three_sharkovskiiLt hn hn3) hper

end Sharkovskii
