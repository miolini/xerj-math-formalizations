module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.EReal.Operations

/-!
# Moreau's Theorem — Moreau Decomposition (Xerj Math Q6911202)

This file formalizes Moreau's decomposition theorem (1962, 1965) in an arbitrary real
Hilbert space `H`:

1. **Moreau's cone decomposition (`moreau_cone_decomposition`, `moreau_cone_decomposition_unique`)**:
   For any nonempty closed convex cone `K ⊆ H` and its polar cone
   `K° = {z : H | ∀ y ∈ K, ⟪z, y⟫ ≤ 0}`, every `x : H` decomposes uniquely as
   `x = p + q` with `p ∈ K`, `q ∈ K°`, and `⟪p, q⟫ = 0`, where `p` is the metric
   projection of `x` onto `K`, `q` is the metric projection of `x` onto `K°`, and
   `‖x‖² = ‖p‖² + ‖q‖²`.
2. **Proximal operator existence & uniqueness (`existsUnique_prox`)**:
   For any proper, lower semicontinuous, convex function `f : H → EReal` and any `x : H`,
   there exists a unique global minimizer `p = prox f x` of `y ↦ f y + (1 / 2) * ‖y - x‖²`.
3. **Subdifferential characterization (`isProx_iff_subgrad`)**:
   `IsProx f x p ↔ f p ≠ ⊥ ∧ f p ≠ ⊤ ∧ ∀ y : H, f p + ((inner ℝ (x - p) (y - p) : ℝ) : EReal) ≤ f y`.
4. **Moreau's proximal decomposition (`moreau_decomposition`)**:
   For any proper, lower semicontinuous, convex function `f : H → EReal` with Fenchel
   conjugate `fenchelConj f z = ⨆ y : H, ((inner ℝ z y : ℝ) : EReal) - f y`,
   `x = prox f x + prox (fenchelConj f) x` for every `x : H`.
-/

open Filter Topology

public section

namespace MoreauTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-! ### Part 1: Moreau's Cone Decomposition Theorem -/

/-- The polar cone `K° = {z : H | ∀ y ∈ K, ⟪z, y⟫ ≤ 0}` of a subset `K ⊆ H`. -/
def polarCone (K : Set H) : Set H :=
  {z : H | ∀ y ∈ K, inner ℝ z y ≤ 0}

/-- A subset `K ⊆ H` is a cone if it is closed under nonnegative scalar multiplication. -/
def IsCone (K : Set H) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ y ∈ K, c • y ∈ K

/-- `p` is the metric projection of `x` onto `K` if `p ∈ K` and `‖x - p‖ ≤ ‖x - y‖` for all `y ∈ K`. -/
def IsMetricProj (K : Set H) (x p : H) : Prop :=
  p ∈ K ∧ ∀ y ∈ K, ‖x - p‖ ≤ ‖x - y‖

omit [CompleteSpace H] in
lemma isClosed_polarCone (K : Set H) : IsClosed (polarCone K) := by
  have heq : polarCone K = ⋂ y ∈ K, {z : H | inner ℝ z y ≤ 0} := by
    ext z; simp [polarCone]
  rw [heq]
  exact isClosed_biInter fun y _ => isClosed_le (continuous_id.inner continuous_const) continuous_const

omit [CompleteSpace H] in
lemma convex_polarCone (K : Set H) : Convex ℝ (polarCone K) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb _ y hy
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  have h1 := hz₁ y hy
  have h2 := hz₂ y hy
  nlinarith

omit [CompleteSpace H] in
lemma zero_mem_polarCone (K : Set H) : (0 : H) ∈ polarCone K := by
  intro y _; simp

omit [CompleteSpace H] in
lemma isCone_polarCone (K : Set H) : IsCone (polarCone K) := by
  intro c hc z hz y hy
  rw [inner_smul_left, RCLike.conj_to_real]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hz y hy)

omit [CompleteSpace H] in
/-- Variational inequality characterizing the metric projection onto a convex set. -/
lemma isMetricProj_iff_variational {K : Set H} (hK_conv : Convex ℝ K) {x p : H} (hp : p ∈ K) :
    IsMetricProj K x p ↔ ∀ y ∈ K, inner ℝ (x - p) (y - p) ≤ 0 := by
  constructor
  · rintro ⟨_, hmin⟩ y hy
    by_contra hgt
    push Not at hgt
    have hne : ‖y - p‖ ^ 2 ≠ 0 := by
      intro h0
      have : y - p = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0)
      rw [this, inner_zero_right] at hgt
      linarith
    have hpos : 0 < ‖y - p‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) hne.symm
    set t : ℝ := min 1 (inner ℝ (x - p) (y - p) / ‖y - p‖ ^ 2)
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hgt hpos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have hmem : (1 - t) • p + t • y ∈ K := hK_conv hp hy (by linarith) ht_pos.le (by ring)
    have hdiff : x - ((1 - t) • p + t • y) = (x - p) - t • (y - p) := by
      simp only [sub_smul, one_smul, smul_sub]; abel
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hmin _ hmem) 2
    rw [hdiff] at hsq
    have hexp : ‖(x - p) - t • (y - p)‖ ^ 2 =
        ‖x - p‖ ^ 2 - 2 * t * inner ℝ (x - p) (y - p) + t ^ 2 * ‖y - p‖ ^ 2 := by
      rw [norm_sub_sq_real (x - p) (t • (y - p)), norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow, inner_smul_right]
      ring
    rw [hexp] at hsq
    have ht_le_ratio : t ≤ inner ℝ (x - p) (y - p) / ‖y - p‖ ^ 2 := min_le_right _ _
    have ht_mul : t * ‖y - p‖ ^ 2 ≤ inner ℝ (x - p) (y - p) := (le_div_iff₀ hpos).mp ht_le_ratio
    nlinarith
  · intro hvar
    refine ⟨hp, fun y hy => ?_⟩
    have h1 := hvar y hy
    have hdiff : x - y = (x - p) - (y - p) := by abel
    have hexp : ‖(x - p) - (y - p)‖ ^ 2 =
        ‖x - p‖ ^ 2 - 2 * inner ℝ (x - p) (y - p) + ‖y - p‖ ^ 2 :=
      norm_sub_sq_real (x - p) (y - p)
    have hsq : ‖x - p‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hdiff, hexp]
      nlinarith [sq_nonneg ‖y - p‖]
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - y)]

/-- Existence and uniqueness of metric projection onto any nonempty closed convex set in `H`. -/
lemma existsUnique_isMetricProj {K : Set H} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_ne : K.Nonempty) (x : H) :
    ∃! p : H, IsMetricProj K x p := by
  obtain ⟨p, hpK, hp_inf⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv x
  have hbdd : BddBelow (Set.range fun w : K => ‖x - (w : H)‖) :=
    ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hp_proj : IsMetricProj K x p := ⟨hpK, fun y hy => by
    rw [hp_inf]
    exact ciInf_le hbdd ⟨y, hy⟩⟩
  refine ⟨p, hp_proj, fun q hq => ?_⟩
  have hp_var := (isMetricProj_iff_variational hK_conv hpK).mp hp_proj q hq.1
  have hq_var := (isMetricProj_iff_variational hK_conv hq.1).mp hq p hpK
  have hsq : ‖p - q‖ ^ 2 = inner ℝ (p - q) (p - q) := (real_inner_self_eq_norm_sq _).symm
  have hadd : inner ℝ (p - q) (p - q) =
      inner ℝ (x - p) (q - p) + inner ℝ (x - q) (p - q) := by
    have h1 : inner ℝ (x - p) (q - p) = inner ℝ (p - x) (p - q) := by
      have ha : p - x = -(x - p) := by abel
      have hb : p - q = -(q - p) := by abel
      rw [ha, hb, inner_neg_left, inner_neg_right, neg_neg]
    rw [h1, ← inner_add_left]
    have : (p - x) + (x - q) = p - q := by abel
    rw [this]
  have hle0 : ‖p - q‖ ^ 2 ≤ 0 := by linarith
  have h0 : ‖p - q‖ = 0 := by nlinarith [norm_nonneg (p - q)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm

omit [CompleteSpace H] in
/-- Variational characterization of metric projection onto a closed convex cone. -/
lemma isMetricProj_cone_iff {K : Set H} (hK_conv : Convex ℝ K) (hK_cone : IsCone K)
    {x p : H} (hp : p ∈ K) :
    IsMetricProj K x p ↔ x - p ∈ polarCone K ∧ inner ℝ (x - p) p = 0 := by
  rw [isMetricProj_iff_variational hK_conv hp]
  constructor
  · intro hvar
    have h0K : (0 : H) ∈ K := by simpa using hK_cone 0 le_rfl p hp
    have h2K : (2 : ℝ) • p ∈ K := hK_cone 2 (by norm_num) p hp
    have hle : inner ℝ (x - p) p ≤ 0 := by
      have := hvar ((2 : ℝ) • p) h2K
      have heq : (2 : ℝ) • p - p = p := by module
      rwa [heq] at this
    have hge : 0 ≤ inner ℝ (x - p) p := by
      have := hvar 0 h0K
      simp only [zero_sub, inner_neg_right] at this
      linarith
    have horth : inner ℝ (x - p) p = 0 := le_antisymm hle hge
    refine ⟨fun y hy => ?_, horth⟩
    have := hvar y hy
    rw [inner_sub_right, horth, sub_zero] at this
    exact this
  · rintro ⟨hpol, horth⟩ y hy
    rw [inner_sub_right, horth, sub_zero]
    exact hpol y hy

/-- **Moreau's cone decomposition theorem**:
For any nonempty closed convex cone `K ⊆ H` and any `x : H`, there exist unique `p ∈ K`
and `q ∈ polarCone K` such that `x = p + q` and `inner ℝ p q = 0`; moreover `p` is the
metric projection of `x` onto `K`, `q` is the metric projection of `x` onto `polarCone K`,
and `‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2`. -/
theorem moreau_cone_decomposition {K : Set H} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_cone : IsCone K) (hK_ne : K.Nonempty) (x : H) :
    ∃ p q : H,
      IsMetricProj K x p ∧
      IsMetricProj (polarCone K) x q ∧
      x = p + q ∧
      inner ℝ p q = 0 ∧
      ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
  obtain ⟨p, hp, _⟩ := existsUnique_isMetricProj hK_closed hK_conv hK_ne x
  obtain ⟨hq_pol, horth⟩ := (isMetricProj_cone_iff hK_conv hK_cone hp.1).mp hp
  set q : H := x - p
  have hpq : inner ℝ p q = 0 := by rw [real_inner_comm]; exact horth
  have hq_proj : IsMetricProj (polarCone K) x q := by
    rw [isMetricProj_iff_variational (convex_polarCone K) hq_pol]
    intro z hz
    have hxq : x - q = p := by dsimp [q]; abel
    rw [hxq, inner_sub_right, hpq, sub_zero, real_inner_comm]
    exact hz p hp.1
  have hsum : x = p + q := by dsimp [q]; abel
  have hpyth : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2 := by
    rw [hsum, norm_add_sq_real, hpq]; ring
  exact ⟨p, q, hp, hq_proj, hsum, hpq, hpyth⟩

omit [CompleteSpace H] in
/-- Uniqueness of Moreau's cone decomposition. -/
theorem moreau_cone_decomposition_unique {K : Set H} (hK_conv : Convex ℝ K) (hK_cone : IsCone K)
    {x p q : H} (hp : p ∈ K) (hq : q ∈ polarCone K) (hsum : x = p + q) (horth : inner ℝ p q = 0) :
    IsMetricProj K x p ∧ IsMetricProj (polarCone K) x q := by
  have hxp : x - p = q := by rw [hsum]; abel
  have hxq : x - q = p := by rw [hsum]; abel
  refine ⟨(isMetricProj_cone_iff hK_conv hK_cone hp).mpr ⟨hxp ▸ hq, by rw [hxp, real_inner_comm]; exact horth⟩, ?_⟩
  rw [isMetricProj_iff_variational (convex_polarCone K) hq]
  intro z hz
  rw [hxq, inner_sub_right, horth, sub_zero, real_inner_comm]
  exact hz p hp

/-! ### Part 2: Proper Closed Convex Functions, Fenchel Conjugate, and Proximal Operator -/

/-- A function `f : H → EReal` is proper, lower semicontinuous, and convex. -/
structure ProperClosedConvex (f : H → EReal) : Prop where
  ne_bot : ∀ y : H, f y ≠ ⊥
  exists_ne_top : ∃ y₀ : H, f y₀ ≠ ⊤
  convex_epi : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}
  closed_epi : IsClosed {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- Fenchel conjugate `f*(z) = ⨆ y : H, ⟪z, y⟫ - f y`. -/
noncomputable def fenchelConj (f : H → EReal) (z : H) : EReal :=
  ⨆ y : H, ((inner ℝ z y : ℝ) : EReal) - f y

/-- `p` is the proximal point of `x` with respect to `f` if `f p ≠ ⊥`, `f p ≠ ⊤`, and `p`
globally minimizes `y ↦ f y + (1 / 2) * ‖y - x‖²`. -/
def IsProx (f : H → EReal) (x p : H) : Prop :=
  f p ≠ ⊥ ∧ f p ≠ ⊤ ∧
  ∀ y : H, f p + (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) ≤
    f y + (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal)

omit [CompleteSpace H] in
/-- Convexity of `f` in real-valued form on points where `f` is finite. -/
private lemma convex_of_properClosedConvex {f : H → EReal} (hf : ProperClosedConvex f)
    {y₁ y₂ : H} {r₁ r₂ : ℝ} (h₁ : f y₁ ≤ (r₁ : EReal)) (h₂ : f y₂ ≤ (r₂ : EReal))
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • y₁ + b • y₂) ≤ ((a * r₁ + b * r₂ : ℝ) : EReal) := by
  have hmem := hf.convex_epi (x := (y₁, r₁)) (y := (y₂, r₂)) h₁ h₂ ha hb hab
  simpa using hmem

/-- Every proper closed convex function on `H` admits a continuous affine minorant. -/
private lemma exists_affine_minorant {f : H → EReal} (hf : ProperClosedConvex f) :
    ∃ (a : H) (b : ℝ), ∀ y : H, ((inner ℝ a y + b : ℝ) : EReal) ≤ f y := by
  obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
  set r₀ : ℝ := (f y₀).toReal
  have hr₀_eq : (r₀ : EReal) = f y₀ := EReal.coe_toReal hy₀ (hf.ne_bot y₀)
  let E : Set (WithLp 2 (H × ℝ)) := {p | f p.ofLp.1 ≤ (p.ofLp.2 : EReal)}
  have hE_closed : IsClosed E :=
    hf.closed_epi.preimage (WithLp.prod_continuous_ofLp 2 H ℝ)
  have hE_conv : Convex ℝ E := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    exact hf.convex_epi hp₁ hp₂ ha hb hab
  have hE_ne : E.Nonempty := ⟨WithLp.toLp 2 (y₀, r₀), by simp [E, hr₀_eq]⟩
  -- Project `z₀ = (y₀, r₀ - 1) ∉ E` onto `E` in the Hilbert space `WithLp 2 (H × ℝ)`.
  let z₀ : WithLp 2 (H × ℝ) := WithLp.toLp 2 (y₀, r₀ - 1)
  obtain ⟨p, hp, _⟩ := existsUnique_isMetricProj hE_closed hE_conv hE_ne z₀
  have hvar := (isMetricProj_iff_variational hE_conv hp.1).mp hp
  set v : WithLp 2 (H × ℝ) := z₀ - p
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hz₀E : z₀ ∈ E := by
      have : z₀ = p := sub_eq_zero.mp hv0
      rw [this]; exact hp.1
    have hle : (r₀ : EReal) ≤ ((r₀ - 1 : ℝ) : EReal) := by
      simpa [E, z₀, hr₀_eq] using hz₀E
    have hle' : r₀ ≤ r₀ - 1 := EReal.coe_le_coe_iff.mp hle
    linarith
  have hv_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
  -- Check `v.ofLp.2 ≤ 0` using `q = (p.ofLp.1, p.ofLp.2 + 1) ∈ E`.
  have hv2_nonpos : v.ofLp.2 ≤ 0 := by
    have hq : WithLp.toLp 2 (p.ofLp.1, p.ofLp.2 + 1) ∈ E := by
      have h1 : f p.ofLp.1 ≤ (p.ofLp.2 : EReal) := hp.1
      have h2 : (p.ofLp.2 : EReal) ≤ ((p.ofLp.2 + 1 : ℝ) : EReal) :=
        EReal.coe_le_coe_iff.mpr (by linarith)
      exact h1.trans h2
    have h := hvar _ hq
    have hinner : inner ℝ v (WithLp.toLp 2 (p.ofLp.1, p.ofLp.2 + 1) - p) = v.ofLp.2 := by
      rw [WithLp.prod_inner_apply]
      simp [v]
    rwa [hinner] at h
  -- Check `v.ofLp.2 < 0`: if `v.ofLp.2 = 0`, then at `q = (y₀, r₀) ∈ E`, `⟪v, q - p⟫ = ‖v‖² > 0`.
  have hv2_neg : v.ofLp.2 < 0 := by
    rcases lt_or_eq_of_le hv2_nonpos with hlt | heq
    · exact hlt
    · exfalso
      have hq : WithLp.toLp 2 (y₀, r₀) ∈ E := by simp [E, hr₀_eq]
      have h := hvar _ hq
      have hinner : inner ℝ v (WithLp.toLp 2 (y₀, r₀) - p) = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
        simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
          RCLike.inner_apply, conj_trivial]
        have hv1 : v.ofLp.1 = y₀ - p.ofLp.1 := rfl
        rw [← hv1, heq]
        ring
      rw [hinner] at h
      linarith
  set s : ℝ := -v.ofLp.2
  have hs_pos : 0 < s := by
    have : v.ofLp.2 < 0 := hv2_neg
    change 0 < -v.ofLp.2
    linarith
  refine ⟨s⁻¹ • v.ofLp.1, p.ofLp.2 - s⁻¹ * inner ℝ v.ofLp.1 p.ofLp.1, fun y => ?_⟩
  by_cases hy_top : f y = ⊤
  · rw [hy_top]; exact le_top
  · set t : ℝ := (f y).toReal
    have ht_eq : (t : EReal) = f y := EReal.coe_toReal hy_top (hf.ne_bot y)
    rw [← ht_eq, EReal.coe_le_coe_iff]
    have hq : WithLp.toLp 2 (y, t) ∈ E := by simp [E, ht_eq]
    have h := hvar _ hq
    rw [WithLp.prod_inner_apply] at h
    simp only [WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
      RCLike.inner_apply, conj_trivial] at h
    have hv2_eq : v.ofLp.2 = -s := by dsimp [s]; ring
    rw [inner_smul_left, RCLike.conj_to_real]
    have h1 : inner ℝ v.ofLp.1 (y - p.ofLp.1) - s * (t - p.ofLp.2) ≤ 0 := by
      have : (t - p.ofLp.2) * v.ofLp.2 = -s * (t - p.ofLp.2) := by rw [hv2_eq]; ring
      linarith
    rw [inner_sub_right] at h1
    have h3 := (div_le_iff₀ hs_pos).mpr
      (by linarith : inner ℝ v.ofLp.1 y - inner ℝ v.ofLp.1 p.ofLp.1 ≤ (t - p.ofLp.2) * s)
    rw [sub_div, div_eq_inv_mul, div_eq_inv_mul] at h3
    linarith

omit [CompleteSpace H] in
/-- **Subdifferential characterization of the proximal point**:
`IsProx f x p` holds iff `f p ≠ ⊥`, `f p ≠ ⊤`, and `∀ y, f p + ⟪x - p, y - p⟫ ≤ f y`. -/
theorem isProx_iff_subgrad {f : H → EReal} (hf : ProperClosedConvex f) (x p : H) :
    IsProx f x p ↔
      f p ≠ ⊥ ∧ f p ≠ ⊤ ∧
      ∀ y : H, f p + ((inner ℝ (x - p) (y - p) : ℝ) : EReal) ≤ f y := by
  constructor
  · rintro ⟨hp_bot, hp_top, hmin⟩
    refine ⟨hp_bot, hp_top, fun y => ?_⟩
    by_cases hy_top : f y = ⊤
    · rw [hy_top]; exact le_top
    · set rp : ℝ := (f p).toReal
      set ry : ℝ := (f y).toReal
      have hrp : (rp : EReal) = f p := EReal.coe_toReal hp_top hp_bot
      have hry : (ry : EReal) = f y := EReal.coe_toReal hy_top (hf.ne_bot y)
      rw [← hrp, ← hry, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hfor_t : ∀ t : ℝ, 0 < t → t ≤ 1 →
          inner ℝ (x - p) (y - p) ≤ (ry - rp) + (t / 2) * ‖y - p‖ ^ 2 := by
        intro t ht_pos ht_le1
        have hconv := convex_of_properClosedConvex hf (le_of_eq hrp.symm) (le_of_eq hry.symm)
          (by linarith : 0 ≤ 1 - t) ht_pos.le (by ring)
        have hmt := hmin ((1 - t) • p + t • y)
        have hcomb : ((rp + (1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) ≤
            ((((1 - t) * rp + t * ry) + (1 / 2 : ℝ) * ‖((1 - t) • p + t • y) - x‖ ^ 2 : ℝ) : EReal) := by
          rw [EReal.coe_add, EReal.coe_add, hrp]
          exact hmt.trans (add_le_add hconv le_rfl)
        have hreal := EReal.coe_le_coe_iff.mp hcomb
        have hdiff : ((1 - t) • p + t • y) - x = (p - x) + t • (y - p) := by
          simp only [sub_smul, one_smul, smul_sub]; abel
        rw [hdiff] at hreal
        have hexp : ‖(p - x) + t • (y - p)‖ ^ 2 =
            ‖p - x‖ ^ 2 + 2 * t * inner ℝ (p - x) (y - p) + t ^ 2 * ‖y - p‖ ^ 2 := by
          rw [norm_add_sq_real (p - x) (t • (y - p)), norm_smul,
            Real.norm_of_nonneg ht_pos.le, mul_pow, inner_smul_right]
          ring
        rw [hexp] at hreal
        have hneg : inner ℝ (p - x) (y - p) = -inner ℝ (x - p) (y - p) := by
          rw [← inner_neg_left]; congr 1; abel
        rw [hneg] at hreal
        have hmul : t * inner ℝ (x - p) (y - p) ≤ t * ((ry - rp) + (t / 2) * ‖y - p‖ ^ 2) := by
          linarith
        exact le_of_mul_le_mul_left hmul ht_pos
      by_contra hlt
      push Not at hlt
      set δ : ℝ := rp + inner ℝ (x - p) (y - p) - ry
      have hδ : 0 < δ := by dsimp [δ]; linarith
      set t : ℝ := min 1 (δ / (‖y - p‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
      have ht_le1 : t ≤ 1 := min_le_left _ _
      have ht_le : t ≤ δ / (‖y - p‖ ^ 2 + 1) := min_le_right _ _
      have hbd := hfor_t t ht_pos ht_le1
      have h1 : t * (‖y - p‖ ^ 2 + 1) ≤ δ := (le_div_iff₀ (by positivity)).mp ht_le
      nlinarith
  · rintro ⟨hp_bot, hp_top, hsub⟩
    refine ⟨hp_bot, hp_top, fun y => ?_⟩
    by_cases hy_top : f y = ⊤
    · rw [hy_top, EReal.top_add_coe]; exact le_top
    · set rp : ℝ := (f p).toReal
      set ry : ℝ := (f y).toReal
      have hrp : (rp : EReal) = f p := EReal.coe_toReal hp_top hp_bot
      have hry : (ry : EReal) = f y := EReal.coe_toReal hy_top (hf.ne_bot y)
      have h1 := hsub y
      rw [← hrp, ← hry, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
      rw [← hrp, ← hry, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hdiff : y - x = (p - x) + (y - p) := by abel
      have hexp : ‖(p - x) + (y - p)‖ ^ 2 =
          ‖p - x‖ ^ 2 + 2 * inner ℝ (p - x) (y - p) + ‖y - p‖ ^ 2 :=
        norm_add_sq_real (p - x) (y - p)
      rw [hdiff, hexp]
      have hneg : inner ℝ (p - x) (y - p) = -inner ℝ (x - p) (y - p) := by
        rw [← inner_neg_left]; congr 1; abel
      rw [hneg]
      nlinarith [sq_nonneg ‖y - p‖]

/-- **Existence and uniqueness of the proximal point (`prox_f x`)** in a real Hilbert space. -/
theorem existsUnique_prox {f : H → EReal} (hf : ProperClosedConvex f) (x : H) :
    ∃! p : H, IsProx f x p := by
  obtain ⟨a, b, hmin⟩ := exists_affine_minorant hf
  obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
  set C : ℝ := inner ℝ a x + b - (1 / 2 : ℝ) * ‖a‖ ^ 2
  have hg_ge : ∀ y : H, (C : EReal) ≤ f y + (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
    intro y
    have h1 := hmin y
    have h2 : (C : EReal) ≤ ((inner ℝ a y + b : ℝ) : EReal) +
        (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hsq : 0 ≤ ‖(y - x) + a‖ ^ 2 := sq_nonneg _
      have hexp : ‖(y - x) + a‖ ^ 2 = ‖y - x‖ ^ 2 + 2 * inner ℝ (y - x) a + ‖a‖ ^ 2 :=
        norm_add_sq_real (y - x) a
      rw [hexp] at hsq
      have hlin : inner ℝ a y - inner ℝ a x = inner ℝ (y - x) a := by
        rw [inner_sub_left, real_inner_comm a y, real_inner_comm a x]
      dsimp [C]
      linarith
    exact h2.trans (add_le_add h1 le_rfl)
  let S : Set ℝ := {t : ℝ | ∃ y : H, f y + (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) = (t : EReal)}
  have hS_ne : S.Nonempty := by
    refine ⟨(f y₀).toReal + (1 / 2 : ℝ) * ‖y₀ - x‖ ^ 2, y₀, ?_⟩
    rw [EReal.coe_add, EReal.coe_toReal hy₀ (hf.ne_bot y₀)]
  have hS_bdd : BddBelow S := by
    refine ⟨C, fun t ht => ?_⟩
    rcases ht with ⟨y, hy⟩
    have := hg_ge y
    rw [hy, EReal.coe_le_coe_iff] at this
    exact this
  set m : ℝ := sInf S
  have hm_le : ∀ y : H, (m : EReal) ≤ f y + (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
    intro y
    by_cases hy_top : f y = ⊤
    · rw [hy_top, EReal.top_add_coe]; exact le_top
    · set ty : ℝ := (f y).toReal + (1 / 2 : ℝ) * ‖y - x‖ ^ 2
      have hty : f y + (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) = (ty : EReal) := by
        dsimp [ty]; rw [EReal.coe_toReal hy_top (hf.ne_bot y)]
      rw [hty, EReal.coe_le_coe_iff]
      exact csInf_le hS_bdd ⟨y, hty⟩
  have hstrong : ∀ {y₁ y₂ : H} {t₁ t₂ : ℝ},
      f y₁ + (((1 / 2 : ℝ) * ‖y₁ - x‖ ^ 2 : ℝ) : EReal) = (t₁ : EReal) →
      f y₂ + (((1 / 2 : ℝ) * ‖y₂ - x‖ ^ 2 : ℝ) : EReal) = (t₂ : EReal) →
      (1 / 8 : ℝ) * ‖y₁ - y₂‖ ^ 2 ≤ (t₁ + t₂) / 2 - m := by
    intro y₁ y₂ t₁ t₂ ht₁ ht₂
    have hy₁_top : f y₁ ≠ ⊤ := by
      intro h; rw [h, EReal.top_add_coe] at ht₁; exact EReal.top_ne_coe _ ht₁
    have hy₂_top : f y₂ ≠ ⊤ := by
      intro h; rw [h, EReal.top_add_coe] at ht₂; exact EReal.top_ne_coe _ ht₂
    set r₁ : ℝ := (f y₁).toReal
    set r₂ : ℝ := (f y₂).toReal
    have hr₁ : (r₁ : EReal) = f y₁ := EReal.coe_toReal hy₁_top (hf.ne_bot y₁)
    have hr₂ : (r₂ : EReal) = f y₂ := EReal.coe_toReal hy₂_top (hf.ne_bot y₂)
    have ht₁_eq : t₁ = r₁ + (1 / 2 : ℝ) * ‖y₁ - x‖ ^ 2 := by
      rw [← hr₁, ← EReal.coe_add] at ht₁; exact (EReal.coe_eq_coe_iff.mp ht₁).symm
    have ht₂_eq : t₂ = r₂ + (1 / 2 : ℝ) * ‖y₂ - x‖ ^ 2 := by
      rw [← hr₂, ← EReal.coe_add] at ht₂; exact (EReal.coe_eq_coe_iff.mp ht₂).symm
    have hmid_conv := convex_of_properClosedConvex hf (le_of_eq hr₁.symm) (le_of_eq hr₂.symm)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    set ymid : H := (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂
    have hm_mid := hm_le ymid
    have hcomb : (m : EReal) ≤
        ((((1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂) + (1 / 2 : ℝ) * ‖ymid - x‖ ^ 2 : ℝ) : EReal) := by
      rw [EReal.coe_add]
      exact hm_mid.trans (add_le_add hmid_conv le_rfl)
    have hreal := EReal.coe_le_coe_iff.mp hcomb
    have hpara : ‖(y₁ - x) + (y₂ - x)‖ ^ 2 + ‖(y₁ - x) - (y₂ - x)‖ ^ 2 =
        2 * ‖y₁ - x‖ ^ 2 + 2 * ‖y₂ - x‖ ^ 2 := by
      have h1 := norm_add_sq_real (y₁ - x) (y₂ - x)
      have h2 := norm_sub_sq_real (y₁ - x) (y₂ - x)
      linarith
    have hymid_diff : ymid - x = (1 / 2 : ℝ) • ((y₁ - x) + (y₂ - x)) := by
      dsimp [ymid]; simp only [smul_add, smul_sub]; module
    have hsub_diff : (y₁ - x) - (y₂ - x) = y₁ - y₂ := by abel
    rw [hymid_diff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at hreal
    rw [hsub_diff] at hpara
    linarith
  have hex_seq : ∀ k : ℕ, ∃ y : H, ∃ t : ℝ,
      f y + (((1 / 2 : ℝ) * ‖y - x‖ ^ 2 : ℝ) : EReal) = (t : EReal) ∧
      t < m + ((k : ℝ) + 1)⁻¹ := by
    intro k
    have hlt : m < m + ((k : ℝ) + 1)⁻¹ := lt_add_of_pos_right m (by positivity)
    obtain ⟨t, ⟨y, hy⟩, ht⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
    exact ⟨y, t, hy, ht⟩
  choose u t hu_eq hu_lt using hex_seq
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2)
    refine ⟨N, fun j hj k hk => ?_⟩
    have hst := hstrong (hu_eq j) (hu_eq k)
    have hj_lt := hu_lt j
    have hk_lt := hu_lt k
    have hinv_j : ((j : ℝ) + 1)⁻¹ < ε ^ 2 / 8 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      have : 8 / ε ^ 2 = (ε ^ 2 / 8)⁻¹ := by field_simp
      linarith
    have hinv_k : ((k : ℝ) + 1)⁻¹ < ε ^ 2 / 8 := by
      rw [inv_lt_comm₀ (by positivity) (by positivity)]
      have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      have : 8 / ε ^ 2 = (ε ^ 2 / 8)⁻¹ := by field_simp
      linarith
    have hsq_lt : ‖u j - u k‖ ^ 2 < ε ^ 2 := by linarith
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (u j - u k)]
  obtain ⟨p, hp_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have ht_tend : Tendsto t atTop (nhds m) := by
    have htop_lim : Tendsto (fun k : ℕ => m + ((k : ℝ) + 1)⁻¹) atTop (nhds (m + 0)) :=
      tendsto_const_nhds.add
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    rw [add_zero] at htop_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop_lim
      (fun k => csInf_le hS_bdd ⟨u k, hu_eq k⟩) (fun k => (hu_lt k).le)
  have hnorm_tend : Tendsto (fun k => (1 / 2 : ℝ) * ‖u k - x‖ ^ 2) atTop
      (nhds ((1 / 2 : ℝ) * ‖p - x‖ ^ 2)) := by
    have h1 : Tendsto (fun k => u k - x) atTop (nhds (p - x)) := hp_tend.sub tendsto_const_nhds
    exact ((h1.norm.pow 2).const_mul (1 / 2 : ℝ))
  have hpair_tend : Tendsto (fun k => (u k, t k - (1 / 2 : ℝ) * ‖u k - x‖ ^ 2)) atTop
      (nhds (p, m - (1 / 2 : ℝ) * ‖p - x‖ ^ 2)) :=
    hp_tend.prodMk_nhds (ht_tend.sub hnorm_tend)
  have hpair_mem : ∀ k, (u k, t k - (1 / 2 : ℝ) * ‖u k - x‖ ^ 2) ∈
      {q : H × ℝ | f q.1 ≤ (q.2 : EReal)} := by
    intro k
    show f (u k) ≤ ((t k - (1 / 2 : ℝ) * ‖u k - x‖ ^ 2 : ℝ) : EReal)
    have htop : f (u k) ≠ ⊤ := by
      intro h; have := hu_eq k; rw [h, EReal.top_add_coe] at this; exact EReal.top_ne_coe _ this
    have heq := hu_eq k
    rw [← EReal.coe_toReal htop (hf.ne_bot (u k)), ← EReal.coe_add, EReal.coe_eq_coe_iff] at heq
    rw [← EReal.coe_toReal htop (hf.ne_bot (u k)), EReal.coe_le_coe_iff]
    linarith
  have hp_epi : f p ≤ ((m - (1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) :=
    hf.closed_epi.mem_of_tendsto hpair_tend (Eventually.of_forall hpair_mem)
  have hp_top : f p ≠ ⊤ := by
    intro h; rw [h] at hp_epi
    exact EReal.coe_ne_top _ (top_unique hp_epi)
  have hp_prox : IsProx f x p := by
    refine ⟨hf.ne_bot p, hp_top, fun y => ?_⟩
    have h1 : f p + (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) ≤ (m : EReal) := by
      calc f p + (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal)
          ≤ ((m - (1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) +
              (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) := add_le_add hp_epi le_rfl
        _ = (m : EReal) := by rw [← EReal.coe_add]; simp
    exact h1.trans (hm_le y)
  refine ⟨p, hp_prox, fun q hq => ?_⟩
  have hpeq : f p + (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) = (m : EReal) := by
    apply le_antisymm
    · calc f p + (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal)
          ≤ ((m - (1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) +
              (((1 / 2 : ℝ) * ‖p - x‖ ^ 2 : ℝ) : EReal) := add_le_add hp_epi le_rfl
        _ = (m : EReal) := by rw [← EReal.coe_add]; simp
    · exact hm_le p
  have hqeq : f q + (((1 / 2 : ℝ) * ‖q - x‖ ^ 2 : ℝ) : EReal) = (m : EReal) :=
    le_antisymm ((hq.2.2 p).trans (le_of_eq hpeq)) (hm_le q)
  have hst := hstrong hqeq hpeq
  have h0 : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- The proximal operator `prox f x`: the unique minimizer of `y ↦ f y + (1 / 2) * ‖y - x‖²`. -/
noncomputable def prox (f : H → EReal) (x : H) : H :=
  Classical.epsilon (IsProx f x)

lemma isProx_prox {f : H → EReal} (hf : ProperClosedConvex f) (x : H) :
    IsProx f x (prox f x) := by
  obtain ⟨p, hp, _⟩ := existsUnique_prox hf x
  exact Classical.epsilon_spec ⟨p, hp⟩

lemma eq_prox_of_isProx {f : H → EReal} (hf : ProperClosedConvex f) {x p : H}
    (hp : IsProx f x p) : p = prox f x := by
  obtain ⟨p₀, _, huniq⟩ := existsUnique_prox hf x
  exact (huniq p hp).trans (huniq (prox f x) (isProx_prox hf x)).symm

/-! ### Part 3: Moreau's Proximal Decomposition Theorem -/

/-- **Moreau's decomposition theorem (relation form)**:
for any proper closed convex `f : H → EReal` and any `x : H`, if `p = prox f x`, then
`q = x - p` is the unique proximal point of `x` with respect to the Fenchel conjugate
`fenchelConj f`, so `IsProx (fenchelConj f) x (x - prox f x)`. -/
theorem isProx_fenchelConj_sub_prox {f : H → EReal} (hf : ProperClosedConvex f) (x : H) :
    IsProx (fenchelConj f) x (x - prox f x) := by
  set p : H := prox f x
  set q : H := x - p
  have hp_sub := (isProx_iff_subgrad hf x p).mp (isProx_prox hf x)
  obtain ⟨hp_bot, hp_top, hsub⟩ := hp_sub
  set rp : ℝ := (f p).toReal
  have hrp : (rp : EReal) = f p := EReal.coe_toReal hp_top hp_bot
  have hfq : fenchelConj f q = ((inner ℝ q p - rp : ℝ) : EReal) := by
    apply le_antisymm
    · refine iSup_le fun y => ?_
      by_cases hy_top : f y = ⊤
      · rw [hy_top, EReal.sub_top]; exact bot_le
      · set ry : ℝ := (f y).toReal
        have hry : (ry : EReal) = f y := EReal.coe_toReal hy_top (hf.ne_bot y)
        have h1 := hsub y
        rw [← hrp, ← hry, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
        rw [← hry, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        rw [inner_sub_right] at h1
        linarith
    · refine le_iSup_of_le p ?_
      rw [← hrp, ← EReal.coe_sub]
  refine ⟨by rw [hfq]; exact EReal.coe_ne_bot _, by rw [hfq]; exact EReal.coe_ne_top _, fun w => ?_⟩
  have hfw_ge : ((inner ℝ w p - rp : ℝ) : EReal) ≤ fenchelConj f w := by
    refine le_iSup_of_le p ?_
    rw [← hrp, ← EReal.coe_sub]
  rw [hfq]
  have hstep : (((inner ℝ q p - rp) + (1 / 2 : ℝ) * ‖q - x‖ ^ 2 : ℝ) : EReal) ≤
      (((inner ℝ w p - rp) + (1 / 2 : ℝ) * ‖w - x‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hqx : q - x = -p := by dsimp [q]; abel
    have hwx : w - x = (w - q) - p := by dsimp [q]; abel
    have hexp : ‖(w - q) - p‖ ^ 2 = ‖w - q‖ ^ 2 - 2 * inner ℝ (w - q) p + ‖p‖ ^ 2 :=
      norm_sub_sq_real (w - q) p
    rw [hqx, norm_neg, hwx, hexp]
    have hlin : inner ℝ (w - q) p = inner ℝ w p - inner ℝ q p := inner_sub_left _ _ _
    rw [hlin]
    nlinarith [sq_nonneg ‖w - q‖]
  rw [← EReal.coe_add]
  exact hstep.trans (by rw [EReal.coe_add]; exact add_le_add hfw_ge le_rfl)

/-- Uniqueness of `prox (fenchelConj f) x`. -/
theorem existsUnique_prox_fenchelConj {f : H → EReal} (hf : ProperClosedConvex f) (x : H) :
    ∃! q : H, IsProx (fenchelConj f) x q := by
  refine ⟨x - prox f x, isProx_fenchelConj_sub_prox hf x, fun q hq => ?_⟩
  set p : H := prox f x
  set q₀ : H := x - p
  have hq₀ := isProx_fenchelConj_sub_prox hf x
  have hconv_conj : ∀ (w₁ w₂ : H) (r₁ r₂ : ℝ),
      fenchelConj f w₁ ≤ (r₁ : EReal) → fenchelConj f w₂ ≤ (r₂ : EReal) →
      fenchelConj f ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ≤
        (((1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂ : ℝ) : EReal) := by
    intro w₁ w₂ r₁ r₂ h₁ h₂
    refine iSup_le fun y => ?_
    by_cases hy_top : f y = ⊤
    · rw [hy_top, EReal.sub_top]; exact bot_le
    · set ry : ℝ := (f y).toReal
      have hry : (ry : EReal) = f y := EReal.coe_toReal hy_top (hf.ne_bot y)
      have h1_le : ((inner ℝ w₁ y - ry : ℝ) : EReal) ≤ fenchelConj f w₁ := by
        rw [EReal.coe_sub, hry]
        exact le_iSup (fun z => ((inner ℝ w₁ z : ℝ) : EReal) - f z) y
      have h2_le : ((inner ℝ w₂ y - ry : ℝ) : EReal) ≤ fenchelConj f w₂ := by
        rw [EReal.coe_sub, hry]
        exact le_iSup (fun z => ((inner ℝ w₂ z : ℝ) : EReal) - f z) y
      have h1y : inner ℝ w₁ y - ry ≤ r₁ := EReal.coe_le_coe_iff.mp (h1_le.trans h₁)
      have h2y : inner ℝ w₂ y - ry ≤ r₂ := EReal.coe_le_coe_iff.mp (h2_le.trans h₂)
      rw [← hry, ← EReal.coe_sub, EReal.coe_le_coe_iff, inner_add_left,
        inner_smul_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
      linarith
  set r₁ : ℝ := (fenchelConj f q).toReal
  set r₂ : ℝ := (fenchelConj f q₀).toReal
  have hr₁ : (r₁ : EReal) = fenchelConj f q := EReal.coe_toReal hq.2.1 hq.1
  have hr₂ : (r₂ : EReal) = fenchelConj f q₀ := EReal.coe_toReal hq₀.2.1 hq₀.1
  have hmid := hconv_conj q q₀ r₁ r₂ (le_of_eq hr₁.symm) (le_of_eq hr₂.symm)
  set qm : H := (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • q₀
  have h1 := hq.2.2 qm
  have h2 := hq₀.2.2 qm
  have h1' : ((r₁ + (1 / 2 : ℝ) * ‖q - x‖ ^ 2 : ℝ) : EReal) ≤
      ((((1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂) + (1 / 2 : ℝ) * ‖qm - x‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_add, hr₁]; exact h1.trans (by rw [EReal.coe_add]; exact add_le_add hmid le_rfl)
  have h2' : ((r₂ + (1 / 2 : ℝ) * ‖q₀ - x‖ ^ 2 : ℝ) : EReal) ≤
      ((((1 / 2 : ℝ) * r₁ + (1 / 2 : ℝ) * r₂) + (1 / 2 : ℝ) * ‖qm - x‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_add, hr₂]; exact h2.trans (by rw [EReal.coe_add]; exact add_le_add hmid le_rfl)
  rw [EReal.coe_le_coe_iff] at h1' h2'
  have hpara : ‖(q - x) + (q₀ - x)‖ ^ 2 + ‖(q - x) - (q₀ - x)‖ ^ 2 =
      2 * ‖q - x‖ ^ 2 + 2 * ‖q₀ - x‖ ^ 2 := by
    have ha := norm_add_sq_real (q - x) (q₀ - x)
    have hb := norm_sub_sq_real (q - x) (q₀ - x)
    linarith
  have hqm_diff : qm - x = (1 / 2 : ℝ) • ((q - x) + (q₀ - x)) := by
    dsimp [qm]; simp only [smul_add, smul_sub]; module
  have hsub_diff : (q - x) - (q₀ - x) = q - q₀ := by abel
  rw [hqm_diff, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at h1' h2'
  rw [hsub_diff] at hpara
  have h0 : ‖q - q₀‖ = 0 := by nlinarith [norm_nonneg (q - q₀)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Moreau's decomposition theorem (1965)**:
For any proper, lower semicontinuous, convex function `f : H → EReal` on a real Hilbert
space `H`, every `x : H` decomposes as `x = prox f x + prox (fenchelConj f) x`. -/
theorem moreau_decomposition {f : H → EReal} (hf : ProperClosedConvex f) (x : H) :
    x = prox f x + prox (fenchelConj f) x := by
  obtain ⟨q₀, hq₀, huniq⟩ := existsUnique_prox_fenchelConj hf x
  have h1 : prox (fenchelConj f) x = q₀ :=
    huniq (prox (fenchelConj f) x) (Classical.epsilon_spec ⟨q₀, hq₀⟩)
  have h2 : x - prox f x = q₀ :=
    huniq (x - prox f x) (isProx_fenchelConj_sub_prox hf x)
  rw [h1, ← h2]
  abel

end MoreauTheorem

end
