/-
Copyright (c) 2026 Xerj Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Basis.Flag
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Projectivization.Basic

import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Borel Fixed-Point Theorem and Lie-Kolchin Theorem

This file formalizes the Lie-Kolchin theorem and Borel fixed-point theorem over an
algebraically closed field `k`:
1. `commuting_exists_common_eigenvector`: Any commuting family of endomorphisms of a
   nonzero finite-dimensional `k`-vector space `V` has a common eigenvector.
2. `exists_common_eigenvector_of_derivedSeries` (Lie-Kolchin Theorem): Any solvable
   linear group `G ≤ GL(V)` whose derived series subgroups have no proper finite-index
   subgroups (the algebraic connectedness condition) has a common eigenvector in `V`.
3. `borel_fixed_point_proj` (Borel Fixed-Point Theorem on `ℙ(V)`): `G` fixes a point
   in `Projectivization k V`.
4. `lie_kolchin_complete_flag` (Borel Fixed-Point Theorem on `Fl(V)`): `G` stabilizes
   a complete flag `b.flag` in `V` for a basis `b : Basis (Fin (Module.finrank k V)) k V`.
-/

public section

noncomputable section

namespace BorelFixedPoint

universe v

section Commuting

/-- A commuting family of linear endomorphisms of a nonzero finite-dimensional vector space
over an algebraically closed field admits a common eigenvector. -/
theorem commuting_exists_common_eigenvector
    {k : Type*} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V]
    (S : Set (V →ₗ[k] V)) (hcomm : ∀ A ∈ S, ∀ B ∈ S, Commute A B) :
    ∃ v : V, v ≠ 0 ∧ ∀ A ∈ S, ∃ c : k, A v = c • v := by
  suffices h : ∀ n : ℕ, ∀ (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      [Nontrivial W], Module.finrank k W = n →
      ∀ T : Set (W →ₗ[k] W), (∀ A ∈ T, ∀ B ∈ T, Commute A B) →
      ∃ w : W, w ≠ 0 ∧ ∀ A ∈ T, ∃ c : k, A w = c • w from
    h (Module.finrank k V) V rfl S hcomm
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ _ _ hfin T hTcomm
    by_cases hscalar : ∀ A ∈ T, ∃ c : k, A = c • LinearMap.id
    · obtain ⟨w, hw⟩ := exists_ne (0 : W)
      refine ⟨w, hw, fun A hA => ?_⟩
      obtain ⟨c, rfl⟩ := hscalar A hA
      exact ⟨c, rfl⟩
    · push Not at hscalar
      obtain ⟨A, hA, hA_not⟩ := hscalar
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue A
      let E : Submodule k W := Module.End.eigenspace A μ
      have hE_ne_bot : E ≠ ⊥ := hμ
      have : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hE_ne_bot
      have hE_ne_top : E ≠ ⊤ := by
        intro htop
        apply hA_not μ
        ext x
        have hx : x ∈ E := htop ▸ Submodule.mem_top
        exact (Module.End.mem_eigenspace_iff.mp hx)
      have hE_lt : Module.finrank k E < n := by
        rw [← hfin]
        exact Submodule.finrank_lt hE_ne_top
      have hinv : ∀ B ∈ T, ∀ x ∈ E, B x ∈ E := by
        intro B hB x hx
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc A (B x) = (A * B) x := rfl
          _ = (B * A) x := by rw [(hTcomm A hA B hB).eq]
          _ = B (A x) := rfl
          _ = B (μ • x) := by rw [hx]
          _ = μ • B x := B.map_smul μ x
      let T' : Set (E →ₗ[k] E) :=
        {f : E →ₗ[k] E | ∃ B : W →ₗ[k] W, ∃ hB : B ∈ T,
          f = B.restrict (fun x hx => hinv B hB x hx)}
      have hT'comm : ∀ f ∈ T', ∀ g ∈ T', Commute f g := by
        rintro f ⟨B, hB, rfl⟩ g ⟨C, hC, rfl⟩
        ext ⟨x, hx⟩
        exact LinearMap.ext_iff.mp (hTcomm B hB C hC).eq x
      obtain ⟨⟨w, hwE⟩, hw0, hw_eig⟩ := ih (Module.finrank k E) hE_lt E rfl T' hT'comm
      refine ⟨w, fun h => hw0 (Subtype.ext h), fun B hB => ?_⟩
      obtain ⟨c, hc⟩ := hw_eig (B.restrict (fun x hx => hinv B hB x hx)) ⟨B, hB, rfl⟩
      exact ⟨c, congrArg Subtype.val hc⟩

end Commuting

section Helpers

/-- Linear independence of nonzero eigenvectors associated with pairwise distinct characters
`χᵢ : N →* kˣ`. -/
private lemma linearIndependent_of_distinct_characters
    {k V N : Type*} [Field k] [AddCommGroup V] [Module k V] [Group N]
    (act : N →* (V ≃ₗ[k] V))
    {ι : Type*} {χ : ι → N →* kˣ} (hχ_inj : Function.Injective χ)
    {w : ι → V} (hw_ne : ∀ i, w i ≠ 0)
    (hw_eig : ∀ i (n : N), act n (w i) = (χ i n : k) • w i) :
    LinearIndependent k w := by
  classical
  rw [linearIndependent_iff']
  intro s a ha i hi
  by_contra hai
  let T : Finset (Finset ι) := s.powerset.filter fun t =>
    t.Nonempty ∧ ∃ b : ι → k, (∀ j ∈ t, b j ≠ 0) ∧ ∑ j ∈ t, b j • w j = 0
  have hT_ne : T.Nonempty := by
    let t := s.filter (fun j => a j ≠ 0)
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
      ⟨i, Finset.mem_filter.mpr ⟨hi, hai⟩⟩, a, fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩⟩
    rw [← ha]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hj'
    simp only [Finset.mem_filter, not_and, not_not] at hj'
    rw [hj' hj, zero_smul]
  obtain ⟨t, ht_mem, ht_min⟩ := Finset.exists_min_image T Finset.card hT_ne
  obtain ⟨_, ht_ne, b, hb_ne, hb_sum⟩ := Finset.mem_filter.mp ht_mem
  have ht_sub : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht_mem).1
  by_cases ht1 : t.card = 1
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp ht1
    simp only [Finset.sum_singleton, smul_eq_zero] at hb_sum
    rcases hb_sum with hb0 | hw0
    · exact hb_ne j (Finset.mem_singleton_self j) hb0
    · exact hw_ne j hw0
  · have ht_gt : 1 < t.card :=
      lt_of_le_of_ne (Finset.card_pos.mpr ht_ne) (Ne.symm ht1)
    obtain ⟨i₀, hi₀, i₁, hi₁, hne⟩ := Finset.one_lt_card.mp ht_gt
    have hχ_ne : χ i₀ ≠ χ i₁ := fun h => hne (hχ_inj h)
    have hn : ∃ n : N, χ i₀ n ≠ χ i₁ n := by
      by_contra hall
      push Not at hall
      exact hχ_ne (MonoidHom.ext hall)
    obtain ⟨n, hn⟩ := hn
    let b' : ι → k := fun j => b j * ((χ j n : k) - (χ i₀ n : k))
    have hb'_sum : ∑ j ∈ t, b' j • w j = 0 := by
      have h1 : act n (∑ j ∈ t, b j • w j) - (χ i₀ n : k) • (∑ j ∈ t, b j • w j) = 0 := by
        rw [hb_sum, map_zero, smul_zero, sub_zero]
      rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at h1
      convert h1 using 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hw_eig j n, smul_smul, smul_smul, ← sub_smul]
      congr 1
      dsimp [b']
      ring
    let t' := (t.erase i₀).filter (fun j => b' j ≠ 0)
    have hi₁_mem : i₁ ∈ t' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne.symm, hi₁⟩, ?_⟩
      dsimp [b']
      refine mul_ne_zero (hb_ne i₁ hi₁) (sub_ne_zero.mpr ?_)
      exact fun heq => hn (Units.ext heq.symm)
    have ht'_sub : t' ⊆ t.erase i₀ := Finset.filter_subset _ _
    have ht'_mem : t' ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (ht'_sub.trans (Finset.erase_subset _ _ |>.trans ht_sub)),
        ⟨i₁, hi₁_mem⟩, b', fun j hj => (Finset.mem_filter.mp hj).2, ?_⟩
      rw [← hb'_sum]
      apply Finset.sum_subset (ht'_sub.trans (Finset.erase_subset _ _))
      intro j hj hj'
      by_cases hji₀ : j = i₀
      · subst hji₀; simp [b']
      · simp only [t', Finset.mem_filter, Finset.mem_erase, not_and, not_not] at hj'
        rw [hj' ⟨hji₀, hj⟩, zero_smul]
    have hcard_lt : t'.card < t.card :=
      (Finset.card_le_card ht'_sub).trans_lt (Finset.card_erase_lt_of_mem hi₀)
    exact (ht_min t' ht'_mem).not_gt hcard_lt

private lemma derivedSeries_map_subtype {G : Type*} [Group G] (k : ℕ) :
    (Subgroup.derivedSeries (Subgroup.derivedSeries G 1) k).map
      (Subgroup.derivedSeries G 1).subtype = Subgroup.derivedSeries G (k + 1) := by
  induction k with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.map_top, Subgroup.subtype_range]
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ (Subgroup.derivedSeries G 1) k,
      Subgroup.map_commutator, ih, ← Subgroup.derivedSeries_succ G (k + 1)]

/-- Inductive step of Lie-Kolchin: given `N ≤ G` normal in `G` containing `[G, G]`,
if `N` has a common eigenvector `v₀ ≠ 0` and `G` has no proper finite-index subgroups,
then `G` has a common eigenvector in `V`. -/
private lemma exists_common_eigenvector_step
    {k : Type*} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (G N : Subgroup (V ≃ₗ[k] V))
    (hG_conn : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤)
    (hN_norm : ∀ (g : G) (n : N), (g : V ≃ₗ[k] V)⁻¹ * (n : V ≃ₗ[k] V) * (g : V ≃ₗ[k] V) ∈ N)
    (hcomm_mem : ∀ g h : G, (g : V ≃ₗ[k] V) * (h : V ≃ₗ[k] V) *
        (g : V ≃ₗ[k] V)⁻¹ * (h : V ≃ₗ[k] V)⁻¹ ∈ N)
    {v₀ : V} (hv₀ : v₀ ≠ 0) (χ : N →* kˣ)
    (hχ_spec : ∀ n : N, (n : V ≃ₗ[k] V) v₀ = (χ n : k) • v₀) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : k, g v = c • v := by
  let W : Submodule k V :=
    { carrier := {w : V | ∀ n : N, (n : V ≃ₗ[k] V) w = (χ n : k) • w}
      add_mem' := fun hx hy n => by simp [map_add, hx n, hy n, smul_add]
      zero_mem' := fun n => by simp
      smul_mem' := fun c x hx n => by simp [map_smul, hx n, smul_comm c] }
  have hv₀_mem : v₀ ∈ W := hχ_spec
  have hW_nontriv : Nontrivial W := ⟨⟨⟨v₀, hv₀_mem⟩, 0, fun h => hv₀ (congrArg Subtype.val h)⟩⟩
  let conjN : G → N → N := fun g n =>
    ⟨(g : V ≃ₗ[k] V)⁻¹ * n.1 * (g : V ≃ₗ[k] V), hN_norm g n⟩
  let conjChar : G → N →* kˣ := fun g =>
    { toFun := fun n => χ (conjN g n)
      map_one' := by
        rw [← map_one χ]
        congr 1; ext; simp [conjN]
      map_mul' := fun a b => by
        rw [← map_mul χ]
        congr 1; ext; simp [conjN, mul_assoc] }
  have hconj_apply : ∀ g n, conjChar g n = χ (conjN g n) := fun _ _ => rfl
  let actN : N →* (V ≃ₗ[k] V) := N.subtype
  have hconj_eig : ∀ g : G, ∀ n : N,
      actN n ((g : V ≃ₗ[k] V) v₀) = (conjChar g n : k) • ((g : V ≃ₗ[k] V) v₀) := by
    intro g n
    change (n : V ≃ₗ[k] V) ((g : V ≃ₗ[k] V) v₀) = _
    have h1 : (n : V ≃ₗ[k] V) ((g : V ≃ₗ[k] V) v₀) =
        (g : V ≃ₗ[k] V) (((g : V ≃ₗ[k] V)⁻¹ * (n : V ≃ₗ[k] V) * (g : V ≃ₗ[k] V)) v₀) := by
      simp [mul_assoc]
    rw [h1, hχ_spec (conjN g n), map_smul]
    rfl
  have h_orbit_finite : (Set.range conjChar).Finite := by
    by_contra hinf
    have hlin := linearIndependent_of_distinct_characters actN
      (ι := Set.range conjChar) Subtype.val_injective
      (w := fun c : Set.range conjChar => (c.2.choose : V ≃ₗ[k] V) v₀)
      (fun c => fun h0 => hv₀ ((c.2.choose : V ≃ₗ[k] V).injective (by simpa using h0)))
      (fun c n => by
        have hc := c.2.choose_spec
        have h := hconj_eig c.2.choose n
        rwa [hc] at h)
    have hinf' : Infinite (Set.range conjChar) := Set.infinite_coe_iff.mpr hinf
    let emb : Fin (Module.finrank k V + 1) ↪ Set.range conjChar :=
      ⟨fun j => @Infinite.natEmbedding (Set.range conjChar) hinf' j.1, fun a b hab =>
        Fin.ext ((@Infinite.natEmbedding (Set.range conjChar) hinf').injective hab)⟩
    have hlin' := hlin.comp emb emb.injective
    have hcard := hlin'.fintype_card_le_finrank
    simp only [Fintype.card_fin] at hcard
    omega
  let Stab : Subgroup G :=
    { carrier := {g : G | conjChar g = χ}
      one_mem' := MonoidHom.ext fun n => by
        rw [hconj_apply]
        congr 1
      mul_mem' := fun {a b} ha hb => MonoidHom.ext fun n => by
        have ha' := DFunLike.congr_fun ha n
        have hb' := DFunLike.congr_fun hb (conjN a n)
        rw [hconj_apply] at ha' hb' ⊢
        have heq : conjN (a * b) n = conjN b (conjN a n) := by
          ext; simp [conjN, mul_assoc]
        rw [heq]
        exact hb'.trans ha'
      inv_mem' := fun {a} ha => MonoidHom.ext fun n => by
        have ha' := DFunLike.congr_fun ha (conjN a⁻¹ n)
        rw [hconj_apply] at ha' ⊢
        have hsimp : conjN a (conjN a⁻¹ n) = n := by
          ext; simp [conjN, mul_assoc]
        rw [hsimp] at ha'
        exact ha'.symm }
  have hconj_eq_iff : ∀ g₁ g₂ : G, conjChar g₁ = conjChar g₂ ↔ g₁⁻¹ * g₂ ∈ Stab := by
    intro g₁ g₂
    constructor
    · intro h
      refine MonoidHom.ext fun n => ?_
      have h1 := DFunLike.congr_fun h (conjN g₁⁻¹ n)
      rw [hconj_apply, hconj_apply] at h1
      change conjChar (g₁⁻¹ * g₂) n = χ n
      rw [hconj_apply]
      have hL : conjN g₁ (conjN g₁⁻¹ n) = n := by ext; simp [conjN, mul_assoc]
      have hR : conjN g₂ (conjN g₁⁻¹ n) = conjN (g₁⁻¹ * g₂) n := by
        ext; simp [conjN, mul_assoc]
      rw [hL, hR] at h1
      exact h1.symm
    · intro h
      refine MonoidHom.ext fun n => ?_
      have h1 := DFunLike.congr_fun h (conjN g₁ n)
      change conjChar (g₁⁻¹ * g₂) (conjN g₁ n) = χ (conjN g₁ n) at h1
      rw [hconj_apply] at h1
      rw [hconj_apply, hconj_apply]
      have hL : conjN (g₁⁻¹ * g₂) (conjN g₁ n) = conjN g₂ n := by
        ext; simp [conjN, mul_assoc]
      rw [hL] at h1
      exact h1.symm
  have hStab_fin : Stab.FiniteIndex := by
    have hfin_set : Finite (Set.range conjChar) := h_orbit_finite.to_subtype
    let f : G ⧸ Stab → Set.range conjChar :=
      Quotient.lift (fun g => ⟨conjChar g, g, rfl⟩) fun g₁ g₂ hrel => by
        apply Subtype.ext
        change QuotientGroup.leftRel Stab g₁ g₂ at hrel
        rw [QuotientGroup.leftRel_apply] at hrel
        exact (hconj_eq_iff g₁ g₂).mpr hrel
    have hf_inj : Function.Injective f := by
      intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn with | h g₁ =>
      induction q₂ using Quotient.inductionOn with | h g₂ =>
      apply Quotient.sound
      change QuotientGroup.leftRel Stab g₁ g₂
      rw [QuotientGroup.leftRel_apply]
      exact (hconj_eq_iff g₁ g₂).mp (congrArg Subtype.val hq)
    have hfin_quot : Finite (G ⧸ Stab) := @Finite.of_injective _ _ hfin_set f hf_inj
    exact @Subgroup.finiteIndex_of_finite_quotient _ _ Stab hfin_quot
  have hStab_top : Stab = ⊤ := hG_conn Stab hStab_fin
  have hconj_eq : ∀ g : G, conjChar g = χ := fun g => by
    have hg : g ∈ Stab := hStab_top ▸ Subgroup.mem_top g
    exact hg
  have hW_inv : ∀ g : G, ∀ w ∈ W, (g : V ≃ₗ[k] V) w ∈ W := by
    intro g w hw n
    have h1 : (n : V ≃ₗ[k] V) ((g : V ≃ₗ[k] V) w) =
        (g : V ≃ₗ[k] V) (((g : V ≃ₗ[k] V)⁻¹ * (n : V ≃ₗ[k] V) * (g : V ≃ₗ[k] V)) w) := by
      simp [mul_assoc]
    rw [h1, hw ⟨_, hN_norm g n⟩, map_smul]
    have hcg := DFunLike.congr_fun (hconj_eq g) n
    rw [hconj_apply] at hcg
    exact congrArg (fun u : kˣ => (u : k) • (g : V ≃ₗ[k] V) w) hcg
  have hcomm_triv : ∀ g h : G, ∀ w ∈ W,
      ((g : V ≃ₗ[k] V) * (h : V ≃ₗ[k] V) * (g : V ≃ₗ[k] V)⁻¹ * (h : V ≃ₗ[k] V)⁻¹) w = w := by
    intro g h w hw
    let ψ : G →* kˣ :=
      { toFun := fun x => χ ⟨x.1 * h.1 * x.1⁻¹ * h.1⁻¹, hcomm_mem x h⟩
        map_one' := by
          rw [← map_one χ]
          congr 1; ext; simp
        map_mul' := fun x₁ x₂ => by
          have hconj1 := DFunLike.congr_fun (hconj_eq x₁⁻¹)
            ⟨x₂.1 * h.1 * x₂.1⁻¹ * h.1⁻¹, hcomm_mem x₂ h⟩
          rw [hconj_apply] at hconj1
          have hprod : (⟨(x₁ * x₂ : G).1 * h.1 * (x₁ * x₂ : G).1⁻¹ * h.1⁻¹,
              hcomm_mem (x₁ * x₂) h⟩ : N) =
              conjN x₁⁻¹ ⟨x₂.1 * h.1 * x₂.1⁻¹ * h.1⁻¹, hcomm_mem x₂ h⟩ *
              ⟨x₁.1 * h.1 * x₁.1⁻¹ * h.1⁻¹, hcomm_mem x₁ h⟩ := by
            apply Subtype.ext
            change ((x₁ * x₂ : G).1 * h.1 * (x₁ * x₂ : G).1⁻¹ * h.1⁻¹) =
              ((x₁⁻¹ : G).1⁻¹ * (x₂.1 * h.1 * x₂.1⁻¹ * h.1⁻¹) * (x₁⁻¹ : G).1) *
                (x₁.1 * h.1 * x₁.1⁻¹ * h.1⁻¹)
            simp [mul_assoc]
          change χ ⟨_, hcomm_mem (x₁ * x₂) h⟩ = _
          rw [hprod, map_mul χ, hconj1, mul_comm] }
    have hdet_pow : ∀ x : G, (ψ x) ^ Module.finrank k W = 1 := by
      intro x
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      let res : G →* (W ≃ₗ[k] W) :=
        { toFun := fun y => LinearEquiv.ofBijective
            ((y : V ≃ₗ[k] V).toLinearMap.restrict (fun u hu => hW_inv y u hu))
            ⟨fun ⟨a, _⟩ ⟨b, _⟩ hab => Subtype.ext (y.1.injective (congrArg Subtype.val hab)),
             fun ⟨b, hb⟩ => ⟨⟨y.1⁻¹ b, hW_inv y⁻¹ b hb⟩, Subtype.ext (by simp)⟩⟩
          map_one' := by ext ⟨u, _⟩; rfl
          map_mul' := fun y z => by ext ⟨u, _⟩; rfl }
      have hres_comm : ((res x * res h * (res x)⁻¹ * (res h)⁻¹ : W ≃ₗ[k] W) : W →ₗ[k] W) =
          (ψ x : k) • (LinearMap.id : W →ₗ[k] W) := by
        ext ⟨u, hu⟩
        simp only [LinearEquiv.coe_toLinearMap, mul_apply_eq_comp]
        have h_inv : ∀ (y : G) (z : W), ((res y)⁻¹ : W ≃ₗ[k] W) z = res y⁻¹ z := fun y z => by
          rw [← map_inv res]
        rw [h_inv, h_inv]
        change (x : V ≃ₗ[k] V) ((h : V ≃ₗ[k] V) ((x⁻¹ : G).1 ((h⁻¹ : G).1 u))) = (ψ x : k) • u
        have h2 : (x : V ≃ₗ[k] V) ((h : V ≃ₗ[k] V) ((x⁻¹ : G).1 ((h⁻¹ : G).1 u))) =
            ((x : V ≃ₗ[k] V) * (h : V ≃ₗ[k] V) * (x : V ≃ₗ[k] V)⁻¹ * (h : V ≃ₗ[k] V)⁻¹) u := rfl
        rw [h2]
        exact hu ⟨_, hcomm_mem x h⟩
      have hdet1 : LinearMap.det ((res x * res h * (res x)⁻¹ * (res h)⁻¹ : W ≃ₗ[k] W) :
          W →ₗ[k] W) = 1 := by
        have hmul_coe : ∀ a b : W ≃ₗ[k] W, ((a * b : W ≃ₗ[k] W) : W →ₗ[k] W) =
            (a : W →ₗ[k] W) * (b : W →ₗ[k] W) := fun _ _ => rfl
        have hinv_det : ∀ a : W ≃ₗ[k] W,
            LinearMap.det (a : W →ₗ[k] W) * LinearMap.det ((a⁻¹ : W ≃ₗ[k] W) : W →ₗ[k] W) = 1 := by
          intro a
          rw [← map_mul LinearMap.det, ← hmul_coe, mul_inv_cancel]
          exact map_one LinearMap.det
        rw [hmul_coe, hmul_coe, hmul_coe, map_mul, map_mul, map_mul]
        calc LinearMap.det (res x : W →ₗ[k] W) * LinearMap.det (res h : W →ₗ[k] W) *
              LinearMap.det (((res x)⁻¹ : W ≃ₗ[k] W) : W →ₗ[k] W) *
              LinearMap.det (((res h)⁻¹ : W ≃ₗ[k] W) : W →ₗ[k] W)
            = (LinearMap.det (res x : W →ₗ[k] W) *
                LinearMap.det (((res x)⁻¹ : W ≃ₗ[k] W) : W →ₗ[k] W)) *
              (LinearMap.det (res h : W →ₗ[k] W) *
                LinearMap.det (((res h)⁻¹ : W ≃ₗ[k] W) : W →ₗ[k] W)) := by ring
          _ = 1 * 1 := by rw [hinv_det (res x), hinv_det (res h)]
          _ = 1 := one_mul 1
      have hdet2 : LinearMap.det ((ψ x : k) • (LinearMap.id : W →ₗ[k] W)) =
          (ψ x : k) ^ Module.finrank k W := by
        rw [LinearMap.det_smul, show (LinearMap.id : W →ₗ[k] W) = 1 from rfl,
          map_one LinearMap.det, mul_one]
      rw [← hres_comm, hdet1] at hdet2
      exact hdet2.symm
    let d := Module.finrank k W
    have hd_pos : 0 < d := by
      have : Nontrivial W := hW_nontriv
      exact Module.finrank_pos
    have hroots_fin : {u : kˣ | u ^ d = 1}.Finite := by
      classical
      let p : Polynomial k := Polynomial.X ^ d - 1
      have hp0 : p ≠ 0 := by
        intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        dsimp [p] at hdeg
        rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C] at hdeg
        omega
      have hsub : (fun u : kˣ => (u : k)) '' {u : kˣ | u ^ d = 1} ⊆ p.roots.toFinset := by
        rintro _ ⟨u, hu, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hp0,
          Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        have : ((u ^ d : kˣ) : k) = 1 := by rw [hu, Units.val_one]
        simpa using sub_eq_zero.mpr this
      exact (p.roots.toFinset.finite_toSet.subset hsub).of_finite_image
        (Units.val_injective.injOn)
    have hker_fin : ψ.ker.FiniteIndex := by
      have hfin_roots : Finite {u : kˣ | u ^ d = 1} := hroots_fin.to_subtype
      let ι : G ⧸ ψ.ker → {u : kˣ | u ^ d = 1} :=
        fun q => ⟨QuotientGroup.kerLift ψ q, by
          induction q using Quotient.inductionOn with | h x =>
          exact hdet_pow x⟩
      have hι_inj : Function.Injective ι := by
        intro q₁ q₂ hq
        exact QuotientGroup.kerLift_injective ψ (congrArg Subtype.val hq)
      have hfin_quot : Finite (G ⧸ ψ.ker) := @Finite.of_injective _ _ hfin_roots ι hι_inj
      exact @Subgroup.finiteIndex_of_finite_quotient _ _ ψ.ker hfin_quot
    have hker_top : ψ.ker = ⊤ := hG_conn ψ.ker hker_fin
    have hg_ker : g ∈ ψ.ker := hker_top ▸ Subgroup.mem_top g
    rw [MonoidHom.mem_ker] at hg_ker
    rw [hw ⟨_, hcomm_mem g h⟩]
    change (ψ g : k) • w = w
    rw [hg_ker, Units.val_one, one_smul]
  let resW : G → (W →ₗ[k] W) := fun g =>
    (g : V ≃ₗ[k] V).toLinearMap.restrict (fun u hu => hW_inv g u hu)
  have hcommW : ∀ A ∈ Set.range resW, ∀ B ∈ Set.range resW, Commute A B := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    ext ⟨u, hu⟩
    have htriv := hcomm_triv g h ((h : V ≃ₗ[k] V) ((g : V ≃ₗ[k] V) u))
      (hW_inv h _ (hW_inv g u hu))
    change (g : V ≃ₗ[k] V) ((h : V ≃ₗ[k] V) u) = (h : V ≃ₗ[k] V) ((g : V ≃ₗ[k] V) u)
    simpa [mul_assoc] using htriv
  obtain ⟨⟨v, hvW⟩, hv0, hv_eig⟩ := commuting_exists_common_eigenvector (Set.range resW) hcommW
  refine ⟨v, fun h => hv0 (Subtype.ext h), fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := hv_eig (resW ⟨g, hg⟩) ⟨⟨g, hg⟩, rfl⟩
  exact ⟨c, congrArg Subtype.val hc⟩

end Helpers

section LieKolchin

/-- **Lie-Kolchin Theorem**:
Let `k` be an algebraically closed field, `V` a nonzero finite-dimensional `k`-vector space,
and `G ≤ GL(V)` a solvable linear group (`Subgroup.derivedSeries G m = ⊥`) such that every term
in the derived series has no proper finite-index subgroups (algebraic connectedness).
Then `G` admits a common eigenvector in `V`. -/
theorem exists_common_eigenvector_of_derivedSeries
    {k : Type*} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V]
    (m : ℕ) (G : Subgroup (V ≃ₗ[k] V))
    (hsolv : Subgroup.derivedSeries G m = ⊥)
    (hconn : ∀ i : ℕ, ∀ H : Subgroup (Subgroup.derivedSeries G i), H.FiniteIndex → H = ⊤) :
    ∃ v : V, v ≠ 0 ∧ ∀ g ∈ G, ∃ c : k, g v = c • v := by
  induction m generalizing G with
  | zero =>
    rw [Subgroup.derivedSeries_zero] at hsolv
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    refine ⟨v, hv, fun g hg => ⟨1, ?_⟩⟩
    have hg1 : (⟨g, hg⟩ : G) = 1 := by
      have : (⟨g, hg⟩ : G) ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
      rw [hsolv, Subgroup.mem_bot] at this
      exact this
    have hg' : g = 1 := congrArg Subtype.val hg1
    simp [hg']
  | succ m ih =>
    let N : Subgroup (V ≃ₗ[k] V) := (Subgroup.derivedSeries G 1).map G.subtype
    let eN : N ≃* Subgroup.derivedSeries G 1 :=
      (Subgroup.equivMapOfInjective (Subgroup.derivedSeries G 1) G.subtype
        G.subtype_injective).symm
    have hN_solv : Subgroup.derivedSeries N m = ⊥ := by
      have h1 : Subgroup.derivedSeries (Subgroup.derivedSeries G 1) m = ⊥ := by
        have hmap := derivedSeries_map_subtype (G := G) m
        rw [hsolv] at hmap
        exact (Subgroup.map_eq_bot_iff_of_injective _
          (Subgroup.derivedSeries G 1).subtype_injective).mp hmap
      have h2 := Subgroup.map_derivedSeries_le_derivedSeries
        (eN : N →* Subgroup.derivedSeries G 1) m
      rw [h1, le_bot_iff] at h2
      exact (Subgroup.map_eq_bot_iff_of_injective _ eN.injective).mp h2
    have hN_conn : ∀ i : ℕ, ∀ H : Subgroup (Subgroup.derivedSeries N i), H.FiniteIndex → H = ⊤ := by
      intro i H hH
      let φ : N →* G := (Subgroup.derivedSeries G 1).subtype.comp eN.toMonoidHom
      have hφ_inj : Function.Injective φ :=
        (Subgroup.derivedSeries G 1).subtype_injective.comp eN.injective
      have h_eq : (Subgroup.derivedSeries N i).map φ = Subgroup.derivedSeries G (i + 1) := by
        change Subgroup.map ((Subgroup.derivedSeries G 1).subtype.comp eN.toMonoidHom)
          (Subgroup.derivedSeries N i) = Subgroup.derivedSeries G (i + 1)
        rw [← Subgroup.map_map, Subgroup.map_derivedSeries_eq eN.surjective i,
          derivedSeries_map_subtype i]
      let eᵢ : Subgroup.derivedSeries N i ≃* Subgroup.derivedSeries G (i + 1) :=
        ((Subgroup.derivedSeries N i).equivMapOfInjective φ hφ_inj).trans
          (MulEquiv.subgroupCongr h_eq)
      have hH' : (H.map (eᵢ : Subgroup.derivedSeries N i →* Subgroup.derivedSeries G (i + 1))).FiniteIndex :=
        ⟨by rw [Subgroup.index_map_equiv]; exact hH.index_ne_zero⟩
      have htop := hconn (i + 1) _ hH'
      rw [← Subgroup.comap_map_eq_self_of_injective
        (show Function.Injective (eᵢ : Subgroup.derivedSeries N i →* Subgroup.derivedSeries G (i + 1))
          from eᵢ.injective) H, htop, Subgroup.comap_top]
    obtain ⟨v₀, hv₀, hv₀_eig⟩ := ih N hN_solv hN_conn
    have hchar_ex : ∀ n : N, ∃ c : kˣ, (n : V ≃ₗ[k] V) v₀ = (c : k) • v₀ := by
      intro n
      obtain ⟨c, hc⟩ := hv₀_eig n.1 n.2
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, zero_smul] at hc
        exact hv₀ (n.1.injective (by simpa using hc))
      exact ⟨Units.mk0 c hc0, hc⟩
    let χ : N →* kˣ :=
      { toFun := fun n => (hchar_ex n).choose
        map_one' := by
          apply Units.ext
          have h := (hchar_ex 1).choose_spec
          change (1 : V ≃ₗ[k] V) v₀ = _ at h
          rw [FunLike.coe_one_eq_id, id_eq] at h
          exact smul_left_injective k hv₀ (h.symm.trans (one_smul k v₀).symm)
        map_mul' := fun a b => by
          apply Units.ext
          have ha := (hchar_ex a).choose_spec
          have hb := (hchar_ex b).choose_spec
          have hab := (hchar_ex (a * b)).choose_spec
          have hmul : ((a * b : N) : V ≃ₗ[k] V) v₀ =
              (((hchar_ex a).choose * (hchar_ex b).choose : kˣ) : k) • v₀ := by
            calc ((a * b : N) : V ≃ₗ[k] V) v₀
                = (a : V ≃ₗ[k] V) ((b : V ≃ₗ[k] V) v₀) := rfl
              _ = (a : V ≃ₗ[k] V) (((hchar_ex b).choose : k) • v₀) := congrArg _ hb
              _ = ((hchar_ex b).choose : k) • ((a : V ≃ₗ[k] V) v₀) := map_smul _ _ _
              _ = ((hchar_ex b).choose : k) • (((hchar_ex a).choose : k) • v₀) := congrArg _ ha
              _ = (((hchar_ex a).choose * (hchar_ex b).choose : kˣ) : k) • v₀ := by
                rw [smul_smul, mul_comm, Units.val_mul]
          exact smul_left_injective k hv₀ (hab.symm.trans hmul) }
    have hN_norm : ∀ (g : G) (n : N), (g : V ≃ₗ[k] V)⁻¹ * (n : V ≃ₗ[k] V) * (g : V ≃ₗ[k] V) ∈ N := by
      intro g n
      obtain ⟨n', hn', hn'_eq⟩ := n.2
      have hmem : g⁻¹ * n' * g ∈ Subgroup.derivedSeries G 1 :=
        (Subgroup.derivedSeries_normal G 1).conj_mem' n' hn' g
      refine ⟨g⁻¹ * n' * g, hmem, ?_⟩
      change (g⁻¹ * n' * g : G).1 = _
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      rw [show (n' : V ≃ₗ[k] V) = n.1 from hn'_eq]
    have hcomm_mem : ∀ g h : G, (g : V ≃ₗ[k] V) * (h : V ≃ₗ[k] V) *
        (g : V ≃ₗ[k] V)⁻¹ * (h : V ≃ₗ[k] V)⁻¹ ∈ N := by
      intro g h
      have hmem : g * h * g⁻¹ * h⁻¹ ∈ Subgroup.derivedSeries G 1 := by
        rw [Subgroup.derivedSeries_one]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
      exact ⟨g * h * g⁻¹ * h⁻¹, hmem, by rfl⟩
    have hG_conn : ∀ H : Subgroup G, H.FiniteIndex → H = ⊤ := by
      intro H hH
      let e0 : G ≃* Subgroup.derivedSeries G 0 :=
        Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr (Subgroup.derivedSeries_zero G).symm)
      have hH' : (H.map (e0 : G →* Subgroup.derivedSeries G 0)).FiniteIndex :=
        ⟨by rw [Subgroup.index_map_equiv]; exact hH.index_ne_zero⟩
      have htop := hconn 0 _ hH'
      rw [← Subgroup.comap_map_eq_self_of_injective
        (show Function.Injective (e0 : G →* Subgroup.derivedSeries G 0) from e0.injective) H,
        htop, Subgroup.comap_top]
    exact exists_common_eigenvector_step G N hG_conn hN_norm hcomm_mem hv₀ χ
      (fun n => (hchar_ex n).choose_spec)

/-- **Borel Fixed-Point Theorem on Projective Space `ℙ(V)`**:
Under the hypotheses of `exists_common_eigenvector_of_derivedSeries`, `G` fixes a point
in `Projectivization k V`. -/
theorem borel_fixed_point_proj
    {k : Type*} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] [Nontrivial V]
    (m : ℕ) (G : Subgroup (V ≃ₗ[k] V))
    (hsolv : Subgroup.derivedSeries G m = ⊥)
    (hconn : ∀ i : ℕ, ∀ H : Subgroup (Subgroup.derivedSeries G i), H.FiniteIndex → H = ⊤) :
    ∃ p : Projectivization k V, ∀ g ∈ G,
      Projectivization.map (g : V →ₗ[k] V) g.injective p = p := by
  obtain ⟨v, hv, heig⟩ := exists_common_eigenvector_of_derivedSeries m G hsolv hconn
  refine ⟨Projectivization.mk k v hv, fun g hg => ?_⟩
  obtain ⟨c, hc⟩ := heig g hg
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hc
    exact hv (g.injective (by simpa using hc))
  rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
  exact ⟨Units.mk0 c hc0, hc.symm⟩

/-- **Lie-Kolchin Complete Flag Theorem (Borel Fixed-Point Theorem on `Fl(V)`)**:
Under the hypotheses of `exists_common_eigenvector_of_derivedSeries`, `G` stabilizes a
complete flag `b.flag` in `V` for some basis `b : Basis (Fin (Module.finrank k V)) k V`. -/
theorem lie_kolchin_complete_flag
    {k : Type*} {V : Type v} [Field k] [IsAlgClosed k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V]
    (m : ℕ) (G : Subgroup (V ≃ₗ[k] V))
    (hsolv : Subgroup.derivedSeries G m = ⊥)
    (hconn : ∀ i : ℕ, ∀ H : Subgroup (Subgroup.derivedSeries G i), H.FiniteIndex → H = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank k V)) k V,
      ∀ g ∈ G, ∀ i : Fin (Module.finrank k V + 1),
        (b.flag i).map (g : V →ₗ[k] V) = b.flag i := by
  suffices h : ∀ n : ℕ, ∀ (W : Type v) [AddCommGroup W] [Module k W] [FiniteDimensional k W],
      Module.finrank k W = n →
      ∀ (H : Subgroup (W ≃ₗ[k] W)),
        Subgroup.derivedSeries H m = ⊥ →
        (∀ i : ℕ, ∀ K : Subgroup (Subgroup.derivedSeries H i), K.FiniteIndex → K = ⊤) →
        ∃ b : Module.Basis (Fin n) k W,
          ∀ g ∈ H, ∀ i : Fin (n + 1), (b.flag i).map (g : W →ₗ[k] W) = b.flag i from
    h (Module.finrank k V) V rfl G hsolv hconn
  intro n
  induction n with
  | zero =>
    intro W _ _ _ hfin H _ _
    have hsub : Subsingleton W := Module.finrank_zero_iff.mp hfin
    refine ⟨Module.Basis.empty W, fun g _ i => ?_⟩
    fin_cases i
    simp
  | succ n ih =>
    intro W _ _ _ hfin H hH_solv hH_conn
    have hW_pos : 0 < Module.finrank k W := by omega
    have hW_nontriv : Nontrivial W := Module.nontrivial_of_finrank_pos hW_pos
    obtain ⟨v₀, hv₀, hv₀_eig⟩ :=
      exists_common_eigenvector_of_derivedSeries m H hH_solv hH_conn
    let L : Submodule k W := Submodule.span k {v₀}
    have hL_inv : ∀ g ∈ H, L.map (g : W →ₗ[k] W) ≤ L := by
      intro g hg y hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hv₀_eig g hg
      rw [map_smul]
      change r • (g v₀) ∈ L
      rw [hc, smul_smul]
      exact Submodule.smul_mem L _ (Submodule.subset_span (Set.mem_singleton v₀))
    let Q := W ⧸ L
    have hfin_L : Module.finrank k L = 1 := finrank_span_singleton hv₀
    have hfin_Q : Module.finrank k Q = n := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      change Module.finrank k Q + Module.finrank k L = Module.finrank k W at hadd
      omega
    let mkQ_to_equiv : H →* (Q ≃ₗ[k] Q) :=
      { toFun := fun g => LinearEquiv.ofBijective
          (L.mapQ L (g : W →ₗ[k] W) (by
            intro x hx
            exact Submodule.mem_comap.mpr (hL_inv g.1 g.2 (Submodule.mem_map_of_mem hx))))
          ⟨by
            intro q₁ q₂ hq
            induction q₁ using Quotient.inductionOn with | h x₁ =>
            induction q₂ using Quotient.inductionOn with | h x₂ =>
            change L.mkQ (g.1 x₁) = L.mkQ (g.1 x₂) at hq
            rw [← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply,
              Submodule.Quotient.mk_eq_zero] at hq
            have hinv : (g⁻¹ : H).1 (g.1 (x₁ - x₂)) ∈ L :=
              hL_inv g⁻¹.1 g⁻¹.2 (Submodule.mem_map_of_mem hq)
            have hx_mem : x₁ - x₂ ∈ L := by simpa using hinv
            exact (Submodule.Quotient.eq L).mpr hx_mem,
           by
            intro q
            induction q using Quotient.inductionOn with | h y =>
            refine ⟨L.mkQ (g.1⁻¹ y), ?_⟩
            change L.mkQ (g.1 (g.1⁻¹ y)) = L.mkQ y
            simp⟩
        map_one' := by
          ext q
          induction q using Quotient.inductionOn with | h x =>
          rfl
        map_mul' := fun g₁ g₂ => by
          ext q
          induction q using Quotient.inductionOn with | h x =>
          rfl }
    let H' : Subgroup (Q ≃ₗ[k] Q) := mkQ_to_equiv.range
    let qH : H →* H' := mkQ_to_equiv.rangeRestrict
    have hqH_surj : Function.Surjective qH := mkQ_to_equiv.rangeRestrict_surjective
    have hH'_solv : Subgroup.derivedSeries H' m = ⊥ := by
      have hmap := Subgroup.map_derivedSeries_eq hqH_surj m
      rw [hH_solv, Subgroup.map_bot] at hmap
      exact hmap.symm
    have hH'_conn : ∀ i : ℕ, ∀ K : Subgroup (Subgroup.derivedSeries H' i),
        K.FiniteIndex → K = ⊤ := by
      intro i K hK
      have hmap_i : (Subgroup.derivedSeries H i).map qH = Subgroup.derivedSeries H' i :=
        Subgroup.map_derivedSeries_eq hqH_surj i
      let q_i : Subgroup.derivedSeries H i →* Subgroup.derivedSeries H' i :=
        { toFun := fun ⟨x, hx⟩ => ⟨qH x, hmap_i ▸ Subgroup.mem_map_of_mem qH hx⟩
          map_one' := Subtype.ext (map_one qH)
          map_mul' := fun x y => Subtype.ext (map_mul qH x.1 y.1) }
      have hqi_surj : Function.Surjective q_i := by
        rintro ⟨y, hy⟩
        rw [← hmap_i] at hy
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨⟨x, hx⟩, rfl⟩
      have hK_comap : (K.comap q_i).FiniteIndex :=
        @Subgroup.instFiniteIndexComap _ _ _ _ q_i K hK
      have htop := hH_conn i (K.comap q_i) hK_comap
      refine top_le_iff.mp fun y _ => ?_
      obtain ⟨x, rfl⟩ := hqi_surj y
      have hx_top : x ∈ K.comap q_i := htop ▸ Subgroup.mem_top x
      exact hx_top
    obtain ⟨bQ, hbQ_flag⟩ := ih Q hfin_Q H' hH'_solv hH'_conn
    have hu_ex : ∀ j : Fin n, ∃ u : W, L.mkQ u = bQ j :=
      fun j => Submodule.mkQ_surjective L (bQ j)
    let u : Fin n → W := fun j => (hu_ex j).choose
    have hu_spec : ∀ j : Fin n, L.mkQ (u j) = bQ j := fun j => (hu_ex j).choose_spec
    let v : Fin (n + 1) → W := Fin.cons v₀ u
    have hv_lin : LinearIndependent k v := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hq0 : ∑ j : Fin n, c j.succ • bQ j = 0 := by
        have h1 := congrArg L.mkQ hc
        rw [map_sum, map_zero, Fin.sum_univ_succ] at h1
        simp only [v, Fin.cons_zero, Fin.cons_succ, map_smul, hu_spec] at h1
        have hv0_ker : L.mkQ v₀ = 0 :=
          (Submodule.mkQ_apply L v₀).trans ((Submodule.Quotient.mk_eq_zero L).mpr
            (Submodule.subset_span (Set.mem_singleton v₀)))
        rw [hv0_ker, smul_zero, zero_add] at h1
        exact h1
      have hcj : ∀ j : Fin n, c j.succ = 0 :=
        (Fintype.linearIndependent_iff.mp bQ.linearIndependent) _ hq0
      have hc0 : c 0 = 0 := by
        rw [Fin.sum_univ_succ] at hc
        simp only [v, Fin.cons_zero, Fin.cons_succ, hcj, zero_smul, Finset.sum_const_zero,
          add_zero, smul_eq_zero] at hc
        exact hc.resolve_right hv₀
      intro i
      refine Fin.cases hc0 hcj i
    have hv_span : ⊤ ≤ Submodule.span k (Set.range v) := by
      intro x _
      have hq : L.mkQ x = ∑ j : Fin n, bQ.repr (L.mkQ x) j • bQ j :=
        (bQ.sum_repr (L.mkQ x)).symm
      have hdiff_ker : x - ∑ j : Fin n, bQ.repr (L.mkQ x) j • u j ∈ L := by
        rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, map_sum]
        simp only [map_smul, hu_spec, ← hq, sub_self]
      rw [Submodule.mem_span_singleton] at hdiff_ker
      obtain ⟨c₀, hc₀⟩ := hdiff_ker
      have hx_eq : x = c₀ • v₀ + ∑ j : Fin n, bQ.repr (L.mkQ x) j • u j := by
        rw [hc₀, sub_add_cancel]
      rw [hx_eq]
      refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j _ => ?_)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩)
    let b : Module.Basis (Fin (n + 1)) k W := Module.Basis.mk hv_lin hv_span
    have hb_apply : ∀ i, b i = v i := fun i => Module.Basis.mk_apply hv_lin hv_span i
    refine ⟨b, fun g hg i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Module.Basis.flag_zero]
    · have hflag_eq : b.flag j.succ = (bQ.flag j).comap L.mkQ := by
        apply le_antisymm
        · rw [Module.Basis.flag, Submodule.span_le]
          rintro _ ⟨a, ha, rfl⟩
          rw [hb_apply]
          rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨a', rfl⟩
          · simp only [v, Fin.cons_zero, SetLike.mem_coe, Submodule.mem_comap]
            have : L.mkQ v₀ = 0 := (Submodule.mkQ_apply L v₀).trans
              ((Submodule.Quotient.mk_eq_zero L).mpr
                (Submodule.subset_span (Set.mem_singleton v₀)))
            rw [this]
            exact Submodule.zero_mem _
          · simp only [v, Fin.cons_succ, SetLike.mem_coe, Submodule.mem_comap, hu_spec]
            have ha' : a'.castSucc < j := by
              change a'.succ.castSucc < j.succ at ha
              simpa [Fin.castSucc_succ, Fin.succ_lt_succ_iff] using ha
            exact Submodule.subset_span ⟨a', ha', rfl⟩
        · intro x hx
          rw [Submodule.mem_comap] at hx
          have hrepr : ∀ a' : Fin n, ¬ a'.castSucc < j → bQ.repr (L.mkQ x) a' = 0 := by
            intro a' ha'
            exact (Module.Basis.mem_flag_iff_repr_eq_zero bQ).mp hx a' (not_lt.mp ha')
          let y := ∑ a' : Fin n, bQ.repr (L.mkQ x) a' • u a'
          have hy_mem : y ∈ b.flag j.succ := by
            refine Submodule.sum_mem _ fun a' _ => ?_
            by_cases ha' : a'.castSucc < j
            · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨a'.succ, ?_, ?_⟩)
              · change a'.succ.castSucc < j.succ
                simpa [Fin.castSucc_succ, Fin.succ_lt_succ_iff] using ha'
              · rw [hb_apply]; rfl
            · rw [hrepr a' ha', zero_smul]
              exact Submodule.zero_mem _
          have hxy_ker : x - y ∈ L := by
            rw [← Submodule.Quotient.mk_eq_zero L, ← Submodule.mkQ_apply, map_sub]
            have hy_q : L.mkQ y = L.mkQ x := by
              change L.mkQ (∑ a' : Fin n, bQ.repr (L.mkQ x) a' • u a') = L.mkQ x
              rw [map_sum]
              simp only [map_smul, hu_spec, bQ.sum_repr]
            rw [hy_q, sub_self]
          have hL_le : L ≤ b.flag j.succ := by
            rw [Submodule.span_le]
            rintro _ rfl
            exact Submodule.subset_span ⟨0, by simp, by rw [hb_apply]; rfl⟩
          have hxy_mem := hL_le hxy_ker
          simpa [sub_add_cancel] using Submodule.add_mem _ hxy_mem hy_mem
      rw [hflag_eq]
      have hcomm_q : ∀ x : W, L.mkQ (g x) = mkQ_to_equiv ⟨g, hg⟩ (L.mkQ x) := fun _ => rfl
      have hbQ_inv : (bQ.flag j).map (mkQ_to_equiv ⟨g, hg⟩ : Q →ₗ[k] Q) = bQ.flag j :=
        hbQ_flag _ ⟨⟨g, hg⟩, rfl⟩ j
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap] at hx
        rw [Submodule.mem_comap, show (g : W →ₗ[k] W) x = g x from rfl, hcomm_q, ← hbQ_inv]
        exact Submodule.mem_map_of_mem hx
      · intro y hy
        rw [Submodule.mem_comap] at hy
        refine ⟨g⁻¹ y, ?_, by simp⟩
        rw [SetLike.mem_coe, Submodule.mem_comap]
        have hinv_q : L.mkQ (g⁻¹ y) = (mkQ_to_equiv ⟨g, hg⟩)⁻¹ (L.mkQ y) := by
          rw [← map_inv mkQ_to_equiv]; rfl
        rw [hinv_q]
        have hpre : (mkQ_to_equiv ⟨g, hg⟩) ((mkQ_to_equiv ⟨g, hg⟩)⁻¹ (L.mkQ y)) ∈ bQ.flag j := by
          simpa using hy
        rw [← hbQ_inv] at hpre
        obtain ⟨z, hz, hz_eq⟩ := hpre
        have hz_eq' : (mkQ_to_equiv ⟨g, hg⟩) z =
            (mkQ_to_equiv ⟨g, hg⟩) ((mkQ_to_equiv ⟨g, hg⟩)⁻¹ (L.mkQ y)) := hz_eq
        rw [← (mkQ_to_equiv ⟨g, hg⟩).injective hz_eq']
        exact hz

end LieKolchin

end BorelFixedPoint

end
