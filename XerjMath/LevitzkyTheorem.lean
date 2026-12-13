module

public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TwoSidedIdeal.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Tactic.Common

@[expose] public section

namespace LevitzkyTheorem

/-!
# Levitzky's Theorem

Formalization of Levitzky's theorem (`Q6535741`) in noncommutative ring theory:
in a left Noetherian ring `R`, every nil left ideal (and every nil two-sided ideal)
is nilpotent.

1. `IsNil`: every element of `S` is nilpotent (`∀ x ∈ S, IsNilpotent x`).
2. `IsNilpotentSet`: there exists `n ≥ 1` such that every `n`-fold product of
   elements in `S` is `0`.
3. `leftAnn_max_mul_eq_zero`: if `a ∈ I \ {0}` has maximal left annihilator
   among nonzero elements of a nil left ideal `I`, then `a * x * a = 0` for all `x : R`.
4. `levitzky_theorem`: every nil left ideal `I : Ideal R` in a left Noetherian
   ring `R` is nilpotent (`IsNilpotentSet (I : Set R)` and `I ^ n = ⊥`).
5. `levitzky_twoSided`: every nil two-sided ideal `I : TwoSidedIdeal R` in a
   left Noetherian ring `R` is nilpotent.
-/

section Definitions

/-- A subset `S ⊆ R` is *nil* if every element of `S` is nilpotent. -/
def IsNil {R : Type*} [Ring R] (S : Set R) : Prop :=
  ∀ x ∈ S, IsNilpotent x

/-- A subset `S ⊆ R` is *nilpotent* if there exists `n ≥ 1` such that every
`n`-fold product of elements of `S` is `0`. -/
def IsNilpotentSet {R : Type*} [Ring R] (S : Set R) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ f : Fin n → R, (∀ i, f i ∈ S) → (List.ofFn f).prod = 0

/-- Left annihilator ideal `{ r : R | r * a = 0 }` of `a : R`. -/
def leftAnn {R : Type*} [Ring R] (a : R) : Ideal R where
  carrier := { r : R | r * a = 0 }
  add_mem' ha hb := by dsimp at ha hb ⊢; rw [add_mul, ha, hb, add_zero]
  zero_mem' := zero_mul a
  smul_mem' s r hr := by dsimp at hr ⊢; rw [mul_assoc, hr, mul_zero]

lemma mem_leftAnn {R : Type*} [Ring R] {r a : R} : r ∈ leftAnn a ↔ r * a = 0 := Iff.rfl

end Definitions

section KeyLemma

/-- **Key Annihilator Lemma**: In any ring `R`, if `I : Ideal R` is a nil left ideal
and `a ∈ I` (`a ≠ 0`) has maximal `leftAnn a` among `{ leftAnn y | y ∈ I ∧ y ≠ 0 }`,
then `a * x * a = 0` for every `x : R`. -/
theorem leftAnn_max_mul_eq_zero {R : Type*} [Ring R] {I : Ideal R} (hI : IsNil (I : Set R))
    {a : R} (ha_mem : a ∈ I) (_ha_ne : a ≠ 0)
    (hmax : ∀ y ∈ I, y ≠ 0 → leftAnn a ≤ leftAnn y → leftAnn y = leftAnn a)
    (x : R) : a * x * a = 0 := by
  by_contra haxa
  have hxa_mem : x * a ∈ I := I.smul_mem x ha_mem
  obtain ⟨k, hk⟩ := hI (x * a) hxa_mem
  have hpow_zero : a * (x * a) ^ k = 0 := by rw [hk, mul_zero]
  let P : ℕ → Prop := fun m => 0 < m ∧ a * (x * a) ^ m = 0
  have hex : ∃ m, P m := ⟨k + 1, Nat.succ_pos k, by rw [pow_succ, ← mul_assoc, hpow_zero, zero_mul]⟩
  classical
  set m := Nat.find hex
  obtain ⟨hm_pos, hm_eq⟩ := Nat.find_spec hex
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hm1 : m = 1 := by omega
    have hm_eq' : a * (x * a) ^ m = 0 := hm_eq
    rw [hm1, pow_one, ← mul_assoc] at hm_eq'
    exact haxa hm_eq'
  let y : R := a * (x * a) ^ (m - 1)
  have hy_mem : y ∈ I := by
    have hsub : m - 1 = (m - 2) + 1 := by omega
    rw [show y = a * (x * a) ^ (m - 1) from rfl, hsub, pow_succ, ← mul_assoc]
    exact I.smul_mem _ hxa_mem
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hmin := Nat.find_min hex (by omega : m - 1 < m)
    exact hmin ⟨by omega, hy0⟩
  have hle : leftAnn a ≤ leftAnn y := by
    intro r hr
    rw [mem_leftAnn] at hr ⊢
    dsimp only [y]
    rw [← mul_assoc, hr, zero_mul]
  have heq : leftAnn y = leftAnn a := hmax y hy_mem hy_ne hle
  have hax_mem : a * x ∈ leftAnn y := by
    rw [mem_leftAnn]
    dsimp only [y]
    have hsub : m = 1 + (m - 1) := by omega
    calc (a * x) * (a * (x * a) ^ (m - 1))
        = a * ((x * a) * (x * a) ^ (m - 1)) := by simp only [mul_assoc]
      _ = a * (x * a) ^ (1 + (m - 1)) := by rw [pow_add, pow_one]
      _ = a * (x * a) ^ m := by rw [← hsub]
      _ = 0 := hm_eq
  rw [heq, mem_leftAnn] at hax_mem
  exact haxa hax_mem

end KeyLemma

section Levitzky

private lemma ideal_has_maximal_leftAnn {R : Type*} [Ring R] [IsNoetherianRing R]
    {I : Ideal R} (hIne : ∃ a ∈ I, a ≠ (0 : R)) :
    ∃ a ∈ I, a ≠ 0 ∧ ∀ y ∈ I, y ≠ 0 → leftAnn a ≤ leftAnn y → leftAnn y = leftAnn a := by
  let S : Set (Ideal R) := { L | ∃ y ∈ I, y ≠ 0 ∧ L = leftAnn y }
  have hSne : S.Nonempty := by
    rcases hIne with ⟨a, ha, hane⟩
    exact ⟨leftAnn a, a, ha, hane, rfl⟩
  obtain ⟨L, ⟨a, ha, hane, rfl⟩, hLmax⟩ := (wellFounded_gt (α := Ideal R)).has_min S hSne
  refine ⟨a, ha, hane, fun y hy hyne hle => ?_⟩
  by_contra hne
  exact hLmax (leftAnn y) ⟨y, hy, hyne, rfl⟩ (lt_of_le_of_ne hle (Ne.symm hne))

private lemma twoSided_of_nilpotentSet_sq {R : Type*} [Ring R] {a : R}
    (hsq : ∀ x : R, a * x * a = 0) :
    ∃ J : TwoSidedIdeal R, a ∈ J ∧ ∀ z₁ ∈ J, ∀ z₂ ∈ J, z₁ * z₂ = 0 := by
  let K : TwoSidedIdeal R := TwoSidedIdeal.span {a}
  let S₁ : TwoSidedIdeal R := TwoSidedIdeal.mk'
    { w : R | ∀ x : R, a * x * w = 0 }
    (fun x => by simp)
    (fun hw₁ hw₂ x => by dsimp at hw₁ hw₂ ⊢; rw [mul_add, hw₁ x, hw₂ x, add_zero])
    (fun hw x => by dsimp at hw ⊢; rw [mul_neg, hw x, neg_zero])
    (fun {r w} hw x => by
      dsimp at hw ⊢
      calc a * x * (r * w) = a * (x * r) * w := by simp only [mul_assoc]
        _ = 0 := hw (x * r))
    (fun {w r} hw x => by dsimp at hw ⊢; rw [← mul_assoc, hw x, zero_mul])
  have hKS₁ : K ≤ S₁ := TwoSidedIdeal.span_le.mpr (fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]
    simpa [S₁] using hsq)
  let S₂ : TwoSidedIdeal R := TwoSidedIdeal.mk'
    { z : R | ∀ w ∈ K, z * w = 0 }
    (fun w _ => zero_mul w)
    (fun hz₁ hz₂ w hw => by dsimp at hz₁ hz₂ ⊢; rw [add_mul, hz₁ w hw, hz₂ w hw, add_zero])
    (fun hz w hw => by dsimp at hz ⊢; rw [neg_mul, hz w hw, neg_zero])
    (fun hz w hw => by dsimp at hz ⊢; rw [mul_assoc, hz w hw, mul_zero])
    (fun {z r} hz w hw => by
      dsimp at hz ⊢
      rw [mul_assoc]
      exact hz (r * w) (K.mul_mem_left r w hw))
  have hKS₂ : K ≤ S₂ := TwoSidedIdeal.span_le.mpr (fun z hz => by
    rw [Set.mem_singleton_iff.mp hz]
    simpa [S₂] using fun w hw => by simpa using hKS₁ hw 1)
  exact ⟨K, TwoSidedIdeal.subset_span (Set.mem_singleton a),
    fun z₁ hz₁ z₂ hz₂ => by simpa [S₂] using hKS₂ hz₁ z₂ hz₂⟩

private def twoSidedAsLeftIdeal {R : Type*} [Ring R] (N : TwoSidedIdeal R) : Ideal R where
  carrier := (N : Set R)
  zero_mem' := N.zero_mem
  add_mem' ha hb := N.add_mem ha hb
  smul_mem' r a ha := N.mul_mem_left r a ha

private lemma isNoetherianRing_of_surjective_ringHom {R S : Type*} [Ring R] [Ring S]
    [IsNoetherianRing R] (f : R →+* S) (hf : Function.Surjective f) :
    IsNoetherianRing S := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  let e : Ideal S ↪o Ideal R :=
    { toFun := fun I =>
        { carrier := f ⁻¹' (I : Set S)
          zero_mem' := by simp [I.zero_mem]
          add_mem' := fun ha hb => by
            simp only [Set.mem_preimage, map_add] at ha hb ⊢
            exact I.add_mem ha hb
          smul_mem' := fun r x hx => by
            simp only [Set.mem_preimage, smul_eq_mul, map_mul] at hx ⊢
            exact I.smul_mem (f r) hx }
      inj' := fun I₁ I₂ h => by
        ext y
        obtain ⟨x, rfl⟩ := hf y
        exact SetLike.ext_iff.mp h x
      map_rel_iff' := fun {I₁ I₂} => by
        constructor
        · intro h y hy
          obtain ⟨x, rfl⟩ := hf y
          exact h hy
        · intro h x hx
          exact h hx }
  exact ⟨(RelEmbedding.wellFounded
    (⟨e.toEmbedding, fun {I₁ I₂} => e.lt_iff_lt (a := I₂) (b := I₁)⟩ :
      ((· > ·) : Ideal S → Ideal S → Prop) ↪r
      ((· > ·) : Ideal R → Ideal R → Prop))
    (wellFounded_gt (α := Ideal R))).apply⟩

private lemma nilpotentSet_of_sq_mem {R : Type*} [Ring R] {N J : TwoSidedIdeal R}
    (hN : IsNilpotentSet (N : Set R)) (hsq : ∀ x ∈ J, ∀ y ∈ J, x * y ∈ N) :
    IsNilpotentSet (J : Set R) := by
  rcases hN with ⟨m, hm_pos, hm⟩
  refine ⟨2 * m, by omega, fun f hf => ?_⟩
  have hprod : ∀ (m : ℕ) (f : Fin (2 * m) → R),
      (List.ofFn f).prod =
        (List.ofFn (fun i : Fin m => f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩)).prod := by
    intro m f
    induction m with
    | zero => simp
    | succ m ih =>
      let f' : Fin (2 * m) → R := fun i => f ⟨i.val, by omega⟩
      have ih' := ih f'
      have hf_split : List.ofFn f =
          List.ofFn f' ++ [f ⟨2 * m, by omega⟩, f ⟨2 * m + 1, by omega⟩] := by
        have h1 := List.ofFn_succ' f
        have h2 := List.ofFn_succ' (fun i : Fin (2 * m + 1) => f i.castSucc)
        simp only [List.concat_eq_append] at h1 h2
        rw [h1]
        erw [h2]
        rw [List.append_assoc]
        rfl
      have hg_split :
          List.ofFn (fun i : Fin (m + 1) => f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩) =
            List.ofFn (fun i : Fin m => f' ⟨2 * i.val, by omega⟩ * f' ⟨2 * i.val + 1, by omega⟩) ++
              [f ⟨2 * m, by omega⟩ * f ⟨2 * m + 1, by omega⟩] := by
        have hg := List.ofFn_succ' (fun i : Fin (m + 1) => f ⟨2 * i.val, by omega⟩ * f ⟨2 * i.val + 1, by omega⟩)
        simp only [List.concat_eq_append] at hg
        exact hg
      rw [hf_split, hg_split, List.prod_append, List.prod_append, ih']
      simp
  rw [hprod m f]
  exact hm _ (fun i => hsq _ (hf _) _ (hf _))

/-- **Levitzky's Theorem**: In a left Noetherian ring `R`, every nil left ideal `I`
is nilpotent (`IsNilpotentSet (I : Set R)`). -/
theorem levitzky_theorem {R : Type*} [Ring R] [IsNoetherianRing R]
    {I : Ideal R} (hI : IsNil (I : Set R)) : IsNilpotentSet (I : Set R) := by
  let S : Set (Ideal R) :=
    { L | ∃ N : TwoSidedIdeal R, IsNilpotentSet (N : Set R) ∧ L = twoSidedAsLeftIdeal N }
  have hbot : IsNilpotentSet ((⊥ : TwoSidedIdeal R) : Set R) :=
    ⟨1, Nat.one_pos, fun f hf => by simpa using hf 0⟩
  have hSne : S.Nonempty := ⟨twoSidedAsLeftIdeal ⊥, ⊥, hbot, rfl⟩
  obtain ⟨L, ⟨N, hN_nilp, rfl⟩, hLmax⟩ := (wellFounded_gt (α := Ideal R)).has_min S hSne
  let q : R →+* N.ringCon.Quotient := N.ringCon.mk'
  have hq_surj : Function.Surjective q := RingCon.mk'_surjective (c := N.ringCon)
  have hq_zero : ∀ x : R, q x = 0 ↔ x ∈ N := fun x => by
    change N.ringCon.mk' x = N.ringCon.mk' 0 ↔ N.ringCon x 0
    exact N.ringCon.eq
  have : IsNoetherianRing N.ringCon.Quotient := isNoetherianRing_of_surjective_ringHom q hq_surj
  let Ibar : Ideal N.ringCon.Quotient :=
    { carrier := q '' (I : Set R)
      zero_mem' := ⟨0, I.zero_mem, q.map_zero⟩
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, I.add_mem hx hy, q.map_add x y⟩
      smul_mem' := by
        rintro r _ ⟨x, hx, rfl⟩
        obtain ⟨s, rfl⟩ := hq_surj r
        exact ⟨s * x, I.smul_mem s hx, (q.map_mul s x).symm⟩ }
  have hIbar_nil : IsNil (Ibar : Set N.ringCon.Quotient) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hI x hx
    exact ⟨k, by rw [← q.map_pow, hk, q.map_zero]⟩
  have hI_le_N : (I : Set R) ⊆ (N : Set R) := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨a₀, ha₀_I, ha₀_N⟩
    have hIbar_ne : ∃ y ∈ Ibar, y ≠ 0 := by
      refine ⟨q a₀, ⟨a₀, ha₀_I, rfl⟩, fun h0 => ha₀_N ?_⟩
      exact (hq_zero a₀).mp h0
    obtain ⟨ā, hā_mem, hā_ne, hā_max⟩ := ideal_has_maximal_leftAnn hIbar_ne
    have hā_sq := leftAnn_max_mul_eq_zero hIbar_nil hā_mem hā_ne hā_max
    obtain ⟨Jbar, hā_Jbar, hJbar_sq⟩ := twoSided_of_nilpotentSet_sq hā_sq
    let J : TwoSidedIdeal R := TwoSidedIdeal.mk'
      (q ⁻¹' (Jbar : Set N.ringCon.Quotient))
      (by simp [Jbar.zero_mem])
      (fun hx hy => by rw [Set.mem_preimage, q.map_add]; exact Jbar.add_mem hx hy)
      (fun hx => by rw [Set.mem_preimage, q.map_neg]; exact Jbar.neg_mem hx)
      (fun {r x} hx => by
        rw [Set.mem_preimage, q.map_mul]
        exact Jbar.mul_mem_left (q r) (q x) hx)
      (fun {x r} hx => by
        rw [Set.mem_preimage, q.map_mul]
        exact Jbar.mul_mem_right (q x) (q r) hx)
    have hNJ : twoSidedAsLeftIdeal N ≤ twoSidedAsLeftIdeal J := by
      intro x hx
      show x ∈ J
      have hx' : q x = 0 := (hq_zero x).mpr hx
      simp [J, hx']
    have hJ_nilp : IsNilpotentSet (J : Set R) := by
      refine nilpotentSet_of_sq_mem hN_nilp fun x hx y hy => ?_
      rw [← hq_zero, q.map_mul]
      have hx' : q x ∈ Jbar := by simpa [J] using hx
      have hy' : q y ∈ Jbar := by simpa [J] using hy
      exact hJbar_sq (q x) hx' (q y) hy'
    have hNJ_lt_false : ¬ twoSidedAsLeftIdeal N < twoSidedAsLeftIdeal J :=
      hLmax (twoSidedAsLeftIdeal J) ⟨J, hJ_nilp, rfl⟩
    rcases hā_mem with ⟨a₁, _, rfl⟩
    have ha₁_J : a₁ ∈ twoSidedAsLeftIdeal J := by
      show a₁ ∈ J
      simpa [J] using hā_Jbar
    have ha₁_not_N : a₁ ∉ twoSidedAsLeftIdeal N := fun hmem =>
      hā_ne ((hq_zero a₁).mpr hmem)
    exact hNJ_lt_false (lt_of_le_of_ne hNJ fun heq => ha₁_not_N (heq ▸ ha₁_J))
  rcases hN_nilp with ⟨n, hn_pos, hn⟩
  exact ⟨n, hn_pos, fun f hf => hn f fun i => hI_le_N (hf i)⟩

/-- **Levitzky's Theorem (Two-Sided Ideals)**: In a left Noetherian ring `R`,
every nil two-sided ideal `I` is nilpotent. -/
theorem levitzky_twoSided {R : Type*} [Ring R] [IsNoetherianRing R]
    {I : TwoSidedIdeal R} (hI : IsNil (I : Set R)) : IsNilpotentSet (I : Set R) :=
  levitzky_theorem (I := twoSidedAsLeftIdeal I) hI

end Levitzky

end LevitzkyTheorem
