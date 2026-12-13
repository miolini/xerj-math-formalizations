module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Menger's Theorem (`Q928813`)

Formalizes both the edge-connectivity and vertex-connectivity versions of
Menger's theorem for finite simple graphs via 0-1 max-flow min-cut:

1. `MaxFlowMinCut`: 0-1 max-flow min-cut on a finite directed capacity graph,
   antisymmetric flow reduction, and flow decomposition into edge-disjoint
   simple paths.
2. `menger_edge_weak_duality`, `menger_edge`: Menger's theorem (edge version).
3. `menger_vertex_weak_duality`, `menger_vertex`: Menger's theorem (vertex version).
-/

namespace MengerTheorem

open Classical

public section

section MaxFlowMinCut

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Edges of a vertex list `l` as directed pairs `(u, v)`. -/
def pathEdges : List W → List (W × W)
  | [] => []
  | [_] => []
  | a :: b :: t => (a, b) :: pathEdges (b :: t)

omit [Fintype W] [DecidableEq W] in
lemma mem_pathEdges_iff {l : List W} {e : W × W} :
    e ∈ pathEdges l ↔ ∃ i : ℕ, ∃ (_h : i + 1 < l.length),
      e = (l[i], l[i + 1]) := by
  induction l with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b t' =>
      simp only [pathEdges, List.mem_cons, List.length_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, by simp, rfl⟩
        · obtain ⟨i, hi, he⟩ := ih.mp h
          exact ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, he⟩
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | zero => exact Or.inl rfl
        | succ i' =>
          right
          exact ih.mpr ⟨i', by simp only [List.length_cons] at hi ⊢; omega, rfl⟩

omit [Fintype W] [DecidableEq W] in
lemma pathEdges_nodup {l : List W} (hnd : l.Nodup) : (pathEdges l).Nodup := by
  induction l with
  | nil => simp [pathEdges]
  | cons a t ih =>
    cases t with
    | nil => simp [pathEdges]
    | cons b t' =>
      simp only [pathEdges, List.nodup_cons]
      refine ⟨?_, ih hnd.of_cons⟩
      intro hmem
      obtain ⟨i, hi, he⟩ := mem_pathEdges_iff.mp hmem
      have ha_mem : a ∈ b :: t' := by
        have h1 : a = (b :: t')[i] := (Prod.ext_iff.mp he).1
        rw [h1]
        exact List.getElem_mem _
      exact (List.nodup_cons.mp hnd).1 ha_mem

omit [Fintype W] [DecidableEq W] in
lemma pathEdges_no_rev {l : List W} (hnd : l.Nodup) {u v : W}
    (h1 : (u, v) ∈ pathEdges l) (h2 : (v, u) ∈ pathEdges l) : False := by
  obtain ⟨i, hi, he1⟩ := mem_pathEdges_iff.mp h1
  obtain ⟨j, hj, he2⟩ := mem_pathEdges_iff.mp h2
  have hu1 : l[i] = u := (Prod.ext_iff.mp he1).1.symm
  have hv1 : l[i + 1] = v := (Prod.ext_iff.mp he1).2.symm
  have hv2 : l[j] = v := (Prod.ext_iff.mp he2).1.symm
  have hu2 : l[j + 1] = u := (Prod.ext_iff.mp he2).2.symm
  have hij1 : i = j + 1 := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) (hu1.trans hu2.symm))
  have hij2 : i + 1 = j := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j, by omega⟩) (hv1.trans hv2.symm))
  omega

omit [Fintype W] [DecidableEq W] in
lemma pathEdges_ne_diag {l : List W} (hnd : l.Nodup) {e : W × W} (he : e ∈ pathEdges l) :
    e.1 ≠ e.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he
  intro h
  have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) h)
  omega

omit [Fintype W] [DecidableEq W] in
lemma pathEdges_subset_rel {adj : W → W → Prop} {l : List W} (hc : l.IsChain adj)
    {e : W × W} (he : e ∈ pathEdges l) : adj e.1 e.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_pathEdges_iff.mp he
  exact List.isChain_iff_getElem.mp hc i hi

omit [Fintype W] in
lemma pathEdges_out_count {l : List W} (hnd : l.Nodup) (hl : l ≠ [])
    {s t : W} (_hh : l.head? = some s) (hlast : l.getLast? = some t) (w : W) :
    ((pathEdges l).toFinset.filter (·.1 = w)).card = if w ∈ l ∧ w ≠ t then 1 else 0 := by
  have ht_last : l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hl) Nat.one_pos) = t := by
    obtain ⟨ys, h_ys⟩ := List.getLast?_eq_some_iff.mp hlast
    have h_len_ys : ys.length = l.length - 1 := by
      have := congrArg List.length h_ys
      simp at this; omega
    have h_len_pos : 0 < l.length := List.length_pos_iff_ne_nil.mpr hl
    have h_opt := congrArg (fun xs => xs[l.length - 1]?) h_ys
    rw [List.getElem?_eq_getElem (by omega)] at h_opt
    simp only [List.getElem?_append_right (by omega : ys.length ≤ l.length - 1), h_len_ys,
      Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h_opt
    exact h_opt
  split_ifs with hw
  · rcases hw with ⟨hw_mem, hw_ne⟩
    rw [List.mem_iff_getElem] at hw_mem
    obtain ⟨i, hi, rfl⟩ := hw_mem
    have hi1 : i + 1 < l.length := by
      by_contra h_ge
      have hi_eq : i = l.length - 1 := by omega
      subst hi_eq
      exact hw_ne ht_last
    rw [Finset.card_eq_one]
    refine ⟨(l[i], l[i + 1]), ?_⟩
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, List.mem_toFinset, mem_pathEdges_iff, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨j, hj, rfl, rfl⟩, hju⟩
      have hij : j = i := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, by omega⟩) hju)
      subst hij
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨i, hi1, rfl, rfl⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ he
    simp only [List.mem_toFinset, mem_pathEdges_iff] at he
    obtain ⟨i, hi, heq⟩ := he
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    intro hu
    subst hu
    apply hw
    refine ⟨List.getElem_mem _, ?_⟩
    intro h_eq
    have h_idx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, by omega⟩) (a₂ := ⟨l.length - 1, by omega⟩) (h_eq.trans ht_last.symm))
    omega

omit [Fintype W] in
lemma pathEdges_in_count {l : List W} (hnd : l.Nodup) (hl : l ≠ [])
    {s t : W} (hh : l.head? = some s) (_hlast : l.getLast? = some t) (w : W) :
    ((pathEdges l).toFinset.filter (·.2 = w)).card = if w ∈ l ∧ w ≠ s then 1 else 0 := by
  have hs_head : l[0]'(List.length_pos_iff_ne_nil.mpr hl) = s := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a _ =>
      simp only [List.head?, Option.some.injEq] at hh
      exact hh
  split_ifs with hw
  · rcases hw with ⟨hw_mem, hw_ne⟩
    rw [List.mem_iff_getElem] at hw_mem
    obtain ⟨i, hi, rfl⟩ := hw_mem
    have hi0 : 0 < i := by
      by_contra h_le
      have hi_eq : i = 0 := by omega
      subst hi_eq
      exact hw_ne hs_head
    rw [Finset.card_eq_one]
    refine ⟨(l[i - 1], l[i]), ?_⟩
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, List.mem_toFinset, mem_pathEdges_iff, Finset.mem_singleton,
      Prod.ext_iff]
    constructor
    · rintro ⟨⟨j, hj, rfl, rfl⟩, hjv⟩
      have hij : j + 1 = i := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨i, by omega⟩) hjv)
      have hj_eq : j = i - 1 := by omega
      subst hj_eq
      have : i - 1 + 1 = i := by omega
      simp [this]
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨i - 1, by omega, rfl, by simp [show i - 1 + 1 = i by omega]⟩, rfl⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro ⟨u, v⟩ he
    simp only [List.mem_toFinset, mem_pathEdges_iff] at he
    obtain ⟨i, hi, heq⟩ := he
    rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
    intro hv
    subst hv
    apply hw
    refine ⟨List.getElem_mem _, ?_⟩
    intro h_eq
    have h_idx := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (h_eq.trans hs_head.symm))
    omega

omit [Fintype W] [DecidableEq W] in
/-- Any walk in `adj` can be shortened to a `Nodup` path with the same endpoints. -/
lemma exists_nodup_path_of_chain {adj : W → W → Prop} {u v : W}
    (h : ∃ l : List W, l ≠ [] ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.IsChain adj) :
    ∃ l : List W, l ≠ [] ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.Nodup ∧ l.IsChain adj := by
  obtain ⟨l_init, hl_init, hh_init, hlast_init, hc_init⟩ := h
  let ex : ∃ k, ∃ l : List W, l.length = k ∧ l ≠ [] ∧ l.head? = some u ∧
      l.getLast? = some v ∧ l.IsChain adj :=
    ⟨l_init.length, l_init, rfl, hl_init, hh_init, hlast_init, hc_init⟩
  obtain ⟨l, hl_len, hl_ne, hh, hlast, hc⟩ := Nat.find_spec ex
  have hl_min : ∀ l' : List W, l' ≠ [] → l'.head? = some u → l'.getLast? = some v →
      l'.IsChain adj → l.length ≤ l'.length := by
    intro l' h1 h2 h3 h4
    rw [hl_len]
    exact Nat.find_min' ex ⟨l', rfl, h1, h2, h3, h4⟩
  refine ⟨l, hl_ne, hh, hlast, ?_, hc⟩
  rw [List.nodup_iff_injective_getElem]
  have h_lt_ne : ∀ i j : Fin l.length, i.1 < j.1 → l[i.1] ≠ l[j.1] := by
    intro i j hij heq
    let l' := l.take i.1 ++ l.drop j.1
    have hl'_len : l'.length = i.1 + (l.length - j.1) := by
      simp [l', List.length_take, List.length_drop]
    have hl'_ne : l' ≠ [] := by rw [← List.length_pos_iff_ne_nil]; omega
    have hl'_head : l'.head? = some u := by
      by_cases hi0 : i.1 = 0
      · simp only [l', hi0, List.take_zero, List.nil_append]
        cases hd : l.drop j.1 with
        | nil => exact absurd (List.drop_eq_nil_iff.mp hd) (by omega)
        | cons b₀ t₀ =>
          have h_b₀ : b₀ = l[j.1] := by
            have := congrArg (fun xs => xs[0]?) hd
            simp only [List.getElem?_cons_zero, List.getElem?_drop, add_zero] at this
            rw [List.getElem?_eq_getElem (by omega)] at this
            simp only [Option.some.injEq] at this
            exact this.symm
          have h_l0 : l[0]'(List.length_pos_iff_ne_nil.mpr hl_ne) = u := by
            cases l with
            | nil => exact absurd rfl hl_ne
            | cons a _ => simpa using hh
          simp only [List.head?_cons, Option.some.injEq]
          rw [h_b₀, ← heq]
          simp only [hi0]
          exact h_l0
      · cases l with
        | nil => exact absurd rfl hl_ne
        | cons a t =>
          simp only [l', List.take_cons (by omega : 0 < i.1), List.cons_append, List.head?_cons]
          simpa using hh
    have hl'_last : l'.getLast? = some v := by
      have h_drop_ne : l.drop j.1 ≠ [] := by
        rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
      rw [List.getLast?_append_of_ne_nil _ h_drop_ne]
      simp only [List.getLast?_drop, show ¬ l.length ≤ j.1 by omega, ↓reduceIte]
      exact hlast
    have hl'_chain : l'.IsChain adj := by
      by_cases hi0 : i.1 = 0
      · simp only [l', hi0, List.take_zero, List.nil_append]
        exact hc.drop _
      · refine List.IsChain.append (hc.take _) (hc.drop _) ?_
        intro a ha b hb
        have h_drop_ne : l.drop j.1 ≠ [] := by
          rw [← List.length_pos_iff_ne_nil, List.length_drop]; omega
        have ha_eq : a = l[i.1 - 1] := by
          obtain ⟨ys, h_ys⟩ := List.getLast?_eq_some_iff.mp ha
          have h_len_ys : ys.length = i.1 - 1 := by
            have := congrArg List.length h_ys
            simp [List.length_take, show i.1 ≤ l.length by omega] at this; omega
          have h_opt := congrArg (fun xs => xs[i.1 - 1]?) h_ys
          simp only [List.getElem?_take, show i.1 - 1 < i.1 by omega, ↓reduceIte] at h_opt
          simp only [List.getElem?_append_right (by omega : ys.length ≤ i.1 - 1), h_len_ys,
            Nat.sub_self, List.getElem?_cons_zero] at h_opt
          rw [List.getElem?_eq_getElem (by omega)] at h_opt
          simp only [Option.some.injEq] at h_opt
          exact h_opt.symm
        have hb_eq : b = l[j.1] := by
          cases hd : l.drop j.1 with
          | nil => exact absurd hd h_drop_ne
          | cons b₀ t₀ =>
            rw [hd] at hb
            simp only [List.head?, Option.mem_def, Option.some.injEq] at hb
            subst hb
            have := congrArg (fun xs => xs[0]?) hd
            simp only [List.getElem?_cons_zero, List.getElem?_drop, add_zero] at this
            rw [List.getElem?_eq_getElem (by omega)] at this
            simp only [Option.some.injEq] at this
            exact this.symm
        rw [ha_eq, hb_eq, ← heq]
        have h_adj_step := List.isChain_iff_getElem.mp hc (i.1 - 1) (by omega)
        simpa [show i.1 - 1 + 1 = i.1 by omega] using h_adj_step
    have h_le := hl_min l' hl'_ne hl'_head hl'_last hl'_chain
    omega
  intro i j hij
  rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
  · exact absurd hij (h_lt_ne i j hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (h_lt_ne j i hgt)

/-- A valid 0-1 `src`-`dst` flow on `cap : W → W → Bool`. -/
structure ValidFlow (cap : W → W → Bool) (src dst : W) (F : Finset (W × W)) : Prop where
  cap_ok : ∀ e ∈ F, cap e.1 e.2 = true
  conserv : ∀ w, w ≠ src → w ≠ dst → (F.filter (·.1 = w)).card = (F.filter (·.2 = w)).card

/-- Net flow out of `src`. -/
def flowVal (src : W) (F : Finset (W × W)) : ℤ :=
  ((F.filter (·.1 = src)).card : ℤ) - ((F.filter (·.2 = src)).card : ℤ)

omit [Fintype W] in
lemma flowVal_eq_cut {cap : W → W → Bool} {src dst : W} {F : Finset (W × W)}
    (hF : ValidFlow cap src dst F) {R : Finset W} (hsrc : src ∈ R) (hdst : dst ∉ R) :
    flowVal src F =
      ((F.filter (fun e => e.1 ∈ R ∧ e.2 ∉ R)).card : ℤ) -
      ((F.filter (fun e => e.1 ∉ R ∧ e.2 ∈ R)).card : ℤ) := by
  have h_sum : ∑ w ∈ R, (((F.filter (·.1 = w)).card : ℤ) - ((F.filter (·.2 = w)).card : ℤ)) =
      flowVal src F := by
    rw [← Finset.add_sum_erase R _ hsrc]
    have h_rest : ∑ w ∈ R.erase src,
        (((F.filter (·.1 = w)).card : ℤ) - ((F.filter (·.2 = w)).card : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun w hw => ?_
      have hws : w ≠ src := (Finset.mem_erase.mp hw).1
      have hwd : w ≠ dst := fun h => hdst (h ▸ (Finset.mem_erase.mp hw).2)
      rw [hF.conserv w hws hwd, sub_self]
    rw [h_rest, add_zero]
    rfl
  have h_out : ∑ w ∈ R, (F.filter (·.1 = w)).card = (F.filter (·.1 ∈ R)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := F.filter (·.1 ∈ R)) (t := R)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hw⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · intro e he
      exact (Finset.mem_filter.mp he).2
  have h_in : ∑ w ∈ R, (F.filter (·.2 = w)).card = (F.filter (·.2 ∈ R)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := F.filter (·.2 ∈ R)) (t := R)]
    · refine Finset.sum_congr rfl fun w hw => ?_
      congr 1
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hw⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    · intro e he
      exact (Finset.mem_filter.mp he).2
  have h_split1 : (F.filter (·.1 ∈ R)).card =
      (F.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)).card +
      (F.filter (fun e => e.1 ∈ R ∧ e.2 ∉ R)).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun e => e.2 ∈ R)]
    congr 1 <;> congr 1 <;> ext e <;> simp only [Finset.mem_filter] <;> tauto
  have h_split2 : (F.filter (·.2 ∈ R)).card =
      (F.filter (fun e => e.1 ∈ R ∧ e.2 ∈ R)).card +
      (F.filter (fun e => e.1 ∉ R ∧ e.2 ∈ R)).card := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun e => e.1 ∈ R)]
    congr 1 <;> congr 1 <;> ext e <;> simp only [Finset.mem_filter] <;> tauto
  rw [← h_sum, Finset.sum_sub_distrib]
  push_cast [← Nat.cast_sum]
  rw [h_out, h_in, h_split1, h_split2]
  push_cast
  ring

/-- Residual adjacency for `0-1` flow `F`. -/
def resAdj (cap : W → W → Bool) (F : Finset (W × W)) (u v : W) : Prop :=
  (cap u v = true ∧ (u, v) ∉ F) ∨ (v, u) ∈ F

/-- Single augmenting step along a residual edge `e`. -/
def augmentStep (F : Finset (W × W)) (e : W × W) : Finset (W × W) :=
  if (e.2, e.1) ∈ F then F.erase (e.2, e.1) else insert e F

lemma filter_erase_eq {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (a : α) :
    (s.erase a).filter p = (s.filter p).erase a := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  tauto

lemma filter_insert_eq {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] (a : α) :
    (insert a s).filter p = if p a then insert a (s.filter p) else s.filter p := by
  ext x
  split_ifs with hpa
  · simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hpx⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hx, hpx⟩
    · rintro (rfl | ⟨hx, hpx⟩)
      · exact ⟨Or.inl rfl, hpa⟩
      · exact ⟨Or.inr hx, hpx⟩
  · simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hx, hpx⟩
      · exact absurd hpx hpa
      · exact ⟨hx, hpx⟩
    · rintro ⟨hx, hpx⟩
      exact ⟨Or.inr hx, hpx⟩

omit [Fintype W] in
lemma augmentStep_deg_diff (F : Finset (W × W)) {u v : W}
    (hres : (v, u) ∈ F ∨ (u, v) ∉ F) (w : W) :
    (((augmentStep F (u, v)).filter (·.1 = w)).card : ℤ) -
    (((augmentStep F (u, v)).filter (·.2 = w)).card : ℤ) =
    (((F.filter (·.1 = w)).card : ℤ) - ((F.filter (·.2 = w)).card : ℤ)) +
    (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
  have h_erase_card : ∀ (S : Finset (W × W)) (a : W × W) (p : W × W → Prop)
      [DecidablePred p],
      ((S.erase a).filter p).card = (S.filter p).card - if a ∈ S ∧ p a then 1 else 0 := by
    intro S a p _
    rw [filter_erase_eq]
    split_ifs with h
    · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr h)
    · rw [Finset.erase_eq_self.mpr (by simpa [Finset.mem_filter] using h), Nat.sub_zero]
  by_cases hrev : (v, u) ∈ F
  · have h_step : augmentStep F (u, v) = F.erase (v, u) := by simp [augmentStep, hrev]
    rw [h_step]
    have h1 : ((F.erase (v, u)).filter (·.1 = w)).card =
        (F.filter (·.1 = w)).card - if w = v then 1 else 0 := by
      rw [h_erase_card F (v, u) (·.1 = w)]
      simp [hrev, eq_comm]
    have h2 : ((F.erase (v, u)).filter (·.2 = w)).card =
        (F.filter (·.2 = w)).card - if w = u then 1 else 0 := by
      rw [h_erase_card F (v, u) (·.2 = w)]
      simp [hrev, eq_comm]
    have h1_le : (if w = v then 1 else 0) ≤ (F.filter (·.1 = w)).card := by
      split_ifs with hwv
      · exact Finset.card_pos.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨hrev, hwv.symm⟩⟩
      · exact Nat.zero_le _
    have h2_le : (if w = u then 1 else 0) ≤ (F.filter (·.2 = w)).card := by
      split_ifs with hwu
      · exact Finset.card_pos.mpr ⟨(v, u), Finset.mem_filter.mpr ⟨hrev, hwu.symm⟩⟩
      · exact Nat.zero_le _
    rw [h1, h2, Int.ofNat_sub h1_le, Int.ofNat_sub h2_le]
    split_ifs <;> push_cast <;> ring
  · have hnot : (u, v) ∉ F := hres.resolve_left hrev
    have h_step : augmentStep F (u, v) = insert (u, v) F := by simp [augmentStep, hrev]
    rw [h_step, filter_insert_eq, filter_insert_eq]
    have h1 : (if u = w then insert (u, v) (F.filter (·.1 = w)) else F.filter (·.1 = w)).card =
        (F.filter (·.1 = w)).card + if w = u then 1 else 0 := by
      by_cases hwu : w = u
      · subst hwu
        simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hnot])]
      · simp [hwu, Ne.symm hwu]
    have h2 : (if v = w then insert (u, v) (F.filter (·.2 = w)) else F.filter (·.2 = w)).card =
        (F.filter (·.2 = w)).card + if w = v then 1 else 0 := by
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte]
        rw [Finset.card_insert_of_notMem (by simp [hnot])]
      · simp [hwv, Ne.symm hwv]
    rw [h1, h2]
    split_ifs <;> push_cast <;> ring

omit [Fintype W] in
lemma augment_foldl_spec {cap : W → W → Bool} :
    ∀ (es : List (W × W)) (F : Finset (W × W)),
      es.Nodup →
      (∀ e ∈ es, (e.2, e.1) ∉ es) →
      (∀ e ∈ es, resAdj cap F e.1 e.2) →
      (∀ e ∈ F, cap e.1 e.2 = true) →
      (∀ e ∈ es.foldl augmentStep F, cap e.1 e.2 = true) ∧
      (∀ w, (((es.foldl augmentStep F).filter (·.1 = w)).card : ℤ) -
            (((es.foldl augmentStep F).filter (·.2 = w)).card : ℤ) =
            (((F.filter (·.1 = w)).card : ℤ) - ((F.filter (·.2 = w)).card : ℤ)) +
            ((es.map (fun e => (if w = e.1 then (1 : ℤ) else 0) -
              (if w = e.2 then (1 : ℤ) else 0))).sum)) := by
  intro es
  induction es with
  | nil =>
    intro F _ _ _ hcap
    exact ⟨hcap, fun w => by simp⟩
  | cons e es' ih =>
    intro F hnd hnorev hres hcap
    rcases e with ⟨u, v⟩
    have he_res := hres (u, v) (by simp)
    have h_step_cap : ∀ e' ∈ augmentStep F (u, v), cap e'.1 e'.2 = true := by
      intro e' he'
      by_cases hrev : (v, u) ∈ F
      · simp only [augmentStep, hrev, ↓reduceIte] at he'
        exact hcap e' (Finset.mem_of_mem_erase he')
      · simp only [augmentStep, hrev, ↓reduceIte, Finset.mem_insert] at he'
        rcases he' with rfl | he'
        · exact he_res.elim And.left (fun h => absurd h hrev)
        · exact hcap e' he'
    have h_step_res : ∀ e' ∈ es', resAdj cap (augmentStep F (u, v)) e'.1 e'.2 := by
      intro e' he'
      have he'_ne : e' ≠ (u, v) := fun h => (List.nodup_cons.mp hnd).1 (h ▸ he')
      have he'_nrev : (e'.2, e'.1) ≠ (u, v) := fun h => by
        have h1 : (u, v) = (e'.2, e'.1) := h.symm
        have h2 : (v, u) = e' := Prod.ext (Prod.ext_iff.mp h1).2 (Prod.ext_iff.mp h1).1
        exact hnorev (u, v) (by simp) (by simp [h2, he'])
      have h_old := hres e' (by simp [he'])
      by_cases hrev : (v, u) ∈ F
      · simp only [resAdj, augmentStep, hrev, ↓reduceIte, Finset.mem_erase]
        rcases h_old with ⟨hc, hn⟩ | hr
        · left
          exact ⟨hc, fun ⟨_, h⟩ => hn h⟩
        · right
          refine ⟨?_, hr⟩
          intro h_eq
          exact he'_ne (Prod.ext (Prod.ext_iff.mp h_eq).2 (Prod.ext_iff.mp h_eq).1)
      · simp only [resAdj, augmentStep, hrev, ↓reduceIte, Finset.mem_insert]
        rcases h_old with ⟨hc, hn⟩ | hr
        · left
          exact ⟨hc, fun h => h.elim he'_ne hn⟩
        · right
          exact Or.inr hr
    have h_ih := ih (augmentStep F (u, v)) hnd.of_cons
      (fun e' he' hmem => hnorev e' (by simp [he']) (by simp [hmem]))
      h_step_res h_step_cap
    refine ⟨h_ih.1, fun w => ?_⟩
    simp only [List.foldl_cons, h_ih.2 w, List.map_cons, List.sum_cons]
    have h_deg := augmentStep_deg_diff F (u := u) (v := v)
      (by rcases he_res with ⟨_, hn⟩ | hr; exact Or.inr hn; exact Or.inl hr) w
    rw [h_deg]
    ring

omit [Fintype W] in
lemma pathEdges_sum_deg {l : List W} {s t : W} (hl : l ≠ [])
    (hh : l.head? = some s) (hlast : l.getLast? = some t) (w : W) :
    ((pathEdges l).map (fun e => (if w = e.1 then (1 : ℤ) else 0) -
      (if w = e.2 then (1 : ℤ) else 0))).sum =
    (if w = s then 1 else 0) - (if w = t then 1 else 0) := by
  induction l generalizing s with
  | nil => exact absurd rfl hl
  | cons a t' ih =>
    cases t' with
    | nil =>
      simp only [List.head?, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hh hlast
      simp [pathEdges]
    | cons b t'' =>
      simp only [List.head?, Option.some.injEq] at hh
      subst hh
      have hlast' : (b :: t'').getLast? = some t := by simpa using hlast
      have h_ih := ih (s := b) (List.cons_ne_nil _ _) rfl hlast'
      simp only [pathEdges, List.map_cons, List.sum_cons, h_ih]
      ring

omit [Fintype W] in
lemma augmentFlow_spec {cap : W → W → Bool} {src dst : W} {F : Finset (W × W)}
    (hF : ValidFlow cap src dst F) (hst : src ≠ dst)
    {p : List W} (hp : p ≠ []) (hph : p.head? = some src) (hpl : p.getLast? = some dst)
    (hpnd : p.Nodup) (hpc : p.IsChain (resAdj cap F)) :
    let F' := (pathEdges p).foldl augmentStep F
    ValidFlow cap src dst F' ∧ flowVal src F' = flowVal src F + 1 := by
  have h_fold := augment_foldl_spec (pathEdges p) F (pathEdges_nodup hpnd)
    (fun e he hrev => pathEdges_no_rev hpnd he hrev)
    (fun e he => pathEdges_subset_rel hpc he) hF.cap_ok
  refine ⟨⟨h_fold.1, fun w hws hwd => ?_⟩, ?_⟩
  · have h_deg := h_fold.2 w
    rw [pathEdges_sum_deg hp hph hpl w] at h_deg
    simp only [hws, hwd, ↓reduceIte, sub_self, add_zero] at h_deg
    rw [hF.conserv w hws hwd, sub_self] at h_deg
    omega
  · have h_deg := h_fold.2 src
    rw [pathEdges_sum_deg hp hph hpl src] at h_deg
    simp only [↓reduceIte, hst] at h_deg
    simpa [flowVal] using h_deg

lemma flowVal_le_cap {cap : W → W → Bool} {src dst : W} {F : Finset (W × W)}
    (hF : ValidFlow cap src dst F) (hst : src ≠ dst) :
    flowVal src F ≤ ((Finset.univ.filter (fun e : W × W => cap e.1 e.2 = true)).card : ℤ) := by
  have h_cut := flowVal_eq_cut hF (R := {src}) (Finset.mem_singleton_self src)
    (by simp [hst.symm])
  have h_sub : F.filter (fun e => e.1 ∈ ({src} : Finset W) ∧ e.2 ∉ ({src} : Finset W)) ⊆
      Finset.univ.filter (fun e : W × W => cap e.1 e.2 = true) := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hF.cap_ok e (Finset.mem_filter.mp he).1
  have h_le := Finset.card_le_card h_sub
  omega

/-- **0-1 Max-Flow Min-Cut Theorem**:
    Given `cap : W → W → Bool` and `src ≠ dst`, there exist a valid 0-1 flow `F`
    and an `src`-`dst` cut `R` (`src ∈ R`, `dst ∉ R`) whose cut capacity equals `flowVal src F`. -/
theorem max_flow_min_cut (cap : W → W → Bool) {src dst : W} (hst : src ≠ dst) :
    ∃ (F : Finset (W × W)) (R : Finset W),
      ValidFlow cap src dst F ∧ src ∈ R ∧ dst ∉ R ∧
      flowVal src F = ((Finset.univ.filter (fun e : W × W =>
        cap e.1 e.2 = true ∧ e.1 ∈ R ∧ e.2 ∉ R)).card : ℤ) := by
  let capCard := (Finset.univ.filter (fun e : W × W => cap e.1 e.2 = true)).card
  have h_aux : ∀ d : ℕ, ∀ F : Finset (W × W), ValidFlow cap src dst F →
      (capCard : ℤ) - flowVal src F ≤ d →
      ∃ (F' : Finset (W × W)) (R : Finset W),
        ValidFlow cap src dst F' ∧ src ∈ R ∧ dst ∉ R ∧
        flowVal src F' = ((Finset.univ.filter (fun e : W × W =>
          cap e.1 e.2 = true ∧ e.1 ∈ R ∧ e.2 ∉ R)).card : ℤ) := by
    intro d
    induction d with
    | zero =>
      intro F hF hd
      by_cases h_path : ∃ l : List W, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some dst ∧
          l.IsChain (resAdj cap F)
      · obtain ⟨p, hp, hph, hpl, hpnd, hpc⟩ := exists_nodup_path_of_chain h_path
        obtain ⟨hF', hval'⟩ := augmentFlow_spec hF hst hp hph hpl hpnd hpc
        have hle := flowVal_le_cap hF' hst
        omega
      · let R : Finset W := Finset.univ.filter (fun w =>
          ∃ l : List W, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some w ∧
            l.IsChain (resAdj cap F))
        have hsrc : src ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, [src], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩
        have hdst : dst ∉ R := fun h => h_path (Finset.mem_filter.mp h).2
        refine ⟨F, R, hF, hsrc, hdst, ?_⟩
        rw [flowVal_eq_cut hF hsrc hdst]
        have h_no_res : ∀ u ∈ R, ∀ v ∉ R, ¬ resAdj cap F u v := by
          intro u hu v hv hres
          apply hv
          obtain ⟨l, hl, hh, hlast, hc⟩ := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l ++ [v], by simp [hl], ?_, ?_, ?_⟩
          · cases l with
            | nil => exact absurd rfl hl
            | cons a t => simpa using hh
          · simp
          · refine List.IsChain.append hc (List.isChain_singleton v) ?_
            intro a ha b hb
            rw [hlast] at ha
            simp only [Option.mem_def, Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst ha hb
            exact hres
        have h_back : F.filter (fun e => e.1 ∉ R ∧ e.2 ∈ R) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨u, v⟩ he ⟨hu, hv⟩
          exact h_no_res v hv u hu (Or.inr he)
        have h_fwd : F.filter (fun e => e.1 ∈ R ∧ e.2 ∉ R) =
            Finset.univ.filter (fun e : W × W => cap e.1 e.2 = true ∧ e.1 ∈ R ∧ e.2 ∉ R) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he, hu, hv⟩
            exact ⟨hF.cap_ok _ he, hu, hv⟩
          · rintro ⟨hc, hu, hv⟩
            refine ⟨?_, hu, hv⟩
            by_contra hne
            exact h_no_res u hu v hv (Or.inl ⟨hc, hne⟩)
        rw [h_back, h_fwd, Finset.card_empty, Nat.cast_zero, sub_zero]
    | succ d ih =>
      intro F hF hd
      by_cases h_path : ∃ l : List W, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some dst ∧
          l.IsChain (resAdj cap F)
      · obtain ⟨p, hp, hph, hpl, hpnd, hpc⟩ := exists_nodup_path_of_chain h_path
        obtain ⟨hF', hval'⟩ := augmentFlow_spec hF hst hp hph hpl hpnd hpc
        exact ih _ hF' (by omega)
      · let R : Finset W := Finset.univ.filter (fun w =>
          ∃ l : List W, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some w ∧
            l.IsChain (resAdj cap F))
        have hsrc : src ∈ R := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, [src], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩
        have hdst : dst ∉ R := fun h => h_path (Finset.mem_filter.mp h).2
        refine ⟨F, R, hF, hsrc, hdst, ?_⟩
        rw [flowVal_eq_cut hF hsrc hdst]
        have h_no_res : ∀ u ∈ R, ∀ v ∉ R, ¬ resAdj cap F u v := by
          intro u hu v hv hres
          apply hv
          obtain ⟨l, hl, hh, hlast, hc⟩ := (Finset.mem_filter.mp hu).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l ++ [v], by simp [hl], ?_, ?_, ?_⟩
          · cases l with
            | nil => exact absurd rfl hl
            | cons a t => simpa using hh
          · simp
          · refine List.IsChain.append hc (List.isChain_singleton v) ?_
            intro a ha b hb
            rw [hlast] at ha
            simp only [Option.mem_def, Option.some.injEq] at ha
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
            subst ha hb
            exact hres
        have h_back : F.filter (fun e => e.1 ∉ R ∧ e.2 ∈ R) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ⟨u, v⟩ he ⟨hu, hv⟩
          exact h_no_res v hv u hu (Or.inr he)
        have h_fwd : F.filter (fun e => e.1 ∈ R ∧ e.2 ∉ R) =
            Finset.univ.filter (fun e : W × W => cap e.1 e.2 = true ∧ e.1 ∈ R ∧ e.2 ∉ R) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨he, hu, hv⟩
            exact ⟨hF.cap_ok _ he, hu, hv⟩
          · rintro ⟨hc, hu, hv⟩
            refine ⟨?_, hu, hv⟩
            by_contra hne
            exact h_no_res u hu v hv (Or.inl ⟨hc, hne⟩)
        rw [h_back, h_fwd, Finset.card_empty, Nat.cast_zero, sub_zero]
  have h0 : ValidFlow cap src dst ∅ := ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ => by simp⟩
  exact h_aux capCard ∅ h0 (by simp [flowVal])

/-- Remove antiparallel edge pairs from a valid flow without changing its value. -/
lemma cancel_antiparallel {cap : W → W → Bool} {src dst : W} {F : Finset (W × W)}
    (hF : ValidFlow cap src dst F) :
    ∃ F' ⊆ F, ValidFlow cap src dst F' ∧ flowVal src F' = flowVal src F ∧
      (∀ u v, ¬ ((u, v) ∈ F' ∧ (v, u) ∈ F')) := by
  have h_aux : ∀ n : ℕ, ∀ F : Finset (W × W), F.card ≤ n → ValidFlow cap src dst F →
      ∃ F' ⊆ F, ValidFlow cap src dst F' ∧ flowVal src F' = flowVal src F ∧
        (∀ u v, ¬ ((u, v) ∈ F' ∧ (v, u) ∈ F')) := by
    intro n
    induction n with
    | zero =>
      intro F hcard hF
      have h_empty : F = ∅ := Finset.card_eq_zero.mp (by omega)
      subst h_empty
      exact ⟨∅, Finset.Subset.rfl, hF, rfl, fun _ _ h => absurd h.1 (Finset.notMem_empty _)⟩
    | succ n ih =>
      intro F hcard hF
      by_cases hanti : ∀ u v, ¬ ((u, v) ∈ F ∧ (v, u) ∈ F)
      · exact ⟨F, Finset.Subset.rfl, hF, rfl, hanti⟩
      · push Not at hanti
        obtain ⟨u, v, huv, hvu⟩ := hanti
        have h_erase_card : ∀ (S : Finset (W × W)) (a : W × W) (p : W × W → Prop)
            [DecidablePred p],
            ((S.erase a).filter p).card = (S.filter p).card - if a ∈ S ∧ p a then 1 else 0 := by
          intro S a p _
          rw [filter_erase_eq]
          split_ifs with h
          · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr h)
          · rw [Finset.erase_eq_self.mpr (by simpa [Finset.mem_filter] using h), Nat.sub_zero]
        by_cases huv_eq : u = v
        · subst huv_eq
          let F₁ := F.erase (u, u)
          have h_deg : ∀ w, (F₁.filter (·.1 = w)).card =
              (F.filter (·.1 = w)).card - if w = u then 1 else 0 := by
            intro w
            rw [h_erase_card F (u, u) (·.1 = w)]
            simp [huv, eq_comm]
          have h_deg2 : ∀ w, (F₁.filter (·.2 = w)).card =
              (F.filter (·.2 = w)).card - if w = u then 1 else 0 := by
            intro w
            rw [h_erase_card F (u, u) (·.2 = w)]
            simp [huv, eq_comm]
          have hF₁ : ValidFlow cap src dst F₁ := by
            refine ⟨fun e he => hF.cap_ok e (Finset.mem_of_mem_erase he), fun w hws hwd => ?_⟩
            rw [h_deg, h_deg2, hF.conserv w hws hwd]
          have hval₁ : flowVal src F₁ = flowVal src F := by
            simp only [flowVal, h_deg, h_deg2]
            by_cases hsu : src = u
            · subst hsu
              have h1 : 1 ≤ (F.filter (·.1 = src)).card :=
                Finset.card_pos.mpr ⟨(src, src), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
              have h2 : 1 ≤ (F.filter (·.2 = src)).card :=
                Finset.card_pos.mpr ⟨(src, src), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
              simp only [↓reduceIte, Int.ofNat_sub h1, Int.ofNat_sub h2]
              ring
            · simp [hsu]
          have hcard₁ : F₁.card ≤ n := by
            have := Finset.card_erase_lt_of_mem huv
            dsimp [F₁]; omega
          obtain ⟨F', hsub, hF', hval', hanti'⟩ := ih F₁ hcard₁ hF₁
          exact ⟨F', hsub.trans (Finset.erase_subset _ _), hF', hval'.trans hval₁, hanti'⟩
        · let F₁ := (F.erase (u, v)).erase (v, u)
          have hvu_mem : (v, u) ∈ F.erase (u, v) :=
            Finset.mem_erase.mpr ⟨fun h => huv_eq (Prod.ext_iff.mp h).2, hvu⟩
          have h_deg : ∀ w, (F₁.filter (·.1 = w)).card =
              (F.filter (·.1 = w)).card - (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
            intro w
            rw [h_erase_card (F.erase (u, v)) (v, u) (·.1 = w), h_erase_card F (u, v) (·.1 = w)]
            simp [huv, hvu_mem, eq_comm]
          have h_deg2 : ∀ w, (F₁.filter (·.2 = w)).card =
              (F.filter (·.2 = w)).card - (if w = u then 1 else 0) - (if w = v then 1 else 0) := by
            intro w
            rw [h_erase_card (F.erase (u, v)) (v, u) (·.2 = w), h_erase_card F (u, v) (·.2 = w)]
            simp [huv, hvu_mem, eq_comm]
            omega
          have hF₁ : ValidFlow cap src dst F₁ := by
            refine ⟨fun e he => hF.cap_ok e (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)),
              fun w hws hwd => ?_⟩
            rw [h_deg, h_deg2, hF.conserv w hws hwd]
          have hval₁ : flowVal src F₁ = flowVal src F := by
            simp only [flowVal, h_deg, h_deg2]
            by_cases hsu : src = u <;> by_cases hsv : src = v
            · exact absurd (hsu.symm.trans hsv) huv_eq
            · subst hsu
              have h1 : 1 ≤ (F.filter (·.1 = src)).card :=
                Finset.card_pos.mpr ⟨(src, v), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
              have h2 : 1 ≤ (F.filter (·.2 = src)).card :=
                Finset.card_pos.mpr ⟨(v, src), Finset.mem_filter.mpr ⟨hvu, rfl⟩⟩
              simp only [↓reduceIte, hsv, Nat.sub_zero, Int.ofNat_sub h1, Int.ofNat_sub h2]
              push_cast; ring
            · subst hsv
              have h1 : 1 ≤ (F.filter (·.1 = src)).card :=
                Finset.card_pos.mpr ⟨(src, u), Finset.mem_filter.mpr ⟨hvu, rfl⟩⟩
              have h2 : 1 ≤ (F.filter (·.2 = src)).card :=
                Finset.card_pos.mpr ⟨(u, src), Finset.mem_filter.mpr ⟨huv, rfl⟩⟩
              simp only [hsu, ↓reduceIte, Nat.sub_zero, Int.ofNat_sub h1, Int.ofNat_sub h2]
              push_cast; ring
            · simp [hsu, hsv]
          have hcard₁ : F₁.card ≤ n := by
            have hlt1 : (F.erase (u, v)).card < F.card := Finset.card_erase_lt_of_mem huv
            have hle2 : F₁.card ≤ (F.erase (u, v)).card := Finset.card_erase_le
            omega
          obtain ⟨F', hsub, hF', hval', hanti'⟩ := ih F₁ hcard₁ hF₁
          exact ⟨F', hsub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)),
            hF', hval'.trans hval₁, hanti'⟩
  exact h_aux F.card F le_rfl hF

/-- Decompose a valid 0-1 flow of value `k` into `k` edge-disjoint `Nodup` `src`-`dst` paths. -/
lemma flow_decompose {cap : W → W → Bool} {src dst : W} (hst : src ≠ dst) :
    ∀ (k : ℕ) (F : Finset (W × W)), ValidFlow cap src dst F → flowVal src F = k →
      ∃ P : Finset (List W), P.card = k ∧
        (∀ l ∈ P, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some dst ∧
          l.Nodup ∧ (∀ e ∈ pathEdges l, e ∈ F)) ∧
        (∀ l₁ ∈ P, ∀ l₂ ∈ P, l₁ ≠ l₂ →
          ∀ e ∈ pathEdges l₁, e ∉ pathEdges l₂) := by
  intro k
  induction k with
  | zero =>
    intro F _ _
    exact ⟨∅, rfl, fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _)⟩
  | succ k ih =>
    intro F hF hval
    have h_reach : ∃ l : List W, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some dst ∧
        l.IsChain (fun a b => (a, b) ∈ F) := by
      let R : Finset W := Finset.univ.filter (fun w =>
        ∃ l : List W, l ≠ [] ∧ l.head? = some src ∧ l.getLast? = some w ∧
          l.IsChain (fun a b => (a, b) ∈ F))
      have hsrc : src ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, [src], List.cons_ne_nil _ _, rfl, rfl, List.isChain_singleton _⟩
      by_contra hdst_n
      have hdst : dst ∉ R := fun h => hdst_n (Finset.mem_filter.mp h).2
      have h_cut := flowVal_eq_cut hF hsrc hdst
      have h_fwd : F.filter (fun e => e.1 ∈ R ∧ e.2 ∉ R) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ⟨u, v⟩ he ⟨hu, hv⟩
        apply hv
        obtain ⟨l, hl, hh, hlast, hc⟩ := (Finset.mem_filter.mp hu).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, l ++ [v], by simp [hl], ?_, ?_, ?_⟩
        · cases l with
          | nil => exact absurd rfl hl
          | cons a t => simpa using hh
        · simp
        · refine List.IsChain.append hc (List.isChain_singleton v) ?_
          intro a ha b hb
          rw [hlast] at ha
          simp only [Option.mem_def, Option.some.injEq] at ha
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
          subst ha hb
          exact he
      rw [h_fwd, Finset.card_empty, Nat.cast_zero, zero_sub, hval] at h_cut
      omega
    obtain ⟨p, hp, hph, hpl, hpnd, hpc⟩ := exists_nodup_path_of_chain h_reach
    let F' := F \ (pathEdges p).toFinset
    have hF'_cap : ∀ e ∈ F', cap e.1 e.2 = true := fun e he => hF.cap_ok e (Finset.sdiff_subset he)
    have hp_sub : (pathEdges p).toFinset ⊆ F := by
      intro e he
      exact pathEdges_subset_rel hpc (List.mem_toFinset.mp he)
    have h_deg_out : ∀ w, (F'.filter (·.1 = w)).card =
        (F.filter (·.1 = w)).card - if w ∈ p ∧ w ≠ dst then 1 else 0 := by
      intro w
      rw [← pathEdges_out_count hpnd hp hph hpl w]
      have h_disj : Disjoint (F'.filter (·.1 = w)) ((pathEdges p).toFinset.filter (·.1 = w)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
      have h_union : F'.filter (·.1 = w) ∪ (pathEdges p).toFinset.filter (·.1 = w) =
          F.filter (·.1 = w) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, F', Finset.mem_sdiff]
        constructor
        · rintro (⟨⟨heF, _⟩, hw⟩ | ⟨heP, hw⟩)
          · exact ⟨heF, hw⟩
          · exact ⟨hp_sub heP, hw⟩
        · rintro ⟨heF, hw⟩
          by_cases heP : e ∈ (pathEdges p).toFinset
          · exact Or.inr ⟨heP, hw⟩
          · exact Or.inl ⟨⟨heF, heP⟩, hw⟩
      have h_card := Finset.card_union_of_disjoint h_disj
      rw [h_union] at h_card
      omega
    have h_deg_in : ∀ w, (F'.filter (·.2 = w)).card =
        (F.filter (·.2 = w)).card - if w ∈ p ∧ w ≠ src then 1 else 0 := by
      intro w
      rw [← pathEdges_in_count hpnd hp hph hpl w]
      have h_disj : Disjoint (F'.filter (·.2 = w)) ((pathEdges p).toFinset.filter (·.2 = w)) := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he1).1).2 (Finset.mem_filter.mp he2).1
      have h_union : F'.filter (·.2 = w) ∪ (pathEdges p).toFinset.filter (·.2 = w) =
          F.filter (·.2 = w) := by
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, F', Finset.mem_sdiff]
        constructor
        · rintro (⟨⟨heF, _⟩, hw⟩ | ⟨heP, hw⟩)
          · exact ⟨heF, hw⟩
          · exact ⟨hp_sub heP, hw⟩
        · rintro ⟨heF, hw⟩
          by_cases heP : e ∈ (pathEdges p).toFinset
          · exact Or.inr ⟨heP, hw⟩
          · exact Or.inl ⟨⟨heF, heP⟩, hw⟩
      have h_card := Finset.card_union_of_disjoint h_disj
      rw [h_union] at h_card
      omega
    have hF' : ValidFlow cap src dst F' := by
      refine ⟨hF'_cap, fun w hws hwd => ?_⟩
      rw [h_deg_out w, h_deg_in w, hF.conserv w hws hwd]
      simp [hws, hwd]
    have hval' : flowVal src F' = k := by
      have hsrc_mem : src ∈ p := by
        cases p with
        | nil => exact absurd rfl hp
        | cons a _ =>
          simp only [List.head?, Option.some.injEq] at hph
          simp [hph]
      have h1 : 1 ≤ (F.filter (·.1 = src)).card := by
        have h_nonempty : ((pathEdges p).toFinset.filter (·.1 = src)).card = 1 := by
          rw [pathEdges_out_count hpnd hp hph hpl src]
          simp [hsrc_mem, hst]
        have h_sub : (pathEdges p).toFinset.filter (·.1 = src) ⊆ F.filter (·.1 = src) :=
          Finset.filter_subset_filter _ hp_sub
        have := Finset.card_le_card h_sub
        omega
      simp only [flowVal, h_deg_out src, h_deg_in src, hsrc_mem, hst, ne_eq, not_true_eq_false,
        and_false, ↓reduceIte, Nat.sub_zero, and_self, not_false_eq_true]
      rw [Int.ofNat_sub h1]
      simp only [flowVal] at hval
      omega
    obtain ⟨P', hP'_card, hP'_ok, hP'_disj⟩ := ih F' hF' hval'
    have hp_not_mem : p ∉ P' := by
      intro hmem
      have hk_pos : 0 < (pathEdges p).length := by
        cases p with
        | nil => exact absurd rfl hp
        | cons a t =>
          cases t with
          | nil =>
            simp only [List.head?, Option.some.injEq] at hph
            simp only [List.getLast?_singleton, Option.some.injEq] at hpl
            exact absurd (hph.symm.trans hpl) hst
          | cons b t' => simp [pathEdges]
      obtain ⟨e, he⟩ := List.exists_mem_of_length_pos hk_pos
      have heF' := (hP'_ok p hmem).2.2.2.2 e he
      exact (Finset.mem_sdiff.mp heF').2 (List.mem_toFinset.mpr he)
    refine ⟨insert p P', by rw [Finset.card_insert_of_notMem hp_not_mem, hP'_card], ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl'
      · exact ⟨hp, hph, hpl, hpnd, fun e he => hp_sub (List.mem_toFinset.mpr he)⟩
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hP'_ok l hl'
        exact ⟨h1, h2, h3, h4, fun e he => Finset.sdiff_subset (h5 e he)⟩
    · intro l₁ hl₁ l₂ hl₂ hne e he1 he2
      rcases Finset.mem_insert.mp hl₁ with rfl | hl₁' <;>
        rcases Finset.mem_insert.mp hl₂ with rfl | hl₂'
      · exact absurd rfl hne
      · exact (Finset.mem_sdiff.mp ((hP'_ok l₂ hl₂').2.2.2.2 e he2)).2 (List.mem_toFinset.mpr he1)
      · exact (Finset.mem_sdiff.mp ((hP'_ok l₁ hl₁').2.2.2.2 e he1)).2 (List.mem_toFinset.mpr he2)
      · exact hP'_disj l₁ hl₁' l₂ hl₂' hne e he1 he2

end MaxFlowMinCut

section MengerEdge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A simple `s`-`t` path in `G`. -/
def IsSTPath (G : SimpleGraph V) (s t : V) (l : List V) : Prop :=
  l ≠ [] ∧ l.head? = some s ∧ l.getLast? = some t ∧ l.Nodup ∧ l.IsChain G.Adj

/-- Undirected edges of a path `l` as a `Finset (Sym2 V)`. -/
def undirEdges (l : List V) : Finset (Sym2 V) :=
  (pathEdges l).toFinset.image (fun e => s(e.1, e.2))

/-- A family of `s`-`t` paths is pairwise edge-disjoint. -/
def EdgeDisjointPaths (G : SimpleGraph V) (s t : V) (P : Finset (List V)) : Prop :=
  (∀ l ∈ P, IsSTPath G s t l) ∧
  (∀ l₁ ∈ P, ∀ l₂ ∈ P, l₁ ≠ l₂ → Disjoint (undirEdges l₁) (undirEdges l₂))

/-- An `s`-`t` edge cut in `G`: a subset of `G.edgeSet` hitting every `s`-`t` path. -/
def IsSTEdgeCut (G : SimpleGraph V) (s t : V) (C : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ C, e ∈ G.edgeSet) ∧ ∀ l, IsSTPath G s t l → ∃ e ∈ C, e ∈ undirEdges l

omit [Fintype V] in
lemma exists_cross_edge_of_chain {l : List V} {R : Finset V} {s t : V}
    (hl : l ≠ []) (hh : l.head? = some s) (hlast : l.getLast? = some t)
    (hs : s ∈ R) (ht : t ∉ R) :
    ∃ e ∈ pathEdges l, e.1 ∈ R ∧ e.2 ∉ R := by
  induction l generalizing s with
  | nil => exact absurd rfl hl
  | cons a t' ih =>
    cases t' with
    | nil =>
      simp only [List.head?, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hh hlast
      exact absurd hs ht
    | cons b t'' =>
      simp only [List.head?, Option.some.injEq] at hh
      subst hh
      by_cases hb : b ∈ R
      · have hlast' : (b :: t'').getLast? = some t := by simpa using hlast
        obtain ⟨e, he, h1, h2⟩ := ih (List.cons_ne_nil _ _) rfl hlast' hb
        exact ⟨e, by simp [pathEdges, he], h1, h2⟩
      · exact ⟨(a, b), by simp [pathEdges], hs, hb⟩

omit [Fintype V] in
/-- **Weak Duality (Edge Version)**:
    Any family of edge-disjoint `s`-`t` paths has cardinality at most any `s`-`t` edge cut. -/
theorem menger_edge_weak_duality (G : SimpleGraph V) {s t : V}
    {P : Finset (List V)} {C : Finset (Sym2 V)}
    (hP : EdgeDisjointPaths G s t P) (hC : IsSTEdgeCut G s t C) :
    P.card ≤ C.card := by
  have h_ex : ∀ l ∈ P, ∃ e ∈ C, e ∈ undirEdges l :=
    fun l hl => hC.2 l (hP.1 l hl)
  choose f hfC hf_in using fun l (hl : l ∈ P) => h_ex l hl
  have h_inj : ∀ l₁ ∈ P, ∀ l₂ ∈ P, ∀ (hl₁ : l₁ ∈ P) (hl₂ : l₂ ∈ P),
      f l₁ hl₁ = f l₂ hl₂ → l₁ = l₂ := by
    intro l₁ _ l₂ _ hl₁ hl₂ heq
    by_contra hne
    have hdisj := hP.2 l₁ hl₁ l₂ hl₂ hne
    have h1 := hf_in l₁ hl₁
    have h2 := heq ▸ hf_in l₂ hl₂
    exact Finset.disjoint_left.mp hdisj h1 h2
  refine Finset.card_le_card_of_injOn (fun l => if hl : l ∈ P then f l hl else s(s, s))
    (fun l hl => by
      simp only [Finset.mem_coe.mp hl, ↓reduceDIte]
      exact hfC l (Finset.mem_coe.mp hl))
    (fun l₁ hl₁ l₂ hl₂ heq => by
      simp only [Finset.mem_coe.mp hl₁, Finset.mem_coe.mp hl₂, ↓reduceDIte] at heq
      exact h_inj l₁ (Finset.mem_coe.mp hl₁) l₂ (Finset.mem_coe.mp hl₂)
        (Finset.mem_coe.mp hl₁) (Finset.mem_coe.mp hl₂) heq)

/-- **Menger's Theorem (Edge Version, `Q928813`)**:
    For any finite simple graph `G` and distinct vertices `s ≠ t`, there exists `k : ℕ`
    together with `k` pairwise edge-disjoint `s`-`t` paths and an `s`-`t` edge cut of size `k`. -/
theorem menger_edge (G : SimpleGraph V) {s t : V} (hst : s ≠ t) :
    ∃ (k : ℕ) (P : Finset (List V)) (C : Finset (Sym2 V)),
      EdgeDisjointPaths G s t P ∧ IsSTEdgeCut G s t C ∧ P.card = k ∧ C.card = k := by
  let cap : V → V → Bool := fun u v => decide (G.Adj u v)
  obtain ⟨F₀, R, hF₀, hsR, htR, hval₀⟩ := max_flow_min_cut cap hst
  obtain ⟨F, _, hF, hval, hanti⟩ := cancel_antiparallel hF₀
  let cutPairs := Finset.univ.filter (fun e : V × V => cap e.1 e.2 = true ∧ e.1 ∈ R ∧ e.2 ∉ R)
  let k := cutPairs.card
  have hval_k : flowVal s F = (k : ℤ) := by rw [hval, hval₀]
  obtain ⟨P, hP_card, hP_ok, hP_disj⟩ := flow_decompose hst k F hF hval_k
  let C : Finset (Sym2 V) := cutPairs.image (fun e => s(e.1, e.2))
  have hP_edge : EdgeDisjointPaths G s t P := by
    refine ⟨?_, ?_⟩
    · intro l hl
      obtain ⟨h1, h2, h3, h4, h5⟩ := hP_ok l hl
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [List.isChain_iff_getElem]
      intro i hi
      have he : (l[i], l[i + 1]) ∈ F := h5 _ (mem_pathEdges_iff.mpr ⟨i, hi, rfl⟩)
      simpa [cap] using hF.cap_ok _ he
    · intro l₁ hl₁ l₂ hl₂ hne
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [undirEdges, Finset.mem_image, List.mem_toFinset] at he1 he2
      obtain ⟨e₁, he₁_in, rfl⟩ := he1
      obtain ⟨e₂, he₂_in, heq⟩ := he2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he_eq : e₁ = e₂ := Prod.ext h1.symm h2.symm
        exact hP_disj l₁ hl₁ l₂ hl₂ hne e₁ he₁_in (he_eq ▸ he₂_in)
      · have hF1 : (e₁.1, e₁.2) ∈ F := (hP_ok l₁ hl₁).2.2.2.2 e₁ he₁_in
        have hF2 : (e₁.2, e₁.1) ∈ F := by
          have := (hP_ok l₂ hl₂).2.2.2.2 e₂ he₂_in
          have he2_eq : e₂ = (e₁.2, e₁.1) := Prod.ext h1 h2
          exact he2_eq ▸ this
        exact hanti e₁.1 e₁.2 ⟨hF1, hF2⟩
  have hC_cut : IsSTEdgeCut G s t C := by
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [C, cutPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, cap,
        decide_eq_true_eq] at he
      obtain ⟨⟨u, v⟩, ⟨hadj, _, _⟩, rfl⟩ := he
      exact hadj
    · intro l hl
      obtain ⟨e, he_in, h1, h2⟩ := exists_cross_edge_of_chain hl.1 hl.2.1 hl.2.2.1 hsR htR
      refine ⟨s(e.1, e.2), ?_, ?_⟩
      · simp only [C, cutPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, cap,
          decide_eq_true_eq]
        refine ⟨e, ⟨?_, h1, h2⟩, rfl⟩
        exact pathEdges_subset_rel hl.2.2.2.2 he_in
      · simp only [undirEdges, Finset.mem_image, List.mem_toFinset]
        exact ⟨e, he_in, rfl⟩
  have hC_le : C.card ≤ k := Finset.card_image_le
  have h_weak := menger_edge_weak_duality G hP_edge hC_cut
  exact ⟨k, P, C, hP_edge, hC_cut, hP_card, by omega⟩

end MengerEdge

section MengerVertex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Two `s`-`t` paths are internally vertex-disjoint if they share no vertex outside `{s, t}`. -/
def InternallyDisjoint (s t : V) (l₁ l₂ : List V) : Prop :=
  ∀ x, x ≠ s → x ≠ t → x ∈ l₁ → x ∉ l₂

/-- A family of `s`-`t` paths is pairwise internally vertex-disjoint. -/
def InternallyDisjointPaths (G : SimpleGraph V) (s t : V) (P : Finset (List V)) : Prop :=
  (∀ l ∈ P, IsSTPath G s t l) ∧
  (∀ l₁ ∈ P, ∀ l₂ ∈ P, l₁ ≠ l₂ → InternallyDisjoint s t l₁ l₂)

/-- An `s`-`t` vertex separator in `G`: `S ⊆ V \ {s, t}` hitting every `s`-`t` path. -/
def IsSTSeparator (G : SimpleGraph V) (s t : V) (S : Finset V) : Prop :=
  s ∉ S ∧ t ∉ S ∧ ∀ l, IsSTPath G s t l → ∃ v ∈ l, v ∈ S

omit [Fintype V] in
/-- **Weak Duality (Vertex Version)**:
    Any family of internally vertex-disjoint `s`-`t` paths has cardinality at most
    any `s`-`t` vertex separator. -/
theorem menger_vertex_weak_duality (G : SimpleGraph V) {s t : V}
    {P : Finset (List V)} {S : Finset V}
    (hP : InternallyDisjointPaths G s t P) (hS : IsSTSeparator G s t S) :
    P.card ≤ S.card := by
  have h_ex : ∀ l ∈ P, ∃ v ∈ S, v ∈ l := fun l hl => by
    obtain ⟨v, hvl, hvS⟩ := hS.2.2 l (hP.1 l hl)
    exact ⟨v, hvS, hvl⟩
  choose f hfS hf_in using fun l (hl : l ∈ P) => h_ex l hl
  have h_inj : ∀ l₁ ∈ P, ∀ l₂ ∈ P, ∀ (hl₁ : l₁ ∈ P) (hl₂ : l₂ ∈ P),
      f l₁ hl₁ = f l₂ hl₂ → l₁ = l₂ := by
    intro l₁ _ l₂ _ hl₁ hl₂ heq
    by_contra hne
    have hdisj := hP.2 l₁ hl₁ l₂ hl₂ hne
    have hvs : f l₁ hl₁ ≠ s := fun h => hS.1 (h ▸ hfS l₁ hl₁)
    have hvt : f l₁ hl₁ ≠ t := fun h => hS.2.1 (h ▸ hfS l₁ hl₁)
    exact hdisj (f l₁ hl₁) hvs hvt (hf_in l₁ hl₁) (heq ▸ hf_in l₂ hl₂)
  refine Finset.card_le_card_of_injOn (fun l => if hl : l ∈ P then f l hl else s)
    (fun l hl => by
      simp only [Finset.mem_coe.mp hl, ↓reduceDIte]
      exact hfS l (Finset.mem_coe.mp hl))
    (fun l₁ hl₁ l₂ hl₂ heq => by
      simp only [Finset.mem_coe.mp hl₁, Finset.mem_coe.mp hl₂, ↓reduceDIte] at heq
      exact h_inj l₁ (Finset.mem_coe.mp hl₁) l₂ (Finset.mem_coe.mp hl₂)
        (Finset.mem_coe.mp hl₁) (Finset.mem_coe.mp hl₂) heq)

/-- Capacity function on the vertex-splitting digraph `V × Bool`
    (`false` = in-vertex, `true` = out-vertex). -/
noncomputable def vCap (G : SimpleGraph V) (s t : V) (a b : V × Bool) : Bool :=
  decide ((a.1 = b.1 ∧ a.1 ≠ s ∧ a.1 ≠ t ∧ a.2 = false ∧ b.2 = true) ∨
    (a.2 = true ∧ b.2 = false ∧ G.Adj a.1 b.1))

/-- Project a path in `V × Bool` ending at `(t, false)` to a path in `V`. -/
def projPath (t : V) (q : List (V × Bool)) : List V :=
  q.filterMap (fun wb => if wb.2 then some wb.1 else none) ++ [t]

omit [Fintype V] [DecidableEq V] in
lemma projPath_head {s t : V} {q : List (V × Bool)} (hh : q.head? = some (s, true)) :
    (projPath t q).head? = some s := by
  cases q with
  | nil => simp at hh
  | cons a rest =>
    simp only [List.head?, Option.some.injEq] at hh
    subst hh
    simp [projPath]

omit [Fintype V] [DecidableEq V] in
lemma projPath_getLast {t : V} (q : List (V × Bool)) :
    (projPath t q).getLast? = some t := by
  simp [projPath]

omit [Fintype V] in
lemma projPath_isChain {G : SimpleGraph V} {s t : V} :
    ∀ (q : List (V × Bool)), q ≠ [] → q.getLast? = some (t, false) →
      q.IsChain (fun a b => vCap G s t a b = true) →
      (projPath t q).IsChain G.Adj := by
  intro q
  match q with
  | [] => intro h; exact absurd rfl h
  | [(v, b)] =>
    intro _ hlast _
    simp only [List.getLast?_singleton, Option.some.injEq, Prod.ext_iff] at hlast
    rcases hlast with ⟨rfl, rfl⟩
    simp [projPath]
  | (u, true) :: (v, false) :: rest =>
    intro _ hlast hc
    have h_uv : G.Adj u v := by
      have := (List.isChain_cons_cons.mp hc).1
      simpa [vCap] using this
    cases rest with
    | nil =>
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq,
        Prod.ext_iff] at hlast
      rcases hlast with ⟨rfl, _⟩
      simp [projPath, h_uv]
    | cons wb rest' =>
      have h_vw : vCap G s t (v, false) wb = true :=
        (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
      simp only [vCap, decide_eq_true_eq] at h_vw
      rcases h_vw with ⟨h1, _, _, _, h5⟩ | ⟨h1, _⟩
      · have hwb : wb = (v, true) := Prod.ext h1.symm h5
        subst hwb
        have hlast' : ((v, true) :: rest').getLast? = some (t, false) := by simpa using hlast
        have hc' : ((v, true) :: rest').IsChain (fun a b => vCap G s t a b = true) :=
          (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).2
        have h_ih := projPath_isChain ((v, true) :: rest') (List.cons_ne_nil _ _) hlast' hc'
        have h_eq : projPath t ((u, true) :: (v, false) :: (v, true) :: rest') =
            u :: projPath t ((v, true) :: rest') := by
          simp [projPath]
        rw [h_eq]
        have h_head : (projPath t ((v, true) :: rest')).head? = some v := by simp [projPath]
        cases hp : projPath t ((v, true) :: rest') with
        | nil => simp [hp] at h_head
        | cons x xs =>
          rw [hp] at h_head h_ih
          simp only [List.head?, Option.some.injEq] at h_head
          subst h_head
          exact List.isChain_cons_cons.mpr ⟨h_uv, h_ih⟩
      · simp at h1
  | (u, true) :: (v, true) :: rest =>
    intro _ _ hc
    have := (List.isChain_cons_cons.mp hc).1
    simp [vCap] at this
  | (u, false) :: (v, b) :: rest =>
    intro _ hlast hc
    have h_uv := (List.isChain_cons_cons.mp hc).1
    simp only [vCap, decide_eq_true_eq] at h_uv
    rcases h_uv with ⟨h1, _, _, _, h5⟩ | ⟨h1, _⟩
    · have hvb : (v, b) = (u, true) := Prod.ext h1.symm h5
      rw [hvb] at hlast hc
      have hlast' : ((u, true) :: rest).getLast? = some (t, false) := by simpa using hlast
      have hc' : ((u, true) :: rest).IsChain (fun a b => vCap G s t a b = true) :=
        (List.isChain_cons_cons.mp hc).2
      have h_ih := projPath_isChain ((u, true) :: rest) (List.cons_ne_nil _ _) hlast' hc'
      have h_eq_list : projPath t ((u, false) :: (v, b) :: rest) = projPath t ((u, true) :: rest) := by
        rw [hvb]; simp [projPath]
      rw [h_eq_list]
      exact h_ih
    · simp at h1

/-- Lift a simple `s`-`t` path in `G` to a `vCap`-chain in `V × Bool`. -/
def liftPath (s : V) : List V → List (V × Bool)
  | [] => []
  | [v] => [(v, false)]
  | a :: b :: rest =>
    if a = s then (s, true) :: liftPath s (b :: rest)
    else (a, false) :: (a, true) :: liftPath s (b :: rest)

omit [Fintype V] in
lemma liftPath_spec (G : SimpleGraph V) {s t : V} (hst : s ≠ t) :
    ∀ (l : List V), l ≠ [] → l.head? = some s → l.getLast? = some t →
      l.Nodup → l.IsChain G.Adj →
      liftPath s l ≠ [] ∧ (liftPath s l).head? = some (s, true) ∧
      (liftPath s l).getLast? = some (t, false) ∧
      (liftPath s l).IsChain (fun a b => vCap G s t a b = true) ∧
      (∀ wb ∈ liftPath s l, wb.1 ∈ l) := by
  have h_aux : ∀ (l : List V) (u : V), l ≠ [] → l.head? = some u → l.getLast? = some t →
      (∀ w ∈ l.tail, w ≠ s) → l.Nodup → l.IsChain G.Adj →
      liftPath s l ≠ [] ∧
      (liftPath s l).head? = some (u, if u = s then true else false) ∧
      (liftPath s l).getLast? = some (t, false) ∧
      (liftPath s l).IsChain (fun a b => vCap G s t a b = true) ∧
      (∀ wb ∈ liftPath s l, wb.1 ∈ l) := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd rfl h
    | cons a rest ih =>
      intro u _ hh hlast htail hnd hc
      simp only [List.head?, Option.some.injEq] at hh
      subst hh
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlast
        subst hlast
        simp [liftPath, hst.symm]
      | cons b rest' =>
        have h_ab : G.Adj a b := (List.isChain_cons_cons.mp hc).1
        have h_bs : b ≠ s := htail b (by simp)
        have h_ih := ih b (List.cons_ne_nil _ _) rfl (by simpa using hlast)
          (fun w hw => htail w (List.mem_cons_of_mem b (by simpa using hw)))
          hnd.of_cons (List.isChain_cons_cons.mp hc).2
        rcases h_ih with ⟨h1, h2, h3, h4, h5⟩
        have h_head_next : (liftPath s (b :: rest')).head? = some (b, false) := by
          simpa [h_bs] using h2
        have h_step : ((a, true) :: liftPath s (b :: rest')).IsChain (fun p q => vCap G s t p q = true) := by
          cases h_lp : liftPath s (b :: rest') with
          | nil => exact absurd h_lp h1
          | cons y ys =>
            rw [h_lp] at h_head_next h4
            simp only [List.head?, Option.some.injEq] at h_head_next
            subst h_head_next
            refine List.isChain_cons_cons.mpr ⟨?_, h4⟩
            simp [vCap, h_ab]
        by_cases has : a = s
        · subst has
          simp only [liftPath, ↓reduceIte]
          refine ⟨List.cons_ne_nil _ _, rfl, ?_, h_step, ?_⟩
          · rw [List.getLast?_cons_of_ne_nil h1]; exact h3
          · intro wb hwb
            rcases List.mem_cons.mp hwb with rfl | hwb'
            · simp
            · exact List.mem_cons_of_mem _ (h5 wb hwb')
        · have hat : a ≠ t := by
            intro h_eq
            subst h_eq
            have ht_tail : a ∈ (b :: rest') := List.mem_of_getLast? (by simpa using hlast)
            exact (List.nodup_cons.mp hnd).1 ht_tail
          simp only [liftPath, has, ↓reduceIte]
          refine ⟨List.cons_ne_nil _ _, rfl, ?_, ?_, ?_⟩
          · rw [List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _),
              List.getLast?_cons_of_ne_nil h1]
            exact h3
          · refine List.isChain_cons_cons.mpr ⟨?_, h_step⟩
            simp [vCap, has, hat]
          · intro wb hwb
            rcases List.mem_cons.mp hwb with rfl | hwb'
            · simp
            · rcases List.mem_cons.mp hwb' with rfl | hwb''
              · simp
              · exact List.mem_cons_of_mem _ (h5 wb hwb'')
  intro l hl hh hlast hnd hc
  have htail : ∀ w ∈ l.tail, w ≠ s := by
    cases l with
    | nil => exact absurd rfl hl
    | cons a t' =>
      simp only [List.head?, Option.some.injEq] at hh
      subst hh
      intro w hw heq
      subst heq
      exact (List.nodup_cons.mp hnd).1 hw
  simpa using h_aux l s hl hh hlast htail hnd hc

/-- **Menger's Theorem (Vertex Version, `Q928813`)**:
    For any finite simple graph `G` and distinct non-adjacent vertices `s ≠ t`,
    there exists `k : ℕ` together with `k` pairwise internally vertex-disjoint
    `s`-`t` paths and an `s`-`t` vertex separator of size `k`. -/
theorem menger_vertex (G : SimpleGraph V) {s t : V} (hst : s ≠ t) (hnot : ¬ G.Adj s t) :
    ∃ (k : ℕ) (P : Finset (List V)) (S : Finset V),
      InternallyDisjointPaths G s t P ∧ IsSTSeparator G s t S ∧ P.card = k ∧ S.card = k := by
  let src : V × Bool := (s, true)
  let dst : V × Bool := (t, false)
  have hsd : src ≠ dst := by simp [src, dst]
  obtain ⟨F, R₀, hF, hsR₀, htR₀, hval₀⟩ := max_flow_min_cut (vCap G s t) hsd
  let cutPairs₀ := Finset.univ.filter (fun e : (V × Bool) × (V × Bool) =>
    vCap G s t e.1 e.2 = true ∧ e.1 ∈ R₀ ∧ e.2 ∉ R₀)
  let k := cutPairs₀.card
  have hval_k : flowVal src F = (k : ℤ) := hval₀
  obtain ⟨P_split, hP_card, hP_ok, hP_disj⟩ := flow_decompose hsd k F hF hval_k
  have hq_path : ∀ q ∈ P_split, IsSTPath G s t (projPath t q) := by
    intro q hq
    obtain ⟨hq_ne, hq_head, hq_last, hq_nd, hq_F⟩ := hP_ok q hq
    have hq_chain : q.IsChain (fun a b => vCap G s t a b = true) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      exact hF.cap_ok _ (hq_F _ (mem_pathEdges_iff.mpr ⟨i, hi, rfl⟩))
    have h_no_t_true : (t, true) ∉ q := by
      intro hmem
      rw [List.mem_iff_getElem] at hmem
      obtain ⟨i, hi, heq⟩ := hmem
      cases i with
      | zero =>
        have h_q0 : q[0] = (s, true) := by
          cases q with
          | nil => exact absurd rfl hq_ne
          | cons a _ => simpa using hq_head
        rw [h_q0] at heq
        exact hst (Prod.ext_iff.mp heq).1
      | succ i' =>
        have h_edge := List.isChain_iff_getElem.mp hq_chain i' (by omega)
        rw [heq] at h_edge
        simp only [vCap, decide_eq_true_eq] at h_edge
        rcases h_edge with ⟨h1, _, h3, _⟩ | ⟨_, h2, _⟩
        · exact h3 h1
        · simp at h2
    have h_fm_nd : (q.filterMap (fun wb => if wb.2 then some wb.1 else none)).Nodup := by
      refine List.Nodup.filterMap ?_ hq_nd
      intro a b v ha hb
      split_ifs at ha hb with ha2 hb2
      all_goals simp_all [Prod.ext_iff]
    have ht_not_fm : t ∉ q.filterMap (fun wb => if wb.2 then some wb.1 else none) := by
      intro hmem
      rw [List.mem_filterMap] at hmem
      obtain ⟨⟨v, b⟩, hv_mem, hvb⟩ := hmem
      split_ifs at hvb with hb
      · simp only [Option.some.injEq] at hvb
        subst hvb hb
        exact h_no_t_true hv_mem
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
      projPath_head hq_head, projPath_getLast q, ?_, projPath_isChain q hq_ne hq_last hq_chain⟩
    simp only [projPath]
    exact List.Nodup.append h_fm_nd (List.nodup_singleton t) (by simp [ht_not_fm])
  have hq_pred : ∀ q ∈ P_split, ∀ x : V, x ≠ s → x ≠ t → x ∈ projPath t q →
      ((x, false), (x, true)) ∈ pathEdges q := by
    intro q hq x hxs hxt hx_in
    obtain ⟨hq_ne, hq_head, _, _, hq_F⟩ := hP_ok q hq
    have hq_chain : q.IsChain (fun a b => vCap G s t a b = true) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      exact hF.cap_ok _ (hq_F _ (mem_pathEdges_iff.mpr ⟨i, hi, rfl⟩))
    simp only [projPath, List.mem_append, List.mem_singleton, List.mem_filterMap] at hx_in
    rcases hx_in with ⟨⟨v, b⟩, hv_mem, hvb⟩ | rfl
    · split_ifs at hvb with hb
      · simp only [Option.some.injEq] at hvb
        subst hvb hb
        rw [List.mem_iff_getElem] at hv_mem
        obtain ⟨i, hi, heq⟩ := hv_mem
        cases i with
        | zero =>
          have h_q0 : q[0] = (s, true) := by
            cases q with
            | nil => exact absurd rfl hq_ne
            | cons a _ => simpa using hq_head
          rw [h_q0] at heq
          exact absurd (Prod.ext_iff.mp heq).1 hxs.symm
        | succ i' =>
          have h_edge := List.isChain_iff_getElem.mp hq_chain i' (by omega)
          rw [heq] at h_edge
          simp only [vCap, decide_eq_true_eq] at h_edge
          rcases h_edge with ⟨h1, _, _, h4, _⟩ | ⟨_, h2, _⟩
          · have h_prev : q[i'] = (v, false) := Prod.ext h1 h4
            refine mem_pathEdges_iff.mpr ⟨i', hi, ?_⟩
            rw [h_prev, heq]
          · simp at h2
    · exact absurd rfl hxt
  let P := P_split.image (projPath t)
  have hP_int : InternallyDisjointPaths G s t P := by
    refine ⟨?_, ?_⟩
    · intro l hl
      rw [Finset.mem_image] at hl
      obtain ⟨q, hq, rfl⟩ := hl
      exact hq_path q hq
    · intro l₁ hl₁ l₂ hl₂ hne x hxs hxt hx1 hx2
      rw [Finset.mem_image] at hl₁ hl₂
      obtain ⟨q₁, hq₁, rfl⟩ := hl₁
      obtain ⟨q₂, hq₂, rfl⟩ := hl₂
      have hq_ne : q₁ ≠ q₂ := fun h => hne (congrArg _ h)
      have he1 := hq_pred q₁ hq₁ x hxs hxt hx1
      have he2 := hq_pred q₂ hq₂ x hxs hxt hx2
      exact hP_disj q₁ hq₁ q₂ hq₂ hq_ne ((x, false), (x, true)) he1 he2
  have hP_proj_inj : ∀ q₁ ∈ P_split, ∀ q₂ ∈ P_split,
      projPath t q₁ = projPath t q₂ → q₁ = q₂ := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h_st := hq_path q₁ hq₁
    have h_len3 : 3 ≤ (projPath t q₁).length := by
      by_contra hlt
      have h_le2 : (projPath t q₁).length ≤ 2 := by omega
      rcases h_st with ⟨h1, h2, h3, _, h5⟩
      cases hp : projPath t q₁ with
      | nil => exact h1 hp
      | cons a rest =>
        cases rest with
        | nil =>
          rw [hp] at h2 h3
          simp only [List.head?, Option.some.injEq] at h2
          simp only [List.getLast?_singleton, Option.some.injEq] at h3
          exact hst (h2.symm.trans h3)
        | cons b rest' =>
          cases rest' with
          | nil =>
            rw [hp] at h2 h3 h5
            simp only [List.head?, Option.some.injEq] at h2
            simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at h3
            subst h2 h3
            exact hnot (List.isChain_cons_cons.mp h5).1
          | cons c rest'' =>
            rw [hp] at h_le2
            simp at h_le2
    let x := (projPath t q₁)[1]'(by omega)
    have hx_in1 : x ∈ projPath t q₁ := List.getElem_mem _
    have hx_in2 : x ∈ projPath t q₂ := heq ▸ hx_in1
    have hxs : x ≠ s := by
      have h_nd := h_st.2.2.2.1
      have h_head : (projPath t q₁)[0]'(by omega) = s := by
        have h_opt : (projPath t q₁)[0]? = some s := by
          have := h_st.2.1
          revert this
          generalize projPath t q₁ = l
          rintro hl
          cases l <;> simp_all
        rw [List.getElem?_eq_getElem (by omega)] at h_opt
        exact Option.some.inj h_opt
      intro h_eq
      have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp h_nd)
        (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (h_eq.trans h_head.symm))
      omega
    have hxt : x ≠ t := by
      have h_nd := h_st.2.2.2.1
      have h_last : (projPath t q₁)[(projPath t q₁).length - 1]'(by omega) = t := by
        obtain ⟨ys, h_ys⟩ := List.getLast?_eq_some_iff.mp h_st.2.2.1
        have h_len_ys : ys.length = (projPath t q₁).length - 1 := by
          have := congrArg List.length h_ys
          simp at this; omega
        have h_opt := congrArg (fun xs => xs[(projPath t q₁).length - 1]?) h_ys
        rw [List.getElem?_eq_getElem (by omega)] at h_opt
        simp only [List.getElem?_append_right (by omega : ys.length ≤ (projPath t q₁).length - 1),
          h_len_ys, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h_opt
        exact h_opt
      intro h_eq
      have := Fin.mk.inj ((List.nodup_iff_injective_getElem.mp h_nd)
        (a₁ := ⟨1, by omega⟩) (a₂ := ⟨(projPath t q₁).length - 1, by omega⟩) (h_eq.trans h_last.symm))
      omega
    by_contra hq_ne
    exact hP_disj q₁ hq₁ q₂ hq₂ hq_ne ((x, false), (x, true))
      (hq_pred q₁ hq₁ x hxs hxt hx_in1) (hq_pred q₂ hq₂ x hxs hxt hx_in2)
  have hP_card_eq : P.card = k := by
    rw [← hP_card]
    exact Finset.card_image_of_injOn hP_proj_inj
  let R : Finset (V × Bool) := insert (s, false) (R₀.erase (t, true))
  have hsR : src ∈ R := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [src, hst], hsR₀⟩)
  have htR : dst ∉ R := by
    simp only [R, Finset.mem_insert, Finset.mem_erase, dst, Prod.ext_iff]
    rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact hst h.symm
    · exact htR₀ h
  let cutPairs := Finset.univ.filter (fun e : (V × Bool) × (V × Bool) =>
    vCap G s t e.1 e.2 = true ∧ e.1 ∈ R ∧ e.2 ∉ R)
  have h_cut_sub : cutPairs ⊆ cutPairs₀ := by
    intro ⟨a, b⟩ hab
    simp only [cutPairs, cutPairs₀, Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
    rcases hab with ⟨hcap, haR, hbR⟩
    refine ⟨hcap, ?_, ?_⟩
    · simp only [R, Finset.mem_insert, Finset.mem_erase] at haR
      rcases haR with rfl | ⟨_, haR₀⟩
      · simp [vCap] at hcap
      · exact haR₀
    · intro hbR₀
      apply hbR
      by_cases hbt : b = (t, true)
      · subst hbt
        simp only [vCap, decide_eq_true_eq] at hcap
        rcases hcap with ⟨h1, _, h3, _⟩ | ⟨_, h2, _⟩
        · exact absurd h1 h3
        · simp at h2
      · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hbt, hbR₀⟩)
  let edgeToVert (e : (V × Bool) × (V × Bool)) : V :=
    if e.1.1 = e.2.1 then e.1.1
    else if e.1.1 ≠ s ∧ e.1.1 ≠ t then e.1.1
    else e.2.1
  let S := cutPairs.image edgeToVert
  have hS_sep : IsSTSeparator G s t S := by
    refine ⟨?_, ?_, ?_⟩
    · intro hsS
      simp only [S, cutPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hsS
      obtain ⟨⟨a, b⟩, ⟨hcap, haR, _⟩, he_eq⟩ := hsS
      have ha_nt : a ≠ (t, true) := by
        intro h_eq
        rw [h_eq] at haR
        simp only [R, Finset.mem_insert, Finset.mem_erase, Prod.ext_iff] at haR
        rcases haR with ⟨_, h⟩ | ⟨h, _⟩
        · simp at h
        · exact h rfl
      simp only [vCap, decide_eq_true_eq] at hcap
      rcases hcap with ⟨h1, h2, _, _, _⟩ | ⟨ha2, _, hadj⟩
      · simp only [edgeToVert, h1, ↓reduceIte] at he_eq
        exact h2 (h1.trans he_eq)
      · have h_ne : a.1 ≠ b.1 := hadj.ne
        simp only [edgeToVert, h_ne, ↓reduceIte] at he_eq
        split_ifs at he_eq with h_st
        · exact h_st.1 he_eq
        · push Not at h_st
          by_cases has : a.1 = s
          · rw [has, he_eq] at hadj
            exact G.loopless.irrefl s hadj
          · exact ha_nt (Prod.ext (h_st has) ha2)
    · intro htS
      simp only [S, cutPairs, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at htS
      obtain ⟨⟨a, b⟩, ⟨hcap, haR, _⟩, he_eq⟩ := htS
      have ha_nt : a ≠ (t, true) := by
        intro h_eq
        rw [h_eq] at haR
        simp only [R, Finset.mem_insert, Finset.mem_erase, Prod.ext_iff] at haR
        rcases haR with ⟨_, h⟩ | ⟨h, _⟩
        · simp at h
        · exact h rfl
      simp only [vCap, decide_eq_true_eq] at hcap
      rcases hcap with ⟨h1, _, h3, _, _⟩ | ⟨ha2, _, hadj⟩
      · simp only [edgeToVert, h1, ↓reduceIte] at he_eq
        exact h3 (h1.trans he_eq)
      · have h_ne : a.1 ≠ b.1 := hadj.ne
        simp only [edgeToVert, h_ne, ↓reduceIte] at he_eq
        split_ifs at he_eq with h_st
        · exact h_st.2 he_eq
        · push Not at h_st
          by_cases has : a.1 = s
          · rw [has, he_eq] at hadj
            exact hnot hadj
          · exact ha_nt (Prod.ext (h_st has) ha2)
    · intro l hl
      obtain ⟨hl1, hl2, hl3, hl4, hl5⟩ := liftPath_spec G hst l hl.1 hl.2.1 hl.2.2.1 hl.2.2.2.1 hl.2.2.2.2
      obtain ⟨e, he_in, h1, h2⟩ := exists_cross_edge_of_chain hl1 hl2 hl3 hsR htR
      have he_cut : e ∈ cutPairs := by
        simp only [cutPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨pathEdges_subset_rel hl4 he_in, h1, h2⟩
      refine ⟨edgeToVert e, ?_, Finset.mem_image_of_mem _ he_cut⟩
      have he1_in : e.1 ∈ liftPath s l := by
        obtain ⟨i, hi, heq⟩ := mem_pathEdges_iff.mp he_in
        rw [heq]
        exact List.getElem_mem _
      have he2_in : e.2 ∈ liftPath s l := by
        obtain ⟨i, hi, heq⟩ := mem_pathEdges_iff.mp he_in
        rw [heq]
        exact List.getElem_mem _
      simp only [edgeToVert]
      split_ifs
      · exact hl5 e.1 he1_in
      · exact hl5 e.1 he1_in
      · exact hl5 e.2 he2_in
  have hS_le : S.card ≤ k := (Finset.card_image_le).trans (Finset.card_le_card h_cut_sub)
  have h_weak := menger_vertex_weak_duality G hP_int hS_sep
  exact ⟨k, P, S, hP_int, hS_sep, hP_card_eq, by omega⟩

end MengerVertex

end

end MengerTheorem
