module

public import Mathlib

@[expose] public section

namespace ShirshovWitt

section PBW

private abbrev SortedList (ι : Type*) [LinearOrder ι] :=
  { l : List ι // l.Pairwise (· ≤ ·) }

private instance {ι : Type*} [LinearOrder ι] : DecidableEq (SortedList ι) :=
  Subtype.instDecidableEq

private def pbwCons {ι : Type*} [LinearOrder ι] (i : ι) (l : SortedList ι)
    (h : ∀ j ∈ l.1, i ≤ j) : SortedList ι :=
  ⟨i :: l.1, List.pairwise_cons.mpr ⟨h, l.2⟩⟩

private theorem pbw_cons_le {ι : Type*} [LinearOrder ι] (i j : ι) (l' : List ι)
    (hij : i ≤ j) (h : (j :: l').Pairwise (· ≤ ·)) :
    ∀ k ∈ j :: l', i ≤ k := by
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hk'
  · exact hij
  · exact hij.trans ((List.pairwise_cons.mp h).1 k hk')

private local instance {ι : Type*} [LT ι] [WellFoundedLT ι] : WellFoundedRelation ι :=
  ⟨(· < ·), wellFounded_lt⟩

private noncomputable def pbwActAux {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) :
    (i : ι) → (l : SortedList ι) →
      { v : SortedList ι →₀ k // ∀ m ∈ v.support, m.1.length ≤ l.1.length + 1 }
  | i, l =>
    match hl : l.1 with
    | [] =>
      ⟨Finsupp.single ⟨[i], List.pairwise_singleton _ _⟩ 1, by
        intro m hm
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
        rw [this]
        simp⟩
    | j :: l' =>
      if hij : i ≤ j then
        ⟨Finsupp.single (pbwCons i l (fun k hk => pbw_cons_le i j l' hij (hl ▸ l.2) k (hl ▸ hk))) 1,
          by
            intro m hm
            have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
            rw [this]
            simp [pbwCons, hl]⟩
      else
        have hji : j < i := lt_of_not_ge hij
        have hl'_len : l'.length < l.1.length := by rw [hl]; simp
        let l_tail : SortedList ι := ⟨l', (List.pairwise_cons.mp (hl ▸ l.2)).2⟩
        let r1 := pbwActAux B i l_tail
        let r1_act : SortedList ι →₀ k :=
          r1.1.sum fun m c =>
            if hm : m.1.length ≤ l.1.length then
              c • (pbwActAux B j m).1
            else 0
        have hr1_len : ∀ m ∈ r1_act.support, m.1.length ≤ l.1.length + 1 := by
          intro m hm
          rw [Finsupp.mem_support_iff] at hm
          dsimp only [r1_act] at hm
          rw [Finsupp.sum_apply] at hm
          obtain ⟨m', _, hm'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          dsimp only at hm'_ne
          split_ifs at hm'_ne with hm'len
          · rw [Finsupp.smul_apply, smul_eq_mul] at hm'_ne
            have hm_ne : (pbwActAux B j m').1 m ≠ 0 := fun h0 => hm'_ne (by simp [h0])
            have hsub := (pbwActAux B j m').2 m (Finsupp.mem_support_iff.mpr hm_ne)
            exact hsub.trans (by omega)
          · rw [Finsupp.zero_apply] at hm'_ne
            exact absurd rfl hm'_ne
        let bracket_act : SortedList ι →₀ k :=
          (B.repr ⁅B i, B j⁆).sum fun r c =>
            c • (pbwActAux B r l_tail).1
        have hbr_len : ∀ m ∈ bracket_act.support, m.1.length ≤ l.1.length + 1 := by
          intro m hm
          rw [Finsupp.mem_support_iff] at hm
          dsimp only [bracket_act] at hm
          rw [Finsupp.sum_apply] at hm
          obtain ⟨r, _, hr_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
          dsimp only at hr_ne
          rw [Finsupp.smul_apply, smul_eq_mul] at hr_ne
          have hm_ne : (pbwActAux B r l_tail).1 m ≠ 0 := fun h0 => hr_ne (by simp [h0])
          have hsub := (pbwActAux B r l_tail).2 m (Finsupp.mem_support_iff.mpr hm_ne)
          exact hsub.trans (by dsimp [l_tail]; rw [hl]; simp)
        ⟨r1_act + bracket_act, by
          intro m hm
          rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
          · exact hl ▸ hr1_len m hm1
          · exact hl ▸ hbr_len m hm2⟩
termination_by i l => (l.1.length, i)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ hl'_len
    | (rcases lt_or_eq_of_le hm with hlt | heq
       · exact Prod.Lex.left _ _ hlt
       · rw [heq]; exact Prod.Lex.right _ hji)
    | (rcases lt_or_eq_of_le hm'len with hlt | heq
       · exact Prod.Lex.left _ _ hlt
       · rw [heq]; exact Prod.Lex.right _ hji)

private noncomputable def pbwActBasis {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (i : ι) :
    (SortedList ι →₀ k) →ₗ[k] (SortedList ι →₀ k) :=
  Finsupp.linearCombination k (fun l => (pbwActAux B i l).1)

private noncomputable def pbwAct {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) :
    L →ₗ[k] (SortedList ι →₀ k) →ₗ[k] (SortedList ι →₀ k) :=
  B.constr ℕ (pbwActBasis B)

private theorem pbwAct_basis_single {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (i : ι) (l : SortedList ι) :
    pbwAct B (B i) (Finsupp.single l 1) = (pbwActAux B i l).1 := by
  simp [pbwAct, pbwActBasis]

private theorem pbwAct_nil {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (i : ι) :
    pbwAct B (B i) (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1) =
      Finsupp.single ⟨[i], List.pairwise_singleton _ _⟩ 1 := by
  rw [pbwAct_basis_single]
  unfold pbwActAux
  simp

private theorem pbwAct_le {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (i : ι) (l : SortedList ι)
    (h : ∀ j ∈ l.1, i ≤ j) :
    pbwAct B (B i) (Finsupp.single l 1) = Finsupp.single (pbwCons i l h) 1 := by
  rw [pbwAct_basis_single]
  rcases l with ⟨l_list, hl_pw⟩
  cases l_list with
  | nil =>
    unfold pbwActAux
    simp [pbwCons]
  | cons j l' =>
    have hij : i ≤ j := h j (by simp)
    unfold pbwActAux
    simp [hij, pbwCons]

private theorem pbwAct_gt {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (i j : ι) (l' : List ι)
    (h : (j :: l').Pairwise (· ≤ ·)) (hji : j < i) :
    pbwAct B (B i) (Finsupp.single ⟨j :: l', h⟩ 1) =
      pbwAct B (B j) (pbwAct B (B i) (Finsupp.single ⟨l', (List.pairwise_cons.mp h).2⟩ 1)) +
        pbwAct B ⁅B i, B j⁆ (Finsupp.single ⟨l', (List.pairwise_cons.mp h).2⟩ 1) := by
  rw [pbwAct_basis_single]
  conv_lhs => unfold pbwActAux
  have hij : ¬ i ≤ j := not_le_of_gt hji
  simp only [hij, ↓reduceDIte]
  congr 1
  · rw [pbwAct_basis_single]
    conv_rhs => rw [← Finsupp.sum_single (pbwActAux B i ⟨l', (List.pairwise_cons.mp h).2⟩).1,
      map_finsuppSum]
    simp only [Finsupp.sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hlen : m.1.length ≤ (j :: l').length := by
      have := (pbwActAux B i ⟨l', (List.pairwise_cons.mp h).2⟩).2 m hm
      simpa using this
    rw [show (if hm : m.1.length ≤ (j :: l').length then _ else _) =
        (pbwActAux B i ⟨l', (List.pairwise_cons.mp h).2⟩).1 m • (pbwActAux B j m).1 by
      split_ifs; rfl]
    rw [← Finsupp.smul_single_one, map_smul, pbwAct_basis_single]
  · conv_rhs => rw [← B.linearCombination_repr ⁅B i, B j⁆, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [pbwAct_basis_single]

private theorem pbwAct_len_le {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (x : L) (l : SortedList ι) :
    ∀ m ∈ (pbwAct B x (Finsupp.single l 1)).support, m.1.length ≤ l.1.length + 1 := by
  intro m hm
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply] at hm
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hm
  rw [Finsupp.mem_support_iff] at hm
  by_contra h_gt
  apply hm
  refine Finset.sum_induction _ (fun v : SortedList ι →₀ k => v m = 0)
    (fun a b ha hb => by simp [ha, hb]) (by simp) (fun i _ => ?_)
  rw [Finsupp.smul_apply, smul_eq_mul, pbwAct_basis_single]
  have h0 : (pbwActAux B i l).1 m = 0 :=
    Finsupp.notMem_support_iff.mp (fun hsupp => h_gt ((pbwActAux B i l).2 m hsupp))
  simp [h0]

private theorem pbwAct_head_ge {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) :
    ∀ (n : ℕ) (r a : ι) (l : SortedList ι), l.1.length = n → a ≤ r → (∀ b ∈ l.1, a ≤ b) →
      ∀ m ∈ (pbwAct B (B r) (Finsupp.single l 1)).support,
        m.1.length = l.1.length + 1 → ∀ b ∈ m.1, a ≤ b := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro r a l hlen har hal m hm hm_len b hb
  rcases l with ⟨l_list, hl_pw⟩
  cases l_list with
  | nil =>
    rw [pbwAct_nil] at hm
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
    rw [this] at hb
    simp only [List.mem_singleton] at hb
    rwa [hb]
  | cons j l' =>
    by_cases hrj : r ≤ j
    · rw [pbwAct_le B r ⟨j :: l', hl_pw⟩ (pbw_cons_le r j l' hrj hl_pw)] at hm
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      rw [this] at hb
      dsimp only [pbwCons] at hb
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact har
      · exact hal b hb'
    · have hjr : j < r := lt_of_not_ge hrj
      rw [pbwAct_gt B r j l' hl_pw hjr] at hm
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
      · have h_len_lt : l'.length < n := by rw [← hlen]; simp
        have hl'_sub : ∀ b ∈ l', a ≤ b := fun x hx => hal x (List.mem_cons_of_mem j hx)
        have haj : a ≤ j := hal j (by simp)
        -- unpack pbwAct B (B j) (pbwAct B (B r) (single l' 1))
        rw [Finsupp.mem_support_iff, ← Finsupp.sum_single (pbwAct B (B r) (Finsupp.single ⟨l', _⟩ 1)),
          map_finsuppSum] at hm1
        simp only [Finsupp.sum_apply] at hm1
        obtain ⟨m', hm'_supp, hm'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm1
        dsimp only at hm'_ne
        rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hm'_ne
        have hm_supp' : m ∈ (pbwAct B (B j) (Finsupp.single m' 1)).support :=
          Finsupp.mem_support_iff.mpr (fun h0 => hm'_ne (by simp [h0]))
        have hm'_len_le := pbwAct_len_le B (B r) ⟨l', _⟩ m' hm'_supp
        have hm_len_le := pbwAct_len_le B (B j) m' m hm_supp'
        have hm'_eq : m'.1.length = l'.length + 1 := by
          dsimp at hm_len hm'_len_le hm_len_le; omega
        have hm'_ge : ∀ c ∈ m'.1, a ≤ c :=
          ih l'.length h_len_lt r a ⟨l', _⟩ rfl har hl'_sub m' hm'_supp hm'_eq
        have hm'_ge_j : ∀ c ∈ m'.1, j ≤ c :=
          ih l'.length h_len_lt r j ⟨l', _⟩ rfl (le_of_lt hjr)
            (fun c hc => (List.pairwise_cons.mp hl_pw).1 c hc) m' hm'_supp hm'_eq
        rw [pbwAct_le B j m' hm'_ge_j] at hm_supp'
        have hm_eq' := Finset.mem_singleton.mp (Finsupp.support_single_subset hm_supp')
        rw [hm_eq'] at hb
        dsimp only [pbwCons] at hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact haj
        · exact hm'_ge b hb'
      · have hm_len_le := pbwAct_len_le B ⁅B r, B j⁆ ⟨l', _⟩ m hm2
        dsimp at hm_len hm_len_le
        omega

private theorem pbwAct_bracket_single {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) :
    ∀ (n : ℕ) (i j : ι) (l : SortedList ι), l.1.length = n →
      pbwAct B ⁅B i, B j⁆ (Finsupp.single l 1) =
        pbwAct B (B i) (pbwAct B (B j) (Finsupp.single l 1)) -
          pbwAct B (B j) (pbwAct B (B i) (Finsupp.single l 1)) := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  have ih_lin : ∀ (l : SortedList ι), l.1.length < n → ∀ (x y : L),
      pbwAct B ⁅x, y⁆ (Finsupp.single l 1) =
        pbwAct B x (pbwAct B y (Finsupp.single l 1)) -
          pbwAct B y (pbwAct B x (Finsupp.single l 1)) := by
    intro l hl x y
    rw [← B.linearCombination_repr x, ← B.linearCombination_repr y]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, lie_sum, sum_lie, smul_lie, lie_smul,
      Finset.smul_sum]
    conv_lhs => rw [Finset.sum_comm]
    conv_rhs => lhs; rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih l.1.length hl a b l rfl, smul_sub, smul_sub]
    conv_rhs => rhs; rw [smul_comm]
  have ih_supp : ∀ (v : SortedList ι →₀ k), (∀ m ∈ v.support, m.1.length < n) → ∀ (x y : L),
      pbwAct B ⁅x, y⁆ v = pbwAct B x (pbwAct B y v) - pbwAct B y (pbwAct B x v) := by
    intro v hv x y
    rw [← Finsupp.sum_single v]
    simp only [Finsupp.sum, map_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Finsupp.smul_single_one m (v m)]
    simp only [map_smul]
    rw [ih_lin m (hv m hm) x y, smul_sub]
  have h_gt_case : ∀ (i j : ι) (l : SortedList ι), l.1.length = n → j < i →
      pbwAct B ⁅B i, B j⁆ (Finsupp.single l 1) =
        pbwAct B (B i) (pbwAct B (B j) (Finsupp.single l 1)) -
          pbwAct B (B j) (pbwAct B (B i) (Finsupp.single l 1)) := by
    intro i j l hlen hji
    rcases l with ⟨l_list, hl_pw⟩
    cases l_list with
    | nil =>
      rw [pbwAct_nil B j, pbwAct_gt B i j [] (List.pairwise_singleton _ _) hji, pbwAct_nil B i]
      abel
    | cons k l' =>
      by_cases hik : i ≤ k
      · have hjk : j ≤ k := (le_of_lt hji).trans hik
        rw [pbwAct_le B j ⟨k :: l', hl_pw⟩ (pbw_cons_le j k l' hjk hl_pw)]
        dsimp only [pbwCons]
        rw [pbwAct_gt B i j (k :: l') (List.pairwise_cons.mpr ⟨pbw_cons_le j k l' hjk hl_pw, hl_pw⟩) hji,
          pbwAct_le B i ⟨k :: l', hl_pw⟩ (pbw_cons_le i k l' hik hl_pw)]
        abel
      · have hki : k < i := lt_of_not_ge hik
        by_cases hjk : j ≤ k
        · rw [pbwAct_le B j ⟨k :: l', hl_pw⟩ (pbw_cons_le j k l' hjk hl_pw)]
          dsimp only [pbwCons]
          rw [pbwAct_gt B i j (k :: l') (List.pairwise_cons.mpr ⟨pbw_cons_le j k l' hjk hl_pw, hl_pw⟩) hji]
          abel
        · have hkj : k < j := lt_of_not_ge hjk
          have hl'_len : l'.length < n := by dsimp at hlen; omega
          let sl' : SortedList ι := ⟨l', (List.pairwise_cons.mp hl_pw).2⟩
          have h_expand : ∀ (r : ι), k < r →
              pbwAct B (B r) (Finsupp.single ⟨k :: l', hl_pw⟩ 1) =
                pbwAct B (B k) (pbwAct B (B r) (Finsupp.single sl' 1)) +
                  pbwAct B ⁅B r, B k⁆ (Finsupp.single sl' 1) :=
            fun r hkr => pbwAct_gt B r k l' hl_pw hkr
          have h_comm_rk : ∀ (r : ι) (r' : ι), k ≤ r → k < r' →
              pbwAct B (B r') (pbwAct B (B k) (pbwAct B (B r) (Finsupp.single sl' 1))) -
                pbwAct B (B k) (pbwAct B (B r') (pbwAct B (B r) (Finsupp.single sl' 1))) =
                pbwAct B ⁅B r', B k⁆ (pbwAct B (B r) (Finsupp.single sl' 1)) := by
            intro r r' hkr hkr'
            let v := pbwAct B (B r) (Finsupp.single sl' 1)
            let v_lt := v.filter (fun m => m.1.length < n)
            let v_eq := v.filter (fun m => ¬ m.1.length < n)
            have hv_split : v = v_lt + v_eq := by
              ext m
              simp only [v_lt, v_eq, Finsupp.add_apply, Finsupp.filter_apply]
              split_ifs <;> simp
            change pbwAct B (B r') (pbwAct B (B k) v) - pbwAct B (B k) (pbwAct B (B r') v) =
              pbwAct B ⁅B r', B k⁆ v
            rw [hv_split]
            simp only [map_add, add_sub_add_comm]
            congr 1
            · exact (ih_supp v_lt (fun m hm => by
                rw [Finsupp.mem_support_iff] at hm
                simp only [v_lt, Finsupp.filter_apply] at hm
                split_ifs at hm with hlt
                · exact hlt
                · exact absurd rfl hm) (B r') (B k)).symm
            · rw [← Finsupp.sum_single v_eq]
              simp only [Finsupp.sum, map_sum]
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun m hm => ?_
              rw [← Finsupp.smul_single_one m (v_eq m)]
              simp only [map_smul]
              have hm_supp : m ∈ v.support := by
                rw [Finsupp.mem_support_iff] at hm ⊢
                simp only [v_eq, Finsupp.filter_apply] at hm
                split_ifs at hm <;> simp_all
              have hm_not_lt : ¬ m.1.length < n := by
                rw [Finsupp.mem_support_iff] at hm
                simp only [v_eq, Finsupp.filter_apply] at hm
                split_ifs at hm with hlt
                · exact absurd rfl hm
                · exact hlt
              have hm_len_le : m.1.length ≤ sl'.1.length + 1 := pbwAct_len_le B (B r) sl' m hm_supp
              have hm_eq : m.1.length = sl'.1.length + 1 := by
                dsimp [sl'] at hm_len_le ⊢; dsimp at hlen; omega
              have hm_ge : ∀ b ∈ m.1, k ≤ b :=
                pbwAct_head_ge B l'.length r k sl' rfl hkr
                  (fun b hb => (List.pairwise_cons.mp hl_pw).1 b hb) m hm_supp hm_eq
              rcases m with ⟨m_list, hm_pw⟩
              cases m_list with
              | nil => dsimp [sl'] at hm_eq; omega
              | cons m0 m' =>
                rw [pbwAct_le B k ⟨m0 :: m', hm_pw⟩ hm_ge]
                dsimp only [pbwCons]
                rw [pbwAct_gt B r' k (m0 :: m') (List.pairwise_cons.mpr ⟨hm_ge, hm_pw⟩) hkr']
                simp only [smul_add]
                abel
          rw [h_expand j hkj, h_expand i hki]
          simp only [map_add]
          have h1 := h_comm_rk j i (le_of_lt hkj) hki
          have h2 := h_comm_rk i j (le_of_lt hki) hkj
          have h_br_j := ih_lin sl' hl'_len (B i) ⁅B j, B k⁆
          have h_br_i := ih_lin sl' hl'_len (B j) ⁅B i, B k⁆
          have h_br_ij := ih_lin sl' hl'_len ⁅B i, B j⁆ (B k)
          have h_jacobi : ⁅B i, ⁅B j, B k⁆⁆ - ⁅B j, ⁅B i, B k⁆⁆ = ⁅⁅B i, B j⁆, B k⁆ := by
            have h_jac := lie_jacobi (B i) (B j) (B k)
            rw [← lie_skew (B k) (B i), lie_neg, ← lie_skew (B k) ⁅B i, B j⁆] at h_jac
            rw [← sub_eq_zero, sub_eq_add_neg, sub_eq_add_neg, ← h_jac]
          have h_act_jacobi : pbwAct B ⁅B i, ⁅B j, B k⁆⁆ (Finsupp.single sl' 1) -
              pbwAct B ⁅B j, ⁅B i, B k⁆⁆ (Finsupp.single sl' 1) =
              pbwAct B ⁅⁅B i, B j⁆, B k⁆ (Finsupp.single sl' 1) := by
            rw [← LinearMap.sub_apply, ← map_sub (pbwAct B), h_jacobi]
          have hk_sl' : pbwAct B (B k) (Finsupp.single sl' 1) = Finsupp.single ⟨k :: l', hl_pw⟩ 1 :=
            pbwAct_le B k sl' (List.pairwise_cons.mp hl_pw).1
          rw [← hk_sl']
          have h_act_ij_k := congrArg (pbwAct B (B k)) (ih_lin sl' hl'_len (B i) (B j))
          rw [map_sub] at h_act_ij_k
          -- Subtracting h_br_ij:
          -- pbwAct ⁅B i, B j⁆ (pbwAct (B k) sl') = pbwAct (B k) (pbwAct ⁅B i, B j⁆ sl') + pbwAct ⁅⁅B i, B j⁆, B k⁆ sl'
          have h_lhs_eq : pbwAct B ⁅B i, B j⁆ (pbwAct B (B k) (Finsupp.single sl' 1)) =
              pbwAct B (B k) (pbwAct B (B i) (pbwAct B (B j) (Finsupp.single sl' 1)) -
                pbwAct B (B j) (pbwAct B (B i) (Finsupp.single sl' 1))) +
              pbwAct B ⁅⁅B i, B j⁆, B k⁆ (Finsupp.single sl' 1) := by
            rw [← ih_lin sl' hl'_len (B i) (B j), h_br_ij]
            abel
          rw [h_lhs_eq, map_sub, ← h_act_jacobi, h_br_j, h_br_i]
          -- Now everything is in terms of pbwAct (B i) (pbwAct (B k) (pbwAct (B j) ...)) etc.,
          -- and h1, h2 commute (B i, B k) and (B j, B k)!
          have h1' : pbwAct B (B i) (pbwAct B (B k) (pbwAct B (B j) (Finsupp.single sl' 1))) =
              pbwAct B (B k) (pbwAct B (B i) (pbwAct B (B j) (Finsupp.single sl' 1))) +
              pbwAct B ⁅B i, B k⁆ (pbwAct B (B j) (Finsupp.single sl' 1)) := by
            rw [← h1]; abel
          have h2' : pbwAct B (B j) (pbwAct B (B k) (pbwAct B (B i) (Finsupp.single sl' 1))) =
              pbwAct B (B k) (pbwAct B (B j) (pbwAct B (B i) (Finsupp.single sl' 1))) +
              pbwAct B ⁅B j, B k⁆ (pbwAct B (B i) (Finsupp.single sl' 1)) := by
            rw [← h2]; abel
          rw [h1', h2']
          abel
  intro i j l hlen
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [← lie_skew (B i) (B j), map_neg, LinearMap.neg_apply, h_gt_case j i l hlen hij]
    abel
  · simp
  · exact h_gt_case i j l hlen hji

private local instance {A : Type*} [Ring A] : LieRing A := LieRing.ofAssociativeRing

private local instance {k A : Type*} [CommRing k] [Ring A] [Algebra k A] : LieAlgebra k A :=
  LieAlgebra.ofAssociativeAlgebra

private theorem pbwAct_bracket_linear {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) (x y : L) (l : SortedList ι) :
    pbwAct B ⁅x, y⁆ (Finsupp.single l 1) =
      pbwAct B x (pbwAct B y (Finsupp.single l 1)) -
        pbwAct B y (pbwAct B x (Finsupp.single l 1)) := by
  rw [← B.linearCombination_repr x, ← B.linearCombination_repr y]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, lie_sum, sum_lie, smul_lie, lie_smul,
    Finset.smul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pbwAct_bracket_single B l.1.length a b l rfl, smul_sub, smul_sub]
  conv_rhs => rhs; rw [smul_comm]

private noncomputable def pbwLieHom {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) :
    L →ₗ⁅k⁆ Module.End k (SortedList ι →₀ k) where
  toLinearMap := pbwAct B
  map_lie' {x y} := by
    apply LinearMap.ext
    intro v
    rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    change pbwAct B ⁅x, y⁆ v = pbwAct B x (pbwAct B y v) - pbwAct B y (pbwAct B x v)
    rw [← Finsupp.sum_single v]
    simp only [Finsupp.sum, map_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finsupp.smul_single_one l (v l)]
    simp only [map_smul, ← smul_sub]
    rw [pbwAct_bracket_linear]

private theorem pbw_ι_injective {k L ι : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι] [WellFoundedLT ι] (B : Module.Basis ι k L) :
    Function.Injective (UniversalEnvelopingAlgebra.ι k : L →ₗ⁅k⁆ UniversalEnvelopingAlgebra k L) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let rep : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k (SortedList ι →₀ k) :=
    UniversalEnvelopingAlgebra.lift k (pbwLieHom B)
  have h0 : rep (UniversalEnvelopingAlgebra.ι k x) (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1) = 0 := by
    rw [hx, map_zero, LinearMap.zero_apply]
  rw [UniversalEnvelopingAlgebra.lift_ι_apply] at h0
  change pbwAct B x (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1) = 0 at h0
  rw [← B.linearCombination_repr x] at h0
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, pbwAct_nil, Finsupp.smul_single, smul_eq_mul,
    mul_one] at h0
  apply B.repr.injective
  ext i
  have hi := congrArg (Finsupp.applyAddHom (⟨[i], List.pairwise_singleton _ _⟩ : SortedList ι)) h0
  simp only [map_sum, Finsupp.applyAddHom_apply, Finsupp.single_apply, map_zero] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji
    exact ite_eq_right_iff.mpr (fun h => absurd (List.singleton_inj.mp (congrArg Subtype.val h)) hji)
  · intro hi_mem
    simp [Finsupp.notMem_support_iff.mp hi_mem]

private def SumLex (α β : Type*) := α ⊕ β

private def slInl {α β : Type*} (a : α) : SumLex α β := Sum.inl a
private def slInr {α β : Type*} (b : β) : SumLex α β := Sum.inr b

private def sumLexLT {α β : Type*} [LT α] [LT β] : SumLex α β → SumLex α β → Prop
  | Sum.inl a₁, Sum.inl a₂ => a₁ < a₂
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr b₁, Sum.inr b₂ => b₁ < b₂

private def sumLexLE {α β : Type*} [LE α] [LE β] : SumLex α β → SumLex α β → Prop
  | Sum.inl a₁, Sum.inl a₂ => a₁ ≤ a₂
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr b₁, Sum.inr b₂ => b₁ ≤ b₂

private noncomputable instance {α β : Type*} [LinearOrder α] [LinearOrder β] : LinearOrder (SumLex α β) where
  le := sumLexLE
  lt := sumLexLT
  le_refl x := by cases x <;> simp [sumLexLE]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp [sumLexLE]
    · exact le_trans
    · exact le_trans
  lt_iff_le_not_ge x y := by
    cases x <;> cases y <;> simp [sumLexLE, sumLexLT]
    · exact le_of_lt
    · exact le_of_lt
  le_antisymm x y := by
    cases x <;> cases y <;> simp [sumLexLE]
    · exact fun h1 h2 => congrArg Sum.inl (le_antisymm h1 h2)
    · exact fun h1 h2 => congrArg Sum.inr (le_antisymm h1 h2)
  le_total x y := by
    cases x <;> cases y <;> simp [sumLexLE]
    · exact le_total _ _
    · exact le_total _ _
  toDecidableLE := Classical.decRel _

private instance {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β] :
    WellFoundedLT (SumLex α β) := by
  have h_inl : ∀ a : α, Acc (· < ·) (slInl a : SumLex α β) := fun a =>
    WellFounded.induction wellFounded_lt a
      (C := fun a => Acc (· < ·) (slInl a : SumLex α β)) fun a ih =>
      Acc.intro (slInl a) fun y hy => by
        cases y with
        | inl a' => exact ih a' hy
        | inr b => exact False.elim hy
  refine ⟨fun x => ?_⟩
  cases x with
  | inl a => exact h_inl a
  | inr b =>
    exact WellFounded.induction wellFounded_lt b
      (C := fun b => Acc (· < ·) (slInr b : SumLex α β)) fun b ih =>
      Acc.intro (slInr b) fun y hy => by
        cases y with
        | inl a => exact h_inl a
        | inr b' => exact ih b' hy

private theorem pbwAct_preserves_tail_inr {k L ι_C ι_H : Type*} [CommRing k] [LieRing L]
    [LieAlgebra k L] [LinearOrder ι_C] [WellFoundedLT ι_C] [LinearOrder ι_H] [WellFoundedLT ι_H]
    (H : LieSubalgebra k L)
    (B : Module.Basis (SumLex ι_C ι_H) k L)
    (hH_basis : ∀ i : ι_H, B (Sum.inr i) ∈ H)
    (hH_repr : ∀ h ∈ H, ∀ j : ι_C, B.repr h (Sum.inl j) = 0) :
    ∀ (n : ℕ) (x : SumLex ι_C ι_H) (l : SortedList (SumLex ι_C ι_H)), l.1.length = n →
      (∃ i : ι_H, Sum.inr i ∈ l.1) →
      ∀ m ∈ (pbwAct B (B x) (Finsupp.single l 1)).support, ∃ i : ι_H, Sum.inr i ∈ m.1 := by
  intro n
  induction n using Nat.strong_induction_on with | _ n ih =>
  intro x l hlen hl_inr m hm
  rcases l with ⟨l_list, hl_pw⟩
  cases l_list with
  | nil =>
    rcases hl_inr with ⟨i, hi⟩
    exact absurd hi (List.not_mem_nil)
  | cons j l' =>
    by_cases hxj : x ≤ j
    · rw [pbwAct_le B x ⟨j :: l', hl_pw⟩ (pbw_cons_le x j l' hxj hl_pw)] at hm
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm)
      rw [this, pbwCons]
      rcases hl_inr with ⟨i, hi⟩
      exact ⟨i, List.mem_cons_of_mem x hi⟩
    · have hjx : j < x := lt_of_not_ge hxj
      rw [pbwAct_gt B x j l' hl_pw hjx] at hm
      have hl'_len : l'.length < n := by dsimp at hlen; omega
      have ih_lin : ∀ (y : L) (sl : SortedList (SumLex ι_C ι_H)), sl.1.length < n →
          (∃ i : ι_H, Sum.inr i ∈ sl.1) →
          ∀ m ∈ (pbwAct B y (Finsupp.single sl 1)).support, ∃ i : ι_H, Sum.inr i ∈ m.1 := by
        intro y sl hsl_len hsl_inr m' hm'
        rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply] at hm'
        simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hm'
        rw [Finsupp.mem_support_iff] at hm'
        by_contra h_none
        apply hm'
        refine Finset.sum_induction _ (fun v : SortedList (SumLex ι_C ι_H) →₀ k => v m' = 0)
          (fun a b ha hb => by simp [ha, hb]) (by simp) (fun r _ => ?_)
        rw [Finsupp.smul_apply, smul_eq_mul]
        have h0 : (pbwAct B (B r) (Finsupp.single sl 1)) m' = 0 :=
          Finsupp.notMem_support_iff.mp (fun hsupp =>
            h_none (ih sl.1.length hsl_len r sl rfl hsl_inr m' hsupp))
        simp [h0]
      rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
      · rw [Finsupp.mem_support_iff, ← Finsupp.sum_single (pbwAct B (B x) (Finsupp.single ⟨l', _⟩ 1)),
          map_finsuppSum] at hm1
        simp only [Finsupp.sum_apply] at hm1
        obtain ⟨m', hm'_supp, hm'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm1
        dsimp only at hm'_ne
        rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul] at hm'_ne
        have hm_supp' : m ∈ (pbwAct B (B j) (Finsupp.single m' 1)).support :=
          Finsupp.mem_support_iff.mpr (fun h0 => hm'_ne (by simp [h0]))
        have hm'_len_le := pbwAct_len_le B (B x) ⟨l', _⟩ m' hm'_supp
        cases j with
        | inl j_c =>
          have hl'_inr : ∃ i : ι_H, Sum.inr i ∈ l' := by
            rcases hl_inr with ⟨i, hi⟩
            rcases List.mem_cons.mp hi with heq | hi'
            · exact absurd heq (by simp)
            · exact ⟨i, hi'⟩
          have hm'_inr := ih l'.length hl'_len x ⟨l', _⟩ rfl hl'_inr m' hm'_supp
          rcases Nat.lt_or_eq_of_le (show m'.1.length ≤ l'.length + 1 from hm'_len_le) with hm'_lt | hm'_eq
          · exact ih m'.1.length (by dsimp at hlen; omega) (slInl j_c) m' rfl hm'_inr m hm_supp'
          · have hm'_ge : ∀ c ∈ m'.1, slInl j_c ≤ c :=
              pbwAct_head_ge B l'.length x (slInl j_c) ⟨l', _⟩ rfl (le_of_lt hjx)
                (fun c hc => (List.pairwise_cons.mp hl_pw).1 c hc) m' hm'_supp hm'_eq
            dsimp only [slInl] at hm'_ge ⊢
            rw [pbwAct_le B (Sum.inl j_c) m' hm'_ge] at hm_supp'
            have hm_eq' := Finset.mem_singleton.mp (Finsupp.support_single_subset hm_supp')
            rcases hm'_inr with ⟨i, hi⟩
            exact ⟨i, by rw [hm_eq']; exact List.mem_cons_of_mem _ hi⟩
        | inr j_h =>
          cases l' with
          | nil =>
            cases x with
            | inl x_c => exact absurd hjx (by simp [LT.lt, sumLexLT])
            | inr x_h =>
              rw [show (⟨[], (List.pairwise_cons.mp hl_pw).2⟩ : SortedList (SumLex ι_C ι_H)) =
                ⟨[], List.Pairwise.nil⟩ from rfl,
                show (Sum.inr x_h : SumLex ι_C ι_H) = slInr x_h from rfl, pbwAct_nil] at hm'_supp
              have := Finset.mem_singleton.mp (Finsupp.support_single_subset hm'_supp)
              have hm'_ge : ∀ c ∈ m'.1, slInr j_h ≤ c := by
                intro c hc
                rw [this] at hc
                rcases List.mem_singleton.mp hc with rfl
                exact le_of_lt hjx
              dsimp only [slInr] at hm'_ge ⊢
              rw [pbwAct_le B (Sum.inr j_h) m' hm'_ge] at hm_supp'
              have hm_eq' := Finset.mem_singleton.mp (Finsupp.support_single_subset hm_supp')
              exact ⟨j_h, by rw [hm_eq']; exact List.mem_cons_self⟩
          | cons j' l'' =>
            have hj_le_j' : slInr j_h ≤ j' :=
              (List.pairwise_cons.mp hl_pw).1 j' (by simp)
            cases j' with
            | inl _ => exact absurd hj_le_j' (by simp [LE.le, sumLexLE, slInr])
            | inr j'_h =>
              have hl'_inr : ∃ i : ι_H, Sum.inr i ∈ (slInr j'_h :: l'' : List (SumLex ι_C ι_H)) :=
                ⟨j'_h, List.mem_cons_self⟩
              have hm'_inr := ih (slInr j'_h :: l'').length hl'_len x ⟨_, _⟩ rfl hl'_inr m' hm'_supp
              rcases Nat.lt_or_eq_of_le (show m'.1.length ≤ (slInr j'_h :: l'').length + 1 from hm'_len_le) with hm'_lt | hm'_eq
              · exact ih m'.1.length (by dsimp [slInr] at hlen hm'_lt; omega) (slInr j_h) m' rfl hm'_inr m hm_supp'
              · have hm'_ge : ∀ c ∈ m'.1, slInr j_h ≤ c :=
                  pbwAct_head_ge B (slInr j'_h :: l'').length x (slInr j_h) ⟨_, _⟩ rfl (le_of_lt hjx)
                    (fun c hc => (List.pairwise_cons.mp hl_pw).1 c hc) m' hm'_supp hm'_eq
                dsimp only [slInr] at hm'_ge ⊢
                rw [pbwAct_le B (Sum.inr j_h) m' hm'_ge] at hm_supp'
                have hm_eq' := Finset.mem_singleton.mp (Finsupp.support_single_subset hm_supp')
                exact ⟨j_h, by rw [hm_eq']; exact List.mem_cons_self⟩
      · cases j with
        | inl j_c =>
          have hl'_inr : ∃ i : ι_H, Sum.inr i ∈ l' := by
            rcases hl_inr with ⟨i, hi⟩
            rcases List.mem_cons.mp hi with heq | hi'
            · exact absurd heq (by simp)
            · exact ⟨i, hi'⟩
          exact ih_lin ⁅B x, B (Sum.inl j_c)⁆ ⟨l', _⟩ hl'_len hl'_inr m hm2
        | inr j_h =>
          cases x with
          | inl x_c => exact absurd hjx (by simp [LT.lt, sumLexLT])
          | inr x_h =>
            have h_in_H : ⁅B (Sum.inr x_h), B (Sum.inr j_h)⁆ ∈ H :=
              H.lie_mem (hH_basis x_h) (hH_basis j_h)
            rw [← B.linearCombination_repr ⁅B (Sum.inr x_h), B (Sum.inr j_h)⁆,
              Finsupp.linearCombination_apply] at hm2
            simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hm2
            rw [Finsupp.mem_support_iff] at hm2
            by_contra h_none
            apply hm2
            refine Finset.sum_induction _ (fun v : SortedList (SumLex ι_C ι_H) →₀ k => v m = 0)
              (fun a b ha hb => by simp [ha, hb]) (by simp) (fun r _ => ?_)
            cases r with
            | inl r_c => simp [hH_repr _ h_in_H r_c]
            | inr r_h =>
              rw [Finsupp.smul_apply, smul_eq_mul]
              have h0 : pbwAct B (B (Sum.inr r_h)) (Finsupp.single ⟨l', (List.pairwise_cons.mp hl_pw).2⟩ 1) m = 0 := by
                apply Finsupp.notMem_support_iff.mp
                intro hsupp
                apply h_none
                cases l' with
                | nil =>
                  rw [show (⟨[], (List.pairwise_cons.mp hl_pw).2⟩ : SortedList (SumLex ι_C ι_H)) =
                    ⟨[], List.Pairwise.nil⟩ from rfl,
                    show (Sum.inr r_h : SumLex ι_C ι_H) = slInr r_h from rfl, pbwAct_nil] at hsupp
                  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hsupp)
                  exact ⟨r_h, by rw [this]; exact List.mem_singleton.mpr rfl⟩
                | cons j' l'' =>
                  have hj_le_j' : slInr j_h ≤ j' :=
                    (List.pairwise_cons.mp hl_pw).1 j' (by simp)
                  cases j' with
                  | inl _ => exact absurd hj_le_j' (by simp [LE.le, sumLexLE, slInr])
                  | inr j'_h =>
                    exact ih (Sum.inr j'_h :: l'').length hl'_len (Sum.inr r_h) ⟨_, _⟩ rfl
                      ⟨j'_h, List.mem_cons_self⟩ m hsupp
              simp [h0]

private theorem pbw_lie_mem_left_ideal_aux {k L ι_C ι_H : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    [LinearOrder ι_C] [WellFoundedLT ι_C] [LinearOrder ι_H] [WellFoundedLT ι_H]
    (H : LieSubalgebra k L) (C : Submodule k L) (hC : IsCompl H.toSubmodule C)
    (B_C : Module.Basis ι_C k C) (B_H : Module.Basis ι_H k H.toSubmodule)
    (x : L)
    (hx : UniversalEnvelopingAlgebra.ι k x ∈
      Submodule.span k { z | ∃ (a : UniversalEnvelopingAlgebra k L) (h : L),
        h ∈ H ∧ z = a * UniversalEnvelopingAlgebra.ι k h }) :
    x ∈ H := by
  let e : (C × H.toSubmodule) ≃ₗ[k] L := Submodule.prodEquivOfIsCompl C H.toSubmodule hC.symm
  let B : Module.Basis (SumLex ι_C ι_H) k L := (B_C.prod B_H).map e
  have hH_basis : ∀ i : ι_H, B (slInr i) ∈ H := by
    intro i
    change ((B_C.prod B_H).map e) (Sum.inr i) ∈ H
    rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
    change (0 : C).1 + (B_H i).1 ∈ H
    rw [ZeroMemClass.coe_zero, zero_add]
    exact (B_H i).2
  have hH_repr : ∀ h ∈ H, ∀ j : ι_C, B.repr h (slInl j) = 0 := by
    intro h hh j
    have h_eq : h = ∑ i ∈ (B_H.repr ⟨h, hh⟩).support, (B_H.repr ⟨h, hh⟩ i) • B (slInr i) := by
      have hsub : (⟨h, hh⟩ : H.toSubmodule) =
          ∑ i ∈ (B_H.repr ⟨h, hh⟩).support, (B_H.repr ⟨h, hh⟩ i) • B_H i := by
        simpa [Finsupp.linearCombination_apply, Finsupp.sum] using
          (B_H.linearCombination_repr ⟨h, hh⟩).symm
      have hval := congrArg Subtype.val hsub
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hval
      conv_lhs => rw [hval]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      change (B_H i).1 = ((B_C.prod B_H).map e) (Sum.inr i)
      rw [Module.Basis.map_apply, Module.Basis.prod_apply, Sum.elim_inr]
      change (B_H i).1 = (0 : C).1 + (B_H i).1
      rw [ZeroMemClass.coe_zero, zero_add]
    rw [h_eq, map_sum, Finset.sum_apply']
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, B.repr_self, Finsupp.single_apply,
      ite_eq_right_iff.mpr (by simp [slInr, slInl]), mul_zero]
  let V : Submodule k (SortedList (SumLex ι_C ι_H) →₀ k) :=
    { carrier := { v | ∀ m ∈ v.support, ∃ i : ι_H, (Sum.inr i : SumLex ι_C ι_H) ∈ m.1 }
      zero_mem' := fun m hm => by simp at hm
      add_mem' := fun {u v} hu hv m hm => by
        rcases Finset.mem_union.mp (Finsupp.support_add hm) with hm1 | hm2
        · exact hu m hm1
        · exact hv m hm2
      smul_mem' := fun c {v} hv m hm => hv m (Finsupp.support_smul hm) }
  let rep : UniversalEnvelopingAlgebra k L →ₐ[k] Module.End k (SortedList (SumLex ι_C ι_H) →₀ k) :=
    UniversalEnvelopingAlgebra.lift k (pbwLieHom B)
  have hV_ι : ∀ (y : L) (v : SortedList (SumLex ι_C ι_H) →₀ k),
      v ∈ V → pbwAct B y v ∈ V := by
    intro y v hv m hm
    rw [← Finsupp.sum_single v] at hm
    simp only [Finsupp.sum, map_sum] at hm
    rw [Finsupp.mem_support_iff] at hm
    by_contra h_none
    apply hm
    refine Finset.sum_induction _ (fun w : SortedList (SumLex ι_C ι_H) →₀ k => w m = 0)
      (fun a b ha hb => by simp [ha, hb]) (by simp) (fun l hl => ?_)
    rw [← Finsupp.smul_single_one l (v l), map_smul, Finsupp.smul_apply, smul_eq_mul]
    suffices h0 : (pbwAct B y (Finsupp.single l 1)) m = 0 by simp [h0]
    rw [← B.linearCombination_repr y, Finsupp.linearCombination_apply]
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    refine Finset.sum_induction _ (fun w : SortedList (SumLex ι_C ι_H) →₀ k => w m = 0)
      (fun a b ha hb => by simp [ha, hb]) (by simp) (fun r _ => ?_)
    rw [Finsupp.smul_apply, smul_eq_mul]
    have h0' : (pbwAct B (B r) (Finsupp.single l 1)) m = 0 :=
      Finsupp.notMem_support_iff.mp (fun hsupp =>
        h_none (pbwAct_preserves_tail_inr H B hH_basis hH_repr l.1.length r l rfl (hv l hl) m hsupp))
    simp [h0']
  have hV_stab : ∀ (a : UniversalEnvelopingAlgebra k L) (v : SortedList (SumLex ι_C ι_H) →₀ k),
      v ∈ V → rep a v ∈ V := by
    intro a
    obtain ⟨t, rfl⟩ := Quotient.exists_rep a
    change ∀ v ∈ V, rep (UniversalEnvelopingAlgebra.mkAlgHom k L t) v ∈ V
    induction t using TensorAlgebra.induction with
    | algebraMap r =>
      intro v hv
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
      exact V.smul_mem r hv
    | ι y =>
      intro v hv
      change rep (UniversalEnvelopingAlgebra.ι k y) v ∈ V
      rw [UniversalEnvelopingAlgebra.lift_ι_apply]
      exact hV_ι y v hv
    | mul t₁ t₂ ih₁ ih₂ =>
      intro v hv
      rw [map_mul, map_mul, mul_apply_eq_comp]
      exact ih₁ _ (ih₂ v hv)
    | add t₁ t₂ ih₁ ih₂ =>
      intro v hv
      rw [map_add, map_add, LinearMap.add_apply]
      exact V.add_mem (ih₁ v hv) (ih₂ v hv)
  have hH_nil : ∀ h ∈ H, rep (UniversalEnvelopingAlgebra.ι k h) (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1) ∈ V := by
    intro h hh m hm
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hm
    change m ∈ (pbwAct B h (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1)).support at hm
    rw [← B.linearCombination_repr h, Finsupp.linearCombination_apply] at hm
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at hm
    rw [Finsupp.mem_support_iff] at hm
    by_contra h_none
    apply hm
    refine Finset.sum_induction _ (fun w : SortedList (SumLex ι_C ι_H) →₀ k => w m = 0)
      (fun a b ha hb => by simp [ha, hb]) (by simp) (fun r _ => ?_)
    cases r with
    | inl r_c =>
      rw [Finsupp.smul_apply, smul_eq_mul,
        show (Sum.inl r_c : SumLex ι_C ι_H) = slInl r_c from rfl, hH_repr h hh r_c, zero_mul]
    | inr r_h =>
      rw [Finsupp.smul_apply, smul_eq_mul,
        show (Sum.inr r_h : SumLex ι_C ι_H) = slInr r_h from rfl]
      have h0 : (pbwAct B (B (slInr r_h))
          (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1)) m = 0 := by
        rw [pbwAct_nil]
        exact Finsupp.notMem_support_iff.mp (fun hsupp => by
          have := Finset.mem_singleton.mp (Finsupp.support_single_subset hsupp)
          exact h_none ⟨r_h, by rw [this]; exact List.mem_singleton.mpr rfl⟩)
      rw [h0, mul_zero]
  have hx_V_mem : ∀ z ∈ Submodule.span k { z | ∃ (a : UniversalEnvelopingAlgebra k L) (h : L),
      h ∈ H ∧ z = a * UniversalEnvelopingAlgebra.ι k h },
      rep z (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1) ∈ V := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨a, h, hh, rfl⟩
      rw [map_mul, mul_apply_eq_comp]
      exact hV_stab a _ (hH_nil h hh)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply]; exact V.add_mem ih1 ih2
    | smul c _ _ ih => rw [map_smul, LinearMap.smul_apply]; exact V.smul_mem c ih
  have hx_V := hx_V_mem _ hx
  have hx_inl : ∀ j : ι_C, B.repr x (Sum.inl j) = 0 := by
    intro j
    rw [UniversalEnvelopingAlgebra.lift_ι_apply] at hx_V
    change pbwAct B x (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1) ∈ V at hx_V
    have h0 : pbwAct B x (Finsupp.single ⟨[], List.Pairwise.nil⟩ 1)
        ⟨[slInl j], List.pairwise_singleton _ _⟩ = 0 :=
      Finsupp.notMem_support_iff.mp (fun hsupp => by
        obtain ⟨i, hi⟩ := hx_V _ hsupp
        rcases List.mem_singleton.mp hi with h_eq
        exact absurd h_eq (by simp [slInl]))
    rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply] at h0
    simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      pbwAct_nil, Finsupp.smul_single, smul_eq_mul, mul_one] at h0
    simp only [Finset.sum_apply'] at h0
    rw [Finset.sum_eq_single (slInl j)] at h0
    · rw [Finsupp.single_eq_same] at h0; exact h0
    · intro r _ hrj
      have h_eq : ∀ {h₁ h₂}, (⟨[r], h₁⟩ : SortedList (SumLex ι_C ι_H)) = ⟨[slInl j], h₂⟩ → r = slInl j :=
        fun h => List.singleton_inj.mp (congrArg Subtype.val h)
      rw [Finsupp.single_apply]
      exact ite_eq_right_iff.mpr (fun h => absurd (h_eq h) hrj)
    · intro hj_mem
      simp [Finsupp.notMem_support_iff.mp hj_mem]
  rw [← B.linearCombination_repr x, Finsupp.linearCombination_apply]
  refine H.toSubmodule.sum_mem fun r _ => ?_
  cases r with
  | inl r_c =>
    have h0' : B.repr x (Sum.inl r_c) = 0 := hx_inl r_c
    change B.repr x (Sum.inl r_c) • B (slInl r_c) ∈ H.toSubmodule
    rw [h0', zero_smul]
    exact H.toSubmodule.zero_mem
  | inr r_h =>
    rw [show (Sum.inr r_h : SumLex ι_C ι_H) = slInr r_h from rfl]
    exact H.toSubmodule.smul_mem _ (hH_basis r_h)

@[instance_reducible]
private noncomputable def wellOrderLinearOrder (α : Type*) : LinearOrder α :=
  @linearOrderOfSTO α WellOrderingRel _ (Classical.decRel _)

private theorem wellOrderWF (α : Type*) :
    @WellFoundedLT α (wellOrderLinearOrder α).toLT := by
  refine ⟨(Subrelation.wf (fun {a b} hab => ?_) WellOrderingRel.isWellOrder.wf).apply⟩
  exact hab

private theorem pbw_lie_mem_left_ideal {k L : Type*} [Field k] [LieRing L] [LieAlgebra k L]
    (H : LieSubalgebra k L) (x : L)
    (hx : UniversalEnvelopingAlgebra.ι k x ∈
      Submodule.span k { z | ∃ (a : UniversalEnvelopingAlgebra k L) (h : L),
        h ∈ H ∧ z = a * UniversalEnvelopingAlgebra.ι k h }) :
    x ∈ H := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl H.toSubmodule
  let ι_C := Module.Basis.ofVectorSpaceIndex k C
  let ι_H := Module.Basis.ofVectorSpaceIndex k H.toSubmodule
  exact @pbw_lie_mem_left_ideal_aux k L ι_C ι_H _ _ _
    (wellOrderLinearOrder ι_C) (wellOrderWF ι_C)
    (wellOrderLinearOrder ι_H) (wellOrderWF ι_H)
    H C hC (Module.Basis.ofVectorSpace k C) (Module.Basis.ofVectorSpace k H.toSubmodule) x hx

end PBW

section FreeAlgebraWeakAlg

private local instance {A : Type*} [Ring A] : LieRing A := LieRing.ofAssociativeRing

private local instance {k A : Type*} [CommRing k] [Ring A] [Algebra k A] : LieAlgebra k A :=
  LieAlgebra.ofAssociativeAlgebra

private noncomputable def freeLieToFreeAlg (k X : Type*) [Field k] :
    FreeLieAlgebra k X →ₗ⁅k⁆ FreeAlgebra k X :=
  FreeLieAlgebra.lift k (FreeAlgebra.ι k)

private theorem freeLieToFreeAlg_eq_uea (k X : Type*) [Field k] :
    (freeLieToFreeAlg k X : FreeLieAlgebra k X →ₗ⁅k⁆ FreeAlgebra k X) =
      (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X).toAlgHom.toLieHom.comp
        (UniversalEnvelopingAlgebra.ι k) := by
  apply FreeLieAlgebra.hom_ext
  intro x
  simp [freeLieToFreeAlg]

private theorem freeLieToFreeAlg_injective (k X : Type*) [Field k] :
    Function.Injective (freeLieToFreeAlg k X) := by
  classical
  rw [freeLieToFreeAlg_eq_uea]
  have h_inj_equiv : Function.Injective (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X) :=
    (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X).injective
  let B := Module.Basis.ofVectorSpace k (FreeLieAlgebra k X)
  let ι := Module.Basis.ofVectorSpaceIndex k (FreeLieAlgebra k X)
  have h_inj_ι : Function.Injective (UniversalEnvelopingAlgebra.ι k :
      FreeLieAlgebra k X →ₗ⁅k⁆ UniversalEnvelopingAlgebra k (FreeLieAlgebra k X)) :=
    @pbw_ι_injective k (FreeLieAlgebra k X) ι _ _ _
      (wellOrderLinearOrder ι) (wellOrderWF ι) B
  exact h_inj_equiv.comp h_inj_ι

private theorem freeLie_mem_left_ideal {k X : Type*} [Field k]
    (H : LieSubalgebra k (FreeLieAlgebra k X)) (x : FreeLieAlgebra k X)
    (hx : freeLieToFreeAlg k X x ∈
      Submodule.span k { z | ∃ (a : FreeAlgebra k X) (h : FreeLieAlgebra k X),
        h ∈ H ∧ z = a * freeLieToFreeAlg k X h }) :
    x ∈ H := by
  let e := FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
  have h_eq (y : FreeLieAlgebra k X) :
      freeLieToFreeAlg k X y = e (UniversalEnvelopingAlgebra.ι k y) := by
    rw [freeLieToFreeAlg_eq_uea]; rfl
  have hx_uea : UniversalEnvelopingAlgebra.ι k x ∈
      Submodule.span k { z | ∃ (a : UniversalEnvelopingAlgebra k (FreeLieAlgebra k X))
        (h : FreeLieAlgebra k X), h ∈ H ∧ z = a * UniversalEnvelopingAlgebra.ι k h } := by
    have h_map : e.symm (freeLieToFreeAlg k X x) = UniversalEnvelopingAlgebra.ι k x := by
      rw [h_eq x, AlgEquiv.symm_apply_apply]
    rw [← h_map]
    have h_span := Submodule.apply_mem_span_image_of_mem_span (f := e.symm.toLinearMap) hx
    refine Submodule.span_mono ?_ h_span
    rintro _ ⟨_, ⟨a, h, hh, rfl⟩, rfl⟩
    refine ⟨e.symm a, h, hh, ?_⟩
    have h_h : e.symm (freeLieToFreeAlg k X h) = UniversalEnvelopingAlgebra.ι k h := by
      rw [h_eq h, AlgEquiv.symm_apply_apply]
    rw [AlgEquiv.toLinearMap_apply, map_mul, h_h]
  exact pbw_lie_mem_left_ideal H x hx_uea

private noncomputable def faEquiv (k X : Type*) [Field k] :
    FreeAlgebra k X ≃ₐ[k] MonoidAlgebra k (FreeMonoid X) :=
  FreeAlgebra.equivMonoidAlgebraFreeMonoid

private def IsFaHomogeneous {k X : Type*} [Field k] (d : ℕ) (a : FreeAlgebra k X) : Prop :=
  ∀ w ∈ (faEquiv k X a).coeff.support, (FreeMonoid.toList w).length = d

private theorem isFaHomogeneous_zero {k X : Type*} [Field k] (d : ℕ) :
    IsFaHomogeneous d (0 : FreeAlgebra k X) := by
  intro w hw
  simp at hw

private theorem isFaHomogeneous_add {k X : Type*} [Field k] {d : ℕ} {a b : FreeAlgebra k X}
    (ha : IsFaHomogeneous d a) (hb : IsFaHomogeneous d b) :
    IsFaHomogeneous d (a + b) := by
  classical
  intro w hw
  rw [map_add, MonoidAlgebra.coeff_add] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw' | hw'
  · exact ha w hw'
  · exact hb w hw'

private theorem isFaHomogeneous_neg {k X : Type*} [Field k] {d : ℕ} {a : FreeAlgebra k X}
    (ha : IsFaHomogeneous d a) : IsFaHomogeneous d (-a) := by
  intro w hw
  rw [map_neg, MonoidAlgebra.coeff_neg, Finsupp.support_neg] at hw
  exact ha w hw

private theorem isFaHomogeneous_sub {k X : Type*} [Field k] {d : ℕ} {a b : FreeAlgebra k X}
    (ha : IsFaHomogeneous d a) (hb : IsFaHomogeneous d b) :
    IsFaHomogeneous d (a - b) := by
  rw [sub_eq_add_neg]
  exact isFaHomogeneous_add ha (isFaHomogeneous_neg hb)

private theorem isFaHomogeneous_smul {k X : Type*} [Field k] {d : ℕ} (c : k) {a : FreeAlgebra k X}
    (ha : IsFaHomogeneous d a) : IsFaHomogeneous d (c • a) := by
  intro w hw
  rw [map_smul, MonoidAlgebra.coeff_smul] at hw
  exact ha w (Finsupp.support_smul hw)

private theorem isFaHomogeneous_sum {k X ι : Type*} [Field k] {d : ℕ} (s : Finset ι)
    (f : ι → FreeAlgebra k X) (hf : ∀ i ∈ s, IsFaHomogeneous d (f i)) :
    IsFaHomogeneous d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isFaHomogeneous_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact isFaHomogeneous_add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem isFaHomogeneous_algebraMap {k X : Type*} [Field k] (c : k) :
    IsFaHomogeneous 0 (algebraMap k (FreeAlgebra k X) c) := by
  intro w hw
  rw [AlgEquiv.commutes] at hw
  change w ∈ (MonoidAlgebra.single (1 : FreeMonoid X) c).coeff.support at hw
  rw [MonoidAlgebra.coeff_single] at hw
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  rw [this]
  simp

private theorem isFaHomogeneous_ι {k X : Type*} [Field k] (x : X) :
    IsFaHomogeneous 1 (FreeAlgebra.ι k x) := by
  intro w hw
  have hι : faEquiv k X (FreeAlgebra.ι k x) = MonoidAlgebra.single (FreeMonoid.of x) 1 := by
    simp [faEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [hι, MonoidAlgebra.coeff_single] at hw
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
  rw [this]
  simp

private theorem isFaHomogeneous_mul {k X : Type*} [Field k] {d₁ d₂ : ℕ} {a b : FreeAlgebra k X}
    (ha : IsFaHomogeneous d₁ a) (hb : IsFaHomogeneous d₂ b) :
    IsFaHomogeneous (d₁ + d₂) (a * b) := by
  classical
  intro w hw
  rw [Finsupp.mem_support_iff, map_mul, MonoidAlgebra.coeff_mul] at hw
  simp only [Finsupp.sum] at hw
  obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  obtain ⟨v, hv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
  have huv : u * v = w := by
    by_contra hne
    simp [hne] at huv_ne
  rw [← huv, FreeMonoid.toList_mul, List.length_append, ha u hu, hb v hv]

private theorem fm_toList_injective {X : Type*} :
    Function.Injective (FreeMonoid.toList : FreeMonoid X → List X) := by
  intro a b h
  have := congrArg FreeMonoid.ofList h
  simpa using this

private theorem isFaHomogeneous_zero_iff_algebraMap {k X : Type*} [Field k] (a : FreeAlgebra k X) :
    IsFaHomogeneous 0 a ↔ ∃ c : k, a = algebraMap k (FreeAlgebra k X) c := by
  classical
  constructor
  · intro ha
    refine ⟨(faEquiv k X a).coeff 1, ?_⟩
    apply (faEquiv k X).injective
    rw [AlgEquiv.commutes]
    ext w
    change (faEquiv k X a).coeff w =
      (MonoidAlgebra.single (1 : FreeMonoid X) ((faEquiv k X a).coeff 1)).coeff w
    rw [MonoidAlgebra.coeff_single]
    by_cases hw : w = 1
    · subst hw; simp
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => absurd h.symm hw)]
      by_contra hne
      have hmem : w ∈ (faEquiv k X a).coeff.support := Finsupp.mem_support_iff.mpr hne
      have hlen := ha w hmem
      have : FreeMonoid.toList w = [] := List.length_eq_zero_iff.mp hlen
      exact hw (fm_toList_injective (by simp [this]))
  · rintro ⟨c, rfl⟩
    exact isFaHomogeneous_algebraMap c

private theorem isFaHomogeneous_unique {k X : Type*} [Field k] {d₁ d₂ : ℕ} {a : FreeAlgebra k X}
    (ha0 : a ≠ 0) (h₁ : IsFaHomogeneous d₁ a) (h₂ : IsFaHomogeneous d₂ a) : d₁ = d₂ := by
  have hsupp : (faEquiv k X a).coeff.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply ha0
    apply (faEquiv k X).injective
    ext w
    have hemp' : (faEquiv k X a).coeff = 0 := Finsupp.support_eq_empty.mp hemp
    simp [hemp']
  obtain ⟨w, hw⟩ := hsupp
  rw [← h₁ w hw, ← h₂ w hw]

private def prependLetter {X : Type*} (x : X) (w : FreeMonoid X) : FreeMonoid X :=
  FreeMonoid.ofList (x :: FreeMonoid.toList w)

private theorem prependLetter_injective {X : Type*} (x : X) :
    Function.Injective (prependLetter x) := by
  intro w₁ w₂ h
  have h' := congrArg FreeMonoid.toList h
  simp only [prependLetter, FreeMonoid.toList_ofList, List.cons.injEq, true_and] at h'
  exact fm_toList_injective h'

private noncomputable def faLeftDeriv {k X : Type*} [Field k] (x : X) :
    FreeAlgebra k X →ₗ[k] FreeAlgebra k X where
  toFun a := (faEquiv k X).symm (MonoidAlgebra.ofCoeff
    (Finsupp.comapDomain (prependLetter x) (faEquiv k X a).coeff
      (prependLetter_injective x).injOn))
  map_add' a b := by
    apply (faEquiv k X).injective
    ext w
    simp [MonoidAlgebra.coeff_add, Finsupp.comapDomain_apply]
  map_smul' c a := by
    apply (faEquiv k X).injective
    ext w
    simp [MonoidAlgebra.coeff_smul, Finsupp.comapDomain_apply]

private theorem faLeftDeriv_coeff {k X : Type*} [Field k] (x : X)
    (a : FreeAlgebra k X) (w : FreeMonoid X) :
    (faEquiv k X (faLeftDeriv x a)).coeff w =
      (faEquiv k X a).coeff (prependLetter x w) := by
  simp [faLeftDeriv, Finsupp.comapDomain_apply]

private theorem faLeftDeriv_homog {k X : Type*} [Field k] (x : X)
    {d : ℕ} {a : FreeAlgebra k X} (ha : IsFaHomogeneous (d + 1) a) :
    IsFaHomogeneous d (faLeftDeriv x a) := by
  intro w hw
  rw [Finsupp.mem_support_iff, faLeftDeriv_coeff] at hw
  have h_len := ha (prependLetter x w) (Finsupp.mem_support_iff.mpr hw)
  simp only [prependLetter, FreeMonoid.toList_ofList, List.length_cons] at h_len
  omega

private theorem faLeftDeriv_mul_of_pos {k X : Type*} [Field k] (x : X)
    {d : ℕ} {a b : FreeAlgebra k X} (ha : IsFaHomogeneous (d + 1) a) :
    faLeftDeriv x (a * b) = faLeftDeriv x a * b := by
  classical
  apply (faEquiv k X).injective
  ext w
  rw [faLeftDeriv_coeff, map_mul, map_mul, MonoidAlgebra.coeff_mul, MonoidAlgebra.coeff_mul]
  simp only [Finsupp.sum, faLeftDeriv_coeff]
  have h_lhs : ∑ u ∈ (faEquiv k X a).coeff.support, ∑ v ∈ (faEquiv k X b).coeff.support,
      (if u * v = prependLetter x w then (faEquiv k X a).coeff u * (faEquiv k X b).coeff v else 0) =
    ∑ u ∈ (faEquiv k X a).coeff.support, ∑ v ∈ (faEquiv k X b).coeff.support,
      if ∃ u' : FreeMonoid X, u = prependLetter x u' ∧ u' * v = w
      then (faEquiv k X a).coeff u * (faEquiv k X b).coeff v else 0 := by
    refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
    have hu_len := ha u hu
    cases h : FreeMonoid.toList u with
    | nil => rw [h] at hu_len; simp at hu_len
    | cons y u_tail =>
      have h_eq : (u * v = prependLetter x w) ↔
          (∃ u' : FreeMonoid X, u = prependLetter x u' ∧ u' * v = w) := by
        constructor
        · intro huv
          have hl := congrArg FreeMonoid.toList huv
          rw [FreeMonoid.toList_mul, h, List.cons_append] at hl
          simp only [prependLetter, FreeMonoid.toList_ofList, List.cons.injEq] at hl
          rcases hl with ⟨rfl, htail⟩
          refine ⟨FreeMonoid.ofList u_tail, fm_toList_injective (by simp [h, prependLetter]),
            fm_toList_injective (by simp [htail])⟩
        · rintro ⟨u', rfl, rfl⟩
          apply fm_toList_injective
          simp [prependLetter]
      simp only [h_eq]
  rw [h_lhs]
  have h_rhs : ∑ u' ∈ (faEquiv k X (faLeftDeriv x a)).coeff.support,
      ∑ v ∈ (faEquiv k X b).coeff.support,
        (if u' * v = w then (faEquiv k X a).coeff (prependLetter x u') * (faEquiv k X b).coeff v else 0) =
    ∑ u ∈ (faEquiv k X a).coeff.support, ∑ v ∈ (faEquiv k X b).coeff.support,
      if ∃ u' : FreeMonoid X, u = prependLetter x u' ∧ u' * v = w
      then (faEquiv k X a).coeff u * (faEquiv k X b).coeff v else 0 := by
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [← Finset.sum_filter]
    refine Finset.sum_bij (fun u' _ => prependLetter x u') ?_ ?_ ?_ ?_
    · intro u' hu'
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, faLeftDeriv_coeff] at hu' ⊢
      exact ⟨hu'.1, ⟨u', rfl, hu'.2⟩⟩
    · intro u₁ _ u₂ _ h
      exact prependLetter_injective x h
    · rintro u hu
      simp only [Finset.mem_filter, Finsupp.mem_support_iff] at hu
      obtain ⟨hu_ne, ⟨u', rfl, hu'v⟩⟩ := hu
      refine ⟨u', ?_, rfl⟩
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, faLeftDeriv_coeff]
      exact ⟨hu_ne, hu'v⟩
    · intro u' _
      rfl
  exact h_rhs.symm

private theorem exists_faLeftDeriv_ne_zero {k X : Type*} [Field k]
    {d : ℕ} {a : FreeAlgebra k X} (ha : IsFaHomogeneous (d + 1) a) (ha0 : a ≠ 0) :
    ∃ x : X, faLeftDeriv x a ≠ 0 := by
  have hsupp : (faEquiv k X a).coeff.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply ha0
    apply (faEquiv k X).injective
    ext w
    have hemp' : (faEquiv k X a).coeff = 0 := Finsupp.support_eq_empty.mp hemp
    simp [hemp']
  obtain ⟨u, hu⟩ := hsupp
  have hu_len := ha u hu
  cases h : FreeMonoid.toList u with
  | nil => rw [h] at hu_len; simp at hu_len
  | cons x u' =>
    refine ⟨x, ?_⟩
    intro h0
    have h0' : (faEquiv k X (faLeftDeriv x a)).coeff (FreeMonoid.ofList u') = 0 := by
      rw [h0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [faLeftDeriv_coeff] at h0'
    have h_u : prependLetter x (FreeMonoid.ofList u') = u := by
      apply fm_toList_injective
      simp [prependLetter, h]
    rw [h_u] at h0'
    exact Finsupp.mem_support_iff.mp hu h0'

private theorem weak_algorithm_homogeneous {k X ι : Type*} [Field k] [DecidableEq ι] :
    ∀ (D : ℕ) (S : Finset ι) (t a : ι → FreeAlgebra k X) (deg : ι → ℕ),
      (∀ i ∈ S, 1 ≤ deg i) →
      (∀ i ∈ S, IsFaHomogeneous (deg i) (t i)) →
      (∀ i ∈ S, a i ≠ 0 → deg i ≤ D ∧ IsFaHomogeneous (D - deg i) (a i)) →
      (∃ i ∈ S, a i ≠ 0) →
      (∑ i ∈ S, a i * t i = 0) →
      ∃ i₀ ∈ S, t i₀ ∈ Submodule.span k
        { z | ∃ (c : FreeAlgebra k X) (j : ι), j ∈ S ∧ j ≠ i₀ ∧ z = c * t j } := by
  intro D
  induction D using Nat.strong_induction_on with | _ D ih =>
  intro S t a deg hdeg_pos ht ha hne hsum
  by_cases h_top : ∃ i₀ ∈ S, a i₀ ≠ 0 ∧ deg i₀ = D
  · obtain ⟨i₀, hi₀, ha0, hdeg0⟩ := h_top
    have ha_hom : IsFaHomogeneous 0 (a i₀) := by
      have := (ha i₀ hi₀ ha0).2
      rw [hdeg0, Nat.sub_self] at this
      exact this
    obtain ⟨c, hc⟩ := (isFaHomogeneous_zero_iff_algebraMap (a i₀)).mp ha_hom
    have hc0 : c ≠ 0 := fun h0 => ha0 (by rw [hc, h0, map_zero])
    refine ⟨i₀, hi₀, ?_⟩
    have h_eq : a i₀ * t i₀ = - ∑ j ∈ S.erase i₀, a j * t j := by
      rw [← Finset.add_sum_erase S (fun j => a j * t j) hi₀] at hsum
      exact eq_neg_of_add_eq_zero_left hsum
    have ht_eq : t i₀ = ∑ j ∈ S.erase i₀, (-c⁻¹ • a j) * t j := by
      have h_mul : c • t i₀ = a i₀ * t i₀ := by rw [hc, Algebra.smul_def]
      rw [← inv_smul_smul₀ hc0 (t i₀), h_mul, h_eq, smul_neg, Finset.smul_sum]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← neg_smul, smul_mul_assoc]
    rw [ht_eq]
    refine Submodule.sum_mem _ fun j hj => Submodule.subset_span ?_
    obtain ⟨hj_ne, hj_S⟩ := Finset.mem_erase.mp hj
    exact ⟨-c⁻¹ • a j, j, hj_S, hj_ne, rfl⟩
  · push Not at h_top
    obtain ⟨i₁, hi₁, ha₁⟩ := hne
    have hdeg₁_lt : deg i₁ < D := lt_of_le_of_ne (ha i₁ hi₁ ha₁).1 (h_top i₁ hi₁ ha₁)
    have hD_pos : 1 ≤ D := le_trans (hdeg_pos i₁ hi₁) (le_of_lt hdeg₁_lt)
    have ha₁_hom : IsFaHomogeneous ((D - deg i₁ - 1) + 1) (a i₁) := by
      have := (ha i₁ hi₁ ha₁).2
      rwa [Nat.sub_add_cancel (Nat.sub_pos_of_lt hdeg₁_lt)]
    obtain ⟨x, hx⟩ := exists_faLeftDeriv_ne_zero ha₁_hom ha₁
    have hsum' : ∑ i ∈ S, faLeftDeriv x (a i) * t i = 0 := by
      have h0 : faLeftDeriv x (∑ i ∈ S, a i * t i) = 0 := by rw [hsum, map_zero]
      rw [map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i hi => ?_
      by_cases hai : a i = 0
      · simp [hai]
      · have hdeg_lt : deg i < D := lt_of_le_of_ne (ha i hi hai).1 (h_top i hi hai)
        have hai_hom : IsFaHomogeneous ((D - deg i - 1) + 1) (a i) := by
          have := (ha i hi hai).2
          rwa [Nat.sub_add_cancel (Nat.sub_pos_of_lt hdeg_lt)]
        exact (faLeftDeriv_mul_of_pos x hai_hom).symm
    refine ih (D - 1) (Nat.sub_lt hD_pos Nat.one_pos) S t (fun i => faLeftDeriv x (a i)) deg
      hdeg_pos ht ?_ ⟨i₁, hi₁, hx⟩ hsum'
    intro i hi hfa_ne
    have hai : a i ≠ 0 := fun h0 => hfa_ne (by rw [h0, map_zero])
    have hdeg_lt : deg i < D := lt_of_le_of_ne (ha i hi hai).1 (h_top i hi hai)
    have hdeg_le' : deg i ≤ D - 1 := Nat.le_sub_one_of_lt hdeg_lt
    refine ⟨hdeg_le', ?_⟩
    have hai_hom : IsFaHomogeneous ((D - deg i - 1) + 1) (a i) := by
      have := (ha i hi hai).2
      rwa [Nat.sub_add_cancel (Nat.sub_pos_of_lt hdeg_lt)]
    have h_res := faLeftDeriv_homog x hai_hom
    rwa [show D - deg i - 1 = (D - 1) - deg i by omega] at h_res

private theorem isFaHomogeneous_sum_eq_zero {k X : Type*} [Field k]
    (f : ℕ → FreeAlgebra k X) (hf : ∀ d, IsFaHomogeneous d (f d))
    (s : Finset ℕ) (hsum : ∑ d ∈ s, f d = 0) :
    ∀ d ∈ s, f d = 0 := by
  classical
  intro d hd
  apply (faEquiv k X).injective
  ext w
  rw [map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  by_cases hlen : (FreeMonoid.toList w).length = d
  · have h0 : (faEquiv k X (∑ d' ∈ s, f d')).coeff w = 0 := by
      rw [hsum, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    rw [map_sum, MonoidAlgebra.coeff_sum] at h0
    simp only [Finset.sum_apply'] at h0
    -- Use Finset.sum_eq_single d
    have h_single : ∑ d' ∈ s, (faEquiv k X (f d')).coeff w = (faEquiv k X (f d)).coeff w := by
      refine Finset.sum_eq_single d ?_ (fun h => absurd hd h)
      intro d' _ hd'
      by_contra hne
      have hw_supp : w ∈ (faEquiv k X (f d')).coeff.support := Finsupp.mem_support_iff.mpr hne
      have := hf d' w hw_supp
      omega
    -- Wait: MonoidAlgebra.coeff_sum produces Finsupp.sum, let's check:
    rw [← h_single]
    exact h0
  · by_contra hne
    have hw_supp : w ∈ (faEquiv k X (f d)).coeff.support := Finsupp.mem_support_iff.mpr hne
    exact hlen (hf d w hw_supp)

private def wDeg {T : Type*} (deg : T → ℕ) (w : FreeMonoid T) : ℕ :=
  ((FreeMonoid.toList w).map deg).sum

private theorem wDeg_one {T : Type*} (deg : T → ℕ) : wDeg deg 1 = 0 := by
  simp [wDeg]

private theorem wDeg_of {T : Type*} (deg : T → ℕ) (i : T) : wDeg deg (FreeMonoid.of i) = deg i := by
  simp [wDeg]

private theorem wDeg_mul {T : Type*} (deg : T → ℕ) (u v : FreeMonoid T) :
    wDeg deg (u * v) = wDeg deg u + wDeg deg v := by
  simp [wDeg, FreeMonoid.toList_mul]

private theorem freeAlgebra_lift_injective_of_homogeneous_independent
    {k T X : Type*} [Field k] (t : T → FreeAlgebra k X) (deg : T → ℕ)
    (hdeg_pos : ∀ i : T, 1 ≤ deg i)
    (ht : ∀ i : T, IsFaHomogeneous (deg i) (t i))
    (h_indep : ∀ i : T, t i ∉ Submodule.span k
      { z | ∃ (c : FreeAlgebra k X) (j : T), j ≠ i ∧ z = c * t j }) :
    Function.Injective (FreeAlgebra.lift k t : FreeAlgebra k T →ₐ[k] FreeAlgebra k X) := by
  classical
  rw [injective_iff_map_eq_zero]
  suffices h_main : ∀ (D : ℕ) (P : FreeAlgebra k T),
      (∀ w ∈ (faEquiv k T P).coeff.support, wDeg deg w ≤ D) →
      FreeAlgebra.lift k t P = 0 → P = 0 by
    intro P hP
    by_cases hP0 : P = 0
    · exact hP0
    · have hsupp : (faEquiv k T P).coeff.support.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        apply hP0
        apply (faEquiv k T).injective
        ext w
        have hemp' : (faEquiv k T P).coeff = 0 := Finsupp.support_eq_empty.mp hemp
        simp [hemp']
      let s : Finset ℕ := (faEquiv k T P).coeff.support.image (wDeg deg)
      have hs_ne : s.Nonempty := hsupp.image (wDeg deg)
      exact h_main (s.max' hs_ne) P (fun w hw => Finset.le_max' s _ (Finset.mem_image_of_mem _ hw)) hP
  intro D
  induction D using Nat.strong_induction_on with | _ D ih =>
  intro P hP_deg hP
  let comp (d : ℕ) : FreeAlgebra k T :=
    (faEquiv k T).symm (MonoidAlgebra.ofCoeff
      (Finsupp.filter (fun w => wDeg deg w = d) (faEquiv k T P).coeff))
  by_cases hPD0 : comp D = 0
  · by_cases hD0 : D = 0
    · apply (faEquiv k T).injective
      ext w
      rw [map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hw : w ∈ (faEquiv k T P).coeff.support
      · have hle := hP_deg w hw
        have heq : wDeg deg w = D := by omega
        have hc0 : (faEquiv k T (comp D)).coeff w = 0 := by
          rw [hPD0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        simpa [comp, Finsupp.filter_apply, heq] using hc0
      · exact Finsupp.notMem_support_iff.mp hw
    · refine ih (D - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hD0) Nat.one_pos) P ?_ hP
      intro w hw
      have hle := hP_deg w hw
      have hne : wDeg deg w ≠ D := by
        intro heq
        have hc0 : (faEquiv k T (comp D)).coeff w = 0 := by
          rw [hPD0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.filter_apply, heq] at hc0
        simp at hc0
        exact Finsupp.mem_support_iff.mp hw hc0
      omega
  · exfalso
    let s : Finset ℕ := Finset.range (D + 1)
    have hD_mem : D ∈ s := Finset.mem_range.mpr (Nat.lt_succ_self D)
    have h_comp_sum : P = ∑ d ∈ s, comp d := by
      apply (faEquiv k T).injective
      ext w
      rw [map_sum, MonoidAlgebra.coeff_sum]
      simp only [Finset.sum_apply', comp, AlgEquiv.apply_symm_apply,
        Finsupp.filter_apply]
      by_cases hw_supp : w ∈ (faEquiv k T P).coeff.support
      · have hw_s : wDeg deg w ∈ s := Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_deg w hw_supp))
        rw [Finset.sum_eq_single (wDeg deg w)]
        · simp
        · intro d _ hd
          simp [ite_eq_right_iff.mpr (fun (h : wDeg deg w = d) => absurd h.symm hd)]
        · intro h; exact absurd hw_s h
      · have h0 : (faEquiv k T P).coeff w = 0 := Finsupp.notMem_support_iff.mp hw_supp
        simp [h0]
    have h_word : ∀ (u : FreeMonoid T),
        IsFaHomogeneous (wDeg deg u) (FreeAlgebra.lift k t ((faEquiv k T).symm (MonoidAlgebra.single u 1))) := by
      intro u
      have hu_list : FreeMonoid.ofList (FreeMonoid.toList u) = u := FreeMonoid.ofList_toList u
      rw [← hu_list]
      have h_wdeg_list : wDeg deg (FreeMonoid.ofList (FreeMonoid.toList u)) =
          ((FreeMonoid.toList u).map deg).sum := by simp [wDeg]
      rw [h_wdeg_list]
      induction (FreeMonoid.toList u) with
      | nil =>
        simp only [List.map_nil, List.sum_nil]
        have h1 : (faEquiv k T).symm (MonoidAlgebra.single (FreeMonoid.ofList []) (1 : k)) = 1 := by
          apply (faEquiv k T).injective
          simp [MonoidAlgebra.one_def]
        rw [h1, map_one]
        simpa using isFaHomogeneous_algebraMap (k := k) (X := X) 1
      | @cons i l ihl =>
        simp only [List.map_cons, List.sum_cons]
        have h_cons : (faEquiv k T).symm (MonoidAlgebra.single (FreeMonoid.ofList (i :: l)) (1 : k)) =
            FreeAlgebra.ι k i * (faEquiv k T).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1) := by
          apply (faEquiv k T).injective
          rw [map_mul, AlgEquiv.apply_symm_apply]
          have hι : faEquiv k T (FreeAlgebra.ι k i) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
            simp [faEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
          rw [hι, AlgEquiv.apply_symm_apply, MonoidAlgebra.single_mul_single, one_mul]
          congr 1
        rw [h_cons, map_mul, FreeAlgebra.lift_ι_apply]
        exact isFaHomogeneous_mul (ht i) ihl
    have h_lift_hom_of : ∀ (a : FreeAlgebra k T) (d : ℕ),
        (∀ w ∈ (faEquiv k T a).coeff.support, wDeg deg w = d) →
        IsFaHomogeneous d (FreeAlgebra.lift k t a) := by
      intro a d ha
      have h_eq : a = ∑ w ∈ (faEquiv k T a).coeff.support,
          (faEquiv k T a).coeff w • (faEquiv k T).symm (MonoidAlgebra.single w 1) := by
        apply (faEquiv k T).injective
        ext u
        rw [map_sum, MonoidAlgebra.coeff_sum]
        simp only [Finset.sum_apply', map_smul, AlgEquiv.apply_symm_apply,
          MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hu : u ∈ (faEquiv k T a).coeff.support
        · rw [Finset.sum_eq_single u (fun v _ hv => ite_eq_right_iff.mpr (fun h => absurd h hv)) (fun h => absurd hu h)]
          simp
        · simp [Finsupp.notMem_support_iff.mp hu]
      rw [h_eq, map_sum]
      refine isFaHomogeneous_sum _ _ fun w hw => ?_
      rw [map_smul, ← ha w hw]
      exact isFaHomogeneous_smul _ (h_word w)
    have h_lift_hom : ∀ d : ℕ, IsFaHomogeneous d (FreeAlgebra.lift k t (comp d)) := by
      intro d
      refine h_lift_hom_of (comp d) d fun w hw => ?_
      simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
        Finsupp.filter_apply] at hw
      by_contra hne
      simp [hne] at hw
    have h_sum_zero : ∑ d ∈ s, FreeAlgebra.lift k t (comp d) = 0 := by
      rw [← map_sum, ← h_comp_sum, hP]
    have hPD_lift : FreeAlgebra.lift k t (comp D) = 0 :=
      isFaHomogeneous_sum_eq_zero (fun d => FreeAlgebra.lift k t (comp d)) h_lift_hom s h_sum_zero D hD_mem
    have hPD_supp : (faEquiv k T (comp D)).coeff.support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      apply hPD0
      apply (faEquiv k T).injective
      ext w
      have hemp' : (faEquiv k T (comp D)).coeff = 0 := Finsupp.support_eq_empty.mp hemp
      simp [hemp']
    have hD_pos : 1 ≤ D := by
      by_contra hD0
      have hD_eq0 : D = 0 := by omega
      obtain ⟨w₀, hw₀⟩ := hPD_supp
      have hw₀_deg : wDeg deg w₀ = 0 := by
        simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
          Finsupp.filter_apply, hD_eq0] at hw₀
        by_contra hne
        simp [hne] at hw₀
      have hw₀_nil : FreeMonoid.toList w₀ = [] := by
        cases h : FreeMonoid.toList w₀ with
        | nil => rfl
        | cons i l =>
          have h1 : 1 ≤ wDeg deg w₀ := by
            simp only [wDeg, h, List.map_cons, List.sum_cons]
            exact Nat.le_add_right_of_le (hdeg_pos i)
          omega
      have hPD_c : comp D = algebraMap k (FreeAlgebra k T) ((faEquiv k T P).coeff 1) := by
        apply (faEquiv k T).injective
        ext w
        rw [AlgEquiv.commutes]
        simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.filter_apply]
        change (if wDeg deg w = D then (faEquiv k T P).coeff w else 0) =
          (MonoidAlgebra.single (1 : FreeMonoid T) ((faEquiv k T P).coeff 1)).coeff w
        rw [MonoidAlgebra.coeff_single]
        by_cases hw : w = 1
        · subst hw; rw [wDeg_one, hD_eq0]; simp
        · simp only [Finsupp.single_apply, Ne.symm hw, ↓reduceIte]
          split_ifs with hdw
          · exfalso
            rw [hD_eq0] at hdw
            cases h : FreeMonoid.toList w with
            | nil => exact hw (fm_toList_injective (by simp [h]))
            | cons i l =>
              have h1 : 1 ≤ wDeg deg w := by
                simp only [wDeg, h, List.map_cons, List.sum_cons]
                exact Nat.le_add_right_of_le (hdeg_pos i)
              omega
          · rfl
      have hc1_ne : (faEquiv k T P).coeff 1 ≠ 0 := by
        have hw₀_1 : w₀ = 1 := fm_toList_injective (by simp [hw₀_nil])
        rw [← hw₀_1]
        simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
          Finsupp.filter_apply] at hw₀
        split_ifs at hw₀ with hdw
        · exact hw₀
        · exact absurd rfl hw₀
      have h_alg_0 : algebraMap k (FreeAlgebra k X) ((faEquiv k T P).coeff 1) = 0 := by
        rw [← AlgHom.commutes (FreeAlgebra.lift k t), ← hPD_c, hPD_lift]
      apply hc1_ne
      have h_inj : Function.Injective (algebraMap k (FreeAlgebra k X)) := RingHom.injective _
      exact h_inj (by simpa using h_alg_0)
    let S : Finset T := (faEquiv k T (comp D)).coeff.support.biUnion
      (fun w => (FreeMonoid.toList w).getLast?.toFinset)
    let appendLetter (i : T) (u : FreeMonoid T) : FreeMonoid T := u * FreeMonoid.of i
    have h_app_inj : ∀ i : T, Function.Injective (appendLetter i) := by
      intro i u₁ u₂ h
      have h' := congrArg FreeMonoid.toList h
      simp only [appendLetter, FreeMonoid.toList_mul, FreeMonoid.toList_of] at h'
      exact fm_toList_injective (List.append_inj_left' h' rfl)
    let Q (i : T) : FreeAlgebra k T :=
      (faEquiv k T).symm (MonoidAlgebra.ofCoeff
        (Finsupp.comapDomain (appendLetter i) (faEquiv k T (comp D)).coeff (h_app_inj i).injOn))
    have hPD_decomp : comp D = ∑ i ∈ S, Q i * FreeAlgebra.ι k i := by
      apply (faEquiv k T).injective
      ext w
      rw [map_sum, MonoidAlgebra.coeff_sum]
      simp only [Finset.sum_apply']
      have h_term : ∀ i : T, (faEquiv k T (Q i * FreeAlgebra.ι k i)).coeff w =
          if ∃ u : FreeMonoid T, w = appendLetter i u then (faEquiv k T (comp D)).coeff w else 0 := by
        intro i
        rw [map_mul]
        have hι : faEquiv k T (FreeAlgebra.ι k i) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
          simp [faEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
        rw [hι, MonoidAlgebra.coeff_mul]
        simp only [Finsupp.sum]
        have h_single_supp : (MonoidAlgebra.single (FreeMonoid.of i) (1 : k)).coeff.support =
            {FreeMonoid.of i} := by
          ext z
          simp [MonoidAlgebra.coeff_single, eq_comm]
        rw [Finset.sum_congr rfl fun u _ => by rw [h_single_supp, Finset.sum_singleton]]
        simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]
        by_cases hex : ∃ u : FreeMonoid T, w = appendLetter i u
        · rw [ite_eq_left_iff.mpr (fun h => absurd hex h)]
          obtain ⟨u, rfl⟩ := hex
          by_cases hu : u ∈ (faEquiv k T (Q i)).coeff.support
          · rw [Finset.sum_eq_single u]
            · simp [Q, Finsupp.comapDomain_apply, appendLetter]
            · intro u' _ hu'
              change (if appendLetter i u' = appendLetter i u then (faEquiv k T (Q i)).coeff u' else 0) = 0
              rw [ite_eq_right_iff]
              intro h
              exact absurd (h_app_inj i h) hu'
            · intro h; exact absurd hu h
          · have hc0 : (faEquiv k T (comp D)).coeff (appendLetter i u) = 0 := by
              have := Finsupp.notMem_support_iff.mp hu
              simpa [Q, Finsupp.comapDomain_apply] using this
            rw [hc0]
            refine Finset.sum_eq_zero fun u' hu' => ?_
            split_ifs with heq
            · exact absurd (h_app_inj i heq) (fun h => hu (h ▸ hu'))
            · rfl
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hex)]
          refine Finset.sum_eq_zero fun u' _ => ?_
          exact ite_eq_right_iff.mpr (fun h => absurd ⟨u', h.symm⟩ hex)
      rw [Finset.sum_congr rfl (fun i _ => h_term i)]
      by_cases hw_supp : w ∈ (faEquiv k T (comp D)).coeff.support
      · have hw_deg : wDeg deg w = D := by
          simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
            Finsupp.filter_apply] at hw_supp
          by_contra hne
          simp [hne] at hw_supp
        have hw_ne_nil : FreeMonoid.toList w ≠ [] := by
          intro hnil
          have : wDeg deg w = 0 := by simp [wDeg, hnil]
          omega
        let i₀ := (FreeMonoid.toList w).getLast hw_ne_nil
        have hi₀_S : i₀ ∈ S := by
          refine Finset.mem_biUnion.mpr ⟨w, hw_supp, ?_⟩
          rw [List.getLast?_eq_some_getLast hw_ne_nil]
          simp [i₀]
        have h_app_i₀ : ∃ u : FreeMonoid T, w = appendLetter i₀ u := by
          refine ⟨FreeMonoid.ofList (FreeMonoid.toList w).dropLast, ?_⟩
          apply fm_toList_injective
          simp [appendLetter, i₀, List.dropLast_append_getLast hw_ne_nil]
        rw [Finset.sum_eq_single i₀]
        · simp [h_app_i₀]
        · intro i _ hi
          refine ite_eq_right_iff.mpr ?_
          rintro ⟨u, hu⟩
          exfalso
          apply hi
          have hl := congrArg FreeMonoid.toList hu
          simp only [appendLetter, FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
          have := congrArg (fun l => l.getLast?) hl
          rw [List.getLast?_eq_some_getLast hw_ne_nil, List.getLast?_append_of_ne_nil _ (by simp)] at this
          simp only [List.getLast?_singleton, Option.some.injEq] at this
          exact this.symm
        · intro h; exact absurd hi₀_S h
      · have hc0 : (faEquiv k T (comp D)).coeff w = 0 := Finsupp.notMem_support_iff.mp hw_supp
        rw [hc0]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        split_ifs <;> simp
    have hQ_sum : ∑ i ∈ S, FreeAlgebra.lift k t (Q i) * t i = 0 := by
      have h0 : FreeAlgebra.lift k t (comp D) = 0 := hPD_lift
      rw [hPD_decomp, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, FreeAlgebra.lift_ι_apply]
    have hQ_deg : ∀ i ∈ S, ∀ u ∈ (faEquiv k T (Q i)).coeff.support, wDeg deg u + deg i = D := by
      intro i _ u hu
      simp only [Q, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
        Finsupp.comapDomain_apply] at hu
      have hu_supp : appendLetter i u ∈ (faEquiv k T (comp D)).coeff.support :=
        Finsupp.mem_support_iff.mpr hu
      have h_eq : wDeg deg (appendLetter i u) = D := by
        simp only [comp, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
          Finsupp.filter_apply] at hu_supp
        by_contra hne
        simp [hne] at hu_supp
      dsimp only [appendLetter] at h_eq
      rwa [wDeg_mul, wDeg_of] at h_eq
    have hQ_ne : ∃ i ∈ S, FreeAlgebra.lift k t (Q i) ≠ 0 := by
      obtain ⟨i, hi, hQi⟩ : ∃ i ∈ S, Q i ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply hPD0
        rw [hPD_decomp]
        exact Finset.sum_eq_zero fun i hi => by rw [h_all i hi, zero_mul]
      refine ⟨i, hi, fun hlift => hQi ?_⟩
      refine ih (D - deg i) ?_ (Q i) ?_ hlift
      · exact Nat.sub_lt hD_pos (hdeg_pos i)
      · intro u hu
        have := hQ_deg i hi u hu
        omega
    have hQ_hom : ∀ i ∈ S, FreeAlgebra.lift k t (Q i) ≠ 0 →
        deg i ≤ D ∧ IsFaHomogeneous (D - deg i) (FreeAlgebra.lift k t (Q i)) := by
      intro i hi hne
      have h_ex : (faEquiv k T (Q i)).coeff.support.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        apply hne
        have hQ0 : Q i = 0 := by
          apply (faEquiv k T).injective
          ext w
          have hemp' : (faEquiv k T (Q i)).coeff = 0 := Finsupp.support_eq_empty.mp hemp
          simp [hemp']
        rw [hQ0, map_zero]
      obtain ⟨u₀, hu₀⟩ := h_ex
      have h_le : deg i ≤ D := by have := hQ_deg i hi u₀ hu₀; omega
      refine ⟨h_le, h_lift_hom_of (Q i) (D - deg i) fun u hu => ?_⟩
      have := hQ_deg i hi u hu
      omega
    obtain ⟨i₀, hi₀, hi₀_mem⟩ := weak_algorithm_homogeneous D S t
      (fun i => FreeAlgebra.lift k t (Q i)) deg (fun i _ => hdeg_pos i) (fun i _ => ht i)
      hQ_hom hQ_ne hQ_sum
    exact h_indep i₀ (Submodule.span_mono (by
      rintro z ⟨c, j, _, hj_ne, rfl⟩
      exact ⟨c, j, hj_ne, rfl⟩) hi₀_mem)

end FreeAlgebraWeakAlg

section Grading

private local instance {A : Type*} [Ring A] : LieRing A := LieRing.ofAssociativeRing

private local instance {k A : Type*} [CommRing k] [Ring A] [Algebra k A] : LieAlgebra k A :=
  LieAlgebra.ofAssociativeAlgebra

private def lieHomogeneous (k X : Type*) [Field k] (d : ℕ) : Submodule k (FreeLieAlgebra k X) where
  carrier := { x | IsFaHomogeneous d (freeLieToFreeAlg k X x) }
  add_mem' ha hb := by
    change IsFaHomogeneous d (freeLieToFreeAlg k X (_ + _))
    rw [map_add]
    exact isFaHomogeneous_add ha hb
  zero_mem' := by
    change IsFaHomogeneous d (freeLieToFreeAlg k X 0)
    rw [map_zero]
    exact isFaHomogeneous_zero d
  smul_mem' c x hx := by
    change IsFaHomogeneous d (freeLieToFreeAlg k X (c • x))
    rw [map_smul]
    exact isFaHomogeneous_smul c hx

private theorem lieHomogeneous_bracket {k X : Type*} [Field k] {d₁ d₂ : ℕ}
    {x y : FreeLieAlgebra k X} (hx : x ∈ lieHomogeneous k X d₁) (hy : y ∈ lieHomogeneous k X d₂) :
    ⁅x, y⁆ ∈ lieHomogeneous k X (d₁ + d₂) := by
  change IsFaHomogeneous (d₁ + d₂) (freeLieToFreeAlg k X ⁅x, y⁆)
  rw [LieHom.map_lie]
  change IsFaHomogeneous (d₁ + d₂) (freeLieToFreeAlg k X x * freeLieToFreeAlg k X y -
    freeLieToFreeAlg k X y * freeLieToFreeAlg k X x)
  refine isFaHomogeneous_sub (isFaHomogeneous_mul hx hy) ?_
  rw [add_comm d₁ d₂]
  exact isFaHomogeneous_mul hy hx

private theorem freeLie_subalgebra_eq_top_of_of_mem {k X : Type*} [Field k]
    (H : LieSubalgebra k (FreeLieAlgebra k X))
    (hof : ∀ a : X, FreeLieAlgebra.of k a ∈ H) : ∀ x : FreeLieAlgebra k X, x ∈ H := by
  intro x
  let g : FreeLieAlgebra k X →ₗ⁅k⁆ H := FreeLieAlgebra.lift k fun a => ⟨FreeLieAlgebra.of k a, hof a⟩
  have h_comp : H.incl.comp g = LieHom.id := by
    apply FreeLieAlgebra.hom_ext
    intro a
    simp [g]
  have hx : x = H.incl (g x) := by
    have := LieHom.congr_fun h_comp x
    simpa using this.symm
  rw [hx]
  exact (g x).2

private theorem lieHomog_decomp_exists_unique {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    ∃! (f : ℕ →₀ FreeLieAlgebra k X),
      (∀ d, f d ∈ lieHomogeneous k X d) ∧ f 0 = 0 ∧ f.sum (fun _ y => y) = x := by
  classical
  have h_uniq : ∀ (f g : ℕ →₀ FreeLieAlgebra k X),
      (∀ d, f d ∈ lieHomogeneous k X d) → f.sum (fun _ y => y) = x →
      (∀ d, g d ∈ lieHomogeneous k X d) → g.sum (fun _ y => y) = x → f = g := by
    intro f g hf hfs hg hgs
    have hsum : ∑ d ∈ f.support ∪ g.support, freeLieToFreeAlg k X (f d - g d) = 0 := by
      rw [← map_sum]
      have h0 : ∑ d ∈ f.support ∪ g.support, (f d - g d) = 0 := by
        rw [Finset.sum_sub_distrib]
        have hf' : ∑ d ∈ f.support ∪ g.support, f d = f.sum (fun _ y => y) :=
          (Finset.sum_subset Finset.subset_union_left (fun d _ hd =>
            Finsupp.notMem_support_iff.mp hd)).symm
        have hg' : ∑ d ∈ f.support ∪ g.support, g d = g.sum (fun _ y => y) :=
          (Finset.sum_subset Finset.subset_union_right (fun d _ hd =>
            Finsupp.notMem_support_iff.mp hd)).symm
        rw [hf', hg', hfs, hgs, sub_self]
      rw [h0, map_zero]
    have h_hom : ∀ d, IsFaHomogeneous d (freeLieToFreeAlg k X (f d - g d)) := fun d =>
      (lieHomogeneous k X d).sub_mem (hf d) (hg d)
    have h_all := isFaHomogeneous_sum_eq_zero _ h_hom _ hsum
    ext d
    by_cases hd : d ∈ f.support ∪ g.support
    · exact sub_eq_zero.mp (freeLieToFreeAlg_injective k X (by simpa using h_all d hd))
    · have hfd : f d = 0 := Finsupp.notMem_support_iff.mp (fun h => hd (Finset.mem_union_left _ h))
      have hgd : g d = 0 := Finsupp.notMem_support_iff.mp (fun h => hd (Finset.mem_union_right _ h))
      rw [hfd, hgd]
  let H_ex : LieSubalgebra k (FreeLieAlgebra k X) :=
    { carrier := { y | ∃ f : ℕ →₀ FreeLieAlgebra k X,
        (∀ d, f d ∈ lieHomogeneous k X d) ∧ f 0 = 0 ∧ f.sum (fun _ z => z) = y }
      zero_mem' := ⟨0, fun d => (lieHomogeneous k X d).zero_mem, rfl, by simp⟩
      add_mem' := by
        rintro a b ⟨f, hf1, hf2, hf3⟩ ⟨g, hg1, hg2, hg3⟩
        refine ⟨f + g, fun d => (lieHomogeneous k X d).add_mem (hf1 d) (hg1 d), by simp [hf2, hg2], ?_⟩
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hf3, hg3]
      smul_mem' := by
        rintro c a ⟨f, hf1, hf2, hf3⟩
        refine ⟨c • f, fun d => (lieHomogeneous k X d).smul_mem c (hf1 d), by simp [hf2], ?_⟩
        rw [Finsupp.sum_smul_index' (fun _ => rfl), ← Finsupp.smul_sum, hf3]
      lie_mem' := by
        rintro a b ⟨f, hf1, hf2, hf3⟩ ⟨g, hg1, hg2, hg3⟩
        let h := f.sum fun d₁ y₁ => g.sum fun d₂ y₂ => Finsupp.single (d₁ + d₂) ⁅y₁, y₂⁆
        refine ⟨h, ?_, ?_, ?_⟩
        · intro d
          dsimp only [h]
          simp only [Finsupp.sum, Finset.sum_apply']
          refine (lieHomogeneous k X d).sum_mem fun d₁ _ =>
            (lieHomogeneous k X d).sum_mem fun d₂ _ => ?_
          rw [Finsupp.single_apply]
          split_ifs with hd
          · subst hd; exact lieHomogeneous_bracket (hf1 d₁) (hg1 d₂)
          · exact (lieHomogeneous k X d).zero_mem
        · dsimp only [h]
          simp only [Finsupp.sum, Finset.sum_apply']
          refine Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => ?_
          have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 =>
            Finsupp.mem_support_iff.mp hd₁ (by rw [h0, hf2])
          have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 =>
            Finsupp.mem_support_iff.mp hd₂ (by rw [h0, hg2])
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => by omega)]
        · dsimp only [h]
          have h_sum_finsupp : ∀ (s' : Finset ℕ) (F : ℕ → ℕ →₀ FreeLieAlgebra k X),
              (∑ i ∈ s', F i).sum (fun _ y => y) = ∑ i ∈ s', (F i).sum (fun _ y => y) := by
            intro s' F
            induction s' using Finset.induction_on with
            | empty => simp
            | @insert a s' ha ihs =>
              rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
                ihs, Finset.sum_insert ha]
          change (∑ d₁ ∈ f.support, ∑ d₂ ∈ g.support,
              Finsupp.single (d₁ + d₂) ⁅f d₁, g d₂⁆).sum (fun _ y => y) = ⁅a, b⁆
          rw [h_sum_finsupp, ← hf3, ← hg3, Finsupp.sum, sum_lie]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [h_sum_finsupp, Finsupp.sum, lie_sum]
          refine Finset.sum_congr rfl fun d₂ _ => by simp }
  have h_ex : x ∈ H_ex := by
    refine freeLie_subalgebra_eq_top_of_of_mem H_ex (fun a => ?_) x
    refine ⟨Finsupp.single 1 (FreeLieAlgebra.of k a), ?_, by simp, by simp⟩
    intro d
    rw [Finsupp.single_apply]
    split_ifs with hd
    · subst hd
      change IsFaHomogeneous 1 (freeLieToFreeAlg k X (FreeLieAlgebra.of k a))
      simp only [freeLieToFreeAlg, FreeLieAlgebra.lift_of_apply]
      exact isFaHomogeneous_ι a
    · exact (lieHomogeneous k X d).zero_mem
  obtain ⟨f, hf1, hf2, hf3⟩ := h_ex
  exact ⟨f, ⟨hf1, hf2, hf3⟩, fun g ⟨hg1, _, hg3⟩ => (h_uniq f g hf1 hf3 hg1 hg3).symm⟩

private noncomputable def lieHomogDecomp {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    ℕ →₀ FreeLieAlgebra k X :=
  Classical.choose (lieHomog_decomp_exists_unique x).exists

private theorem lieHomogDecomp_mem {k X : Type*} [Field k] (x : FreeLieAlgebra k X) (d : ℕ) :
    lieHomogDecomp x d ∈ lieHomogeneous k X d :=
  (Classical.choose_spec (lieHomog_decomp_exists_unique x).exists).1 d

private theorem lieHomogDecomp_zero_deg {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    lieHomogDecomp x 0 = 0 :=
  (Classical.choose_spec (lieHomog_decomp_exists_unique x).exists).2.1

private theorem lieHomogDecomp_sum {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    (lieHomogDecomp x).sum (fun _ y => y) = x :=
  (Classical.choose_spec (lieHomog_decomp_exists_unique x).exists).2.2

private theorem lieHomogDecomp_eq_of {k X : Type*} [Field k] {x : FreeLieAlgebra k X}
    {f : ℕ →₀ FreeLieAlgebra k X}
    (hf1 : ∀ d, f d ∈ lieHomogeneous k X d) (hf2 : f 0 = 0) (hf3 : f.sum (fun _ y => y) = x) :
    lieHomogDecomp x = f :=
  (lieHomog_decomp_exists_unique x).unique
    (Classical.choose_spec (lieHomog_decomp_exists_unique x).exists) ⟨hf1, hf2, hf3⟩

private theorem lieHomogDecomp_add {k X : Type*} [Field k] (x y : FreeLieAlgebra k X) :
    lieHomogDecomp (x + y) = lieHomogDecomp x + lieHomogDecomp y := by
  refine lieHomogDecomp_eq_of (fun d => (lieHomogeneous k X d).add_mem
    (lieHomogDecomp_mem x d) (lieHomogDecomp_mem y d)) ?_ ?_
  · simp [lieHomogDecomp_zero_deg]
  · rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      lieHomogDecomp_sum, lieHomogDecomp_sum]

private theorem lieHomogDecomp_smul {k X : Type*} [Field k] (c : k) (x : FreeLieAlgebra k X) :
    lieHomogDecomp (c • x) = c • lieHomogDecomp x := by
  refine lieHomogDecomp_eq_of (fun d => (lieHomogeneous k X d).smul_mem c
    (lieHomogDecomp_mem x d)) ?_ ?_
  · simp [lieHomogDecomp_zero_deg]
  · rw [Finsupp.sum_smul_index' (fun _ => rfl), ← Finsupp.smul_sum, lieHomogDecomp_sum]

private theorem lieHomogDecomp_of_mem {k X : Type*} [Field k] {x : FreeLieAlgebra k X} {d : ℕ}
    (hx : x ∈ lieHomogeneous k X d) (hd : 1 ≤ d) :
    lieHomogDecomp x = Finsupp.single d x := by
  refine lieHomogDecomp_eq_of ?_ ?_ (by simp)
  · intro d'
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hx
    · exact (lieHomogeneous k X d').zero_mem
  · rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h => by omega)]

private theorem lieHomogeneous_zero_eq_bot {k X : Type*} [Field k] :
    lieHomogeneous k X 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot, ← lieHomogDecomp_sum x, Finsupp.sum]
  refine Finset.sum_eq_zero fun d hd => ?_
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 =>
    Finsupp.mem_support_iff.mp hd (by rw [h0, lieHomogDecomp_zero_deg])
  have hsum : ∑ d' ∈ (lieHomogDecomp x).support ∪ {0},
      freeLieToFreeAlg k X (if d' = 0 then -x else lieHomogDecomp x d') = 0 := by
    rw [← map_sum]
    have h0 : ∑ d' ∈ (lieHomogDecomp x).support ∪ {0},
        (if d' = 0 then -x else lieHomogDecomp x d') = 0 := by
      have h_split : ∑ d' ∈ (lieHomogDecomp x).support ∪ {0},
          (if d' = 0 then -x else lieHomogDecomp x d') =
          (-x) + ∑ d' ∈ ((lieHomogDecomp x).support ∪ {0}).erase 0, lieHomogDecomp x d' := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_union_right _ (Finset.mem_singleton_self 0))]
        simp only [↓reduceIte]
        congr 1
        refine Finset.sum_congr rfl fun d' hd' => ?_
        exact ite_eq_right_iff.mpr (fun h => absurd h (Finset.mem_erase.mp hd').1)
      rw [h_split]
      have h_sub : ∑ d' ∈ ((lieHomogDecomp x).support ∪ {0}).erase 0, lieHomogDecomp x d' =
          (lieHomogDecomp x).sum (fun _ y => y) := by
        rw [Finsupp.sum]
        refine (Finset.sum_subset ?_ ?_).symm
        · intro d' hd'
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_union_left _ hd'⟩
          intro h0; exact Finsupp.mem_support_iff.mp hd' (by rw [h0, lieHomogDecomp_zero_deg])
        · intro d' _ h_not
          exact Finsupp.notMem_support_iff.mp h_not
      rw [h_sub, lieHomogDecomp_sum, neg_add_cancel]
    rw [h0, map_zero]
  have h_hom : ∀ d', IsFaHomogeneous d'
      (freeLieToFreeAlg k X (if d' = 0 then -x else lieHomogDecomp x d')) := by
    intro d'
    split_ifs with h0
    · subst h0; exact (lieHomogeneous k X 0).neg_mem hx
    · exact lieHomogDecomp_mem x d'
  have h0_d := isFaHomogeneous_sum_eq_zero _ h_hom _ hsum d (Finset.mem_union_left _ hd)
  rw [ite_eq_right_iff.mpr (fun h => by omega)] at h0_d
  exact freeLieToFreeAlg_injective k X (by simpa using h0_d)

private noncomputable def lieDeg {k X : Type*} [Field k] (x : FreeLieAlgebra k X) : ℕ :=
  if h : (lieHomogDecomp x).support.Nonempty then (lieHomogDecomp x).support.max' h else 0

private noncomputable def lieTopPart {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    FreeLieAlgebra k X :=
  lieHomogDecomp x (lieDeg x)

private theorem lieDeg_zero {k X : Type*} [Field k] : lieDeg (0 : FreeLieAlgebra k X) = 0 := by
  have h0 : lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
    lieHomogDecomp_eq_of (fun d => (lieHomogeneous k X d).zero_mem) rfl (by simp)
  simp [lieDeg, h0]

private theorem lieDeg_pos_of_ne_zero {k X : Type*} [Field k] {x : FreeLieAlgebra k X}
    (hx : x ≠ 0) : 1 ≤ lieDeg x := by
  have hne : (lieHomogDecomp x).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hx
    rw [← lieHomogDecomp_sum x, Finsupp.sum, hemp, Finset.sum_empty]
  have h_mem : lieDeg x ∈ (lieHomogDecomp x).support := by
    simp only [lieDeg, hne, ↓reduceDIte]
    exact Finset.max'_mem _ hne
  exact Nat.pos_of_ne_zero fun h0 =>
    Finsupp.mem_support_iff.mp h_mem (by rw [h0, lieHomogDecomp_zero_deg])

private theorem lieTopPart_mem {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    lieTopPart x ∈ lieHomogeneous k X (lieDeg x) :=
  lieHomogDecomp_mem x (lieDeg x)

private theorem lieTopPart_ne_zero {k X : Type*} [Field k] {x : FreeLieAlgebra k X}
    (hx : x ≠ 0) : lieTopPart x ≠ 0 := by
  have hne : (lieHomogDecomp x).support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hx
    rw [← lieHomogDecomp_sum x, Finsupp.sum, hemp, Finset.sum_empty]
  have h_mem : lieDeg x ∈ (lieHomogDecomp x).support := by
    simp only [lieDeg, hne, ↓reduceDIte]
    exact Finset.max'_mem _ hne
  exact Finsupp.mem_support_iff.mp h_mem

private theorem lieHomogDecomp_le_lieDeg {k X : Type*} [Field k] (x : FreeLieAlgebra k X)
    {d : ℕ} (hd : d ∈ (lieHomogDecomp x).support) : d ≤ lieDeg x := by
  have hne : (lieHomogDecomp x).support.Nonempty := ⟨d, hd⟩
  simp only [lieDeg, hne, ↓reduceDIte]
  exact Finset.le_max' _ d hd

private theorem lieDeg_sub_lieTopPart_lt {k X : Type*} [Field k] {x : FreeLieAlgebra k X}
    (hx : x ≠ 0) : lieDeg (x - lieTopPart x) < lieDeg x := by
  have h_decomp : lieHomogDecomp (x - lieTopPart x) =
      lieHomogDecomp x - Finsupp.single (lieDeg x) (lieTopPart x) := by
    rw [sub_eq_add_neg, lieHomogDecomp_add, ← neg_one_smul k (lieTopPart x),
      lieHomogDecomp_smul, lieHomogDecomp_of_mem (lieTopPart_mem x) (lieDeg_pos_of_ne_zero hx),
      neg_one_smul, sub_eq_add_neg]
  by_cases hne : (lieHomogDecomp (x - lieTopPart x)).support.Nonempty
  · have h_mem : lieDeg (x - lieTopPart x) ∈ (lieHomogDecomp (x - lieTopPart x)).support := by
      simp only [lieDeg, hne, ↓reduceDIte]
      exact Finset.max'_mem _ hne
    rw [h_decomp, Finsupp.mem_support_iff, Finsupp.sub_apply, Finsupp.single_apply] at h_mem
    have h_ne : lieDeg (x - lieTopPart x) ≠ lieDeg x := by
      intro heq
      rw [heq] at h_mem
      simp only [↓reduceIte, lieTopPart, sub_self] at h_mem
      exact h_mem rfl
    have h_supp : lieDeg (x - lieTopPart x) ∈ (lieHomogDecomp x).support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      rw [h0, ite_eq_right_iff.mpr (fun h => absurd h.symm h_ne), sub_zero] at h_mem
      exact h_mem rfl
    exact lt_of_le_of_ne (lieHomogDecomp_le_lieDeg x h_supp) h_ne
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h_deg0 : lieDeg (x - lieTopPart x) = 0 := by
      unfold lieDeg
      rw [dite_eq_right_iff.mpr (fun h => by simp [hne] at h)]
    rw [h_deg0]
    exact lieDeg_pos_of_ne_zero hx

private theorem lieTopPart_eq_self_of_mem {k X : Type*} [Field k] {x : FreeLieAlgebra k X}
    {d : ℕ} (hx : x ∈ lieHomogeneous k X d) (hx0 : x ≠ 0) :
    lieDeg x = d ∧ lieTopPart x = x := by
  have hd : 1 ≤ d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    subst hd_eq0
    rw [lieHomogeneous_zero_eq_bot, Submodule.mem_bot] at hx
    exact hx0 hx
  have h_decomp := lieHomogDecomp_of_mem hx hd
  have h_deg : lieDeg x = d := by
    have h_supp : (lieHomogDecomp x).support = {d} := by
      rw [h_decomp]
      ext z
      simp [hx0, eq_comm]
    simp only [lieDeg, h_supp, Finset.singleton_nonempty, ↓reduceDIte, Finset.max'_singleton]
  refine ⟨h_deg, ?_⟩
  unfold lieTopPart
  rw [h_deg, h_decomp, Finsupp.single_eq_same]

private theorem shirshov_top_homogeneous_independent_aux {k X S : Type*} [Field k]
    (f : S → FreeLieAlgebra k X) (hf_ne : ∀ i : S, f i ≠ 0)
    (hf_indep : ∀ i : S, lieTopPart (f i) ∉
      LieSubalgebra.lieSpan k (FreeLieAlgebra k X) ((fun j => lieTopPart (f j)) '' { j | j ≠ i })) :
    Function.Injective (FreeLieAlgebra.lift k f : FreeLieAlgebra k S →ₗ⁅k⁆ FreeLieAlgebra k X) := by
  classical
  have h_fa_indep : ∀ i : S, freeLieToFreeAlg k X (lieTopPart (f i)) ∉ Submodule.span k
      { z | ∃ (c : FreeAlgebra k X) (j : S), j ≠ i ∧ z = c * freeLieToFreeAlg k X (lieTopPart (f j)) } := by
    intro i hi
    apply hf_indep i
    refine freeLie_mem_left_ideal _ (lieTopPart (f i)) (Submodule.span_mono ?_ hi)
    rintro z ⟨c, j, hj_ne, rfl⟩
    exact ⟨c, lieTopPart (f j), LieSubalgebra.subset_lieSpan ⟨j, hj_ne, rfl⟩, rfl⟩
  have h_top_inj : Function.Injective
      (FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i))) :
        FreeAlgebra k S →ₐ[k] FreeAlgebra k X) :=
    freeAlgebra_lift_injective_of_homogeneous_independent
      (fun i => freeLieToFreeAlg k X (lieTopPart (f i)))
      (fun i => lieDeg (f i))
      (fun i => lieDeg_pos_of_ne_zero (hf_ne i))
      (fun i => lieTopPart_mem (f i))
      h_fa_indep
  rw [injective_iff_map_eq_zero]
  intro P hP
  by_contra hP0
  let Q : FreeAlgebra k S := freeLieToFreeAlg k S P
  have hQ0 : Q ≠ 0 := fun h0 => hP0 (freeLieToFreeAlg_injective k S (by simpa [Q] using h0))
  have h_comm : ∀ x : FreeLieAlgebra k S,
      FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i)) (freeLieToFreeAlg k S x) =
        freeLieToFreeAlg k X (FreeLieAlgebra.lift k f x) := by
    intro x
    let H_c : LieSubalgebra k (FreeLieAlgebra k S) :=
      { carrier := { y | FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i)) (freeLieToFreeAlg k S y) =
          freeLieToFreeAlg k X (FreeLieAlgebra.lift k f y) }
        zero_mem' := by simp
        add_mem' := fun ha hb => by simp only [Set.mem_ofPred_eq, map_add] at ha hb ⊢; rw [ha, hb]
        smul_mem' := fun c a ha => by simp only [Set.mem_ofPred_eq, map_smul] at ha ⊢; rw [ha]
        lie_mem' := by
          intro a b ha hb
          simp only [Set.mem_ofPred_eq, LieHom.map_lie] at ha hb ⊢
          change FreeAlgebra.lift k _ (freeLieToFreeAlg k S a * freeLieToFreeAlg k S b -
            freeLieToFreeAlg k S b * freeLieToFreeAlg k S a) =
            freeLieToFreeAlg k X (FreeLieAlgebra.lift k f a) * freeLieToFreeAlg k X (FreeLieAlgebra.lift k f b) -
            freeLieToFreeAlg k X (FreeLieAlgebra.lift k f b) * freeLieToFreeAlg k X (FreeLieAlgebra.lift k f a)
          rw [map_sub, map_mul, map_mul, ha, hb] }
    exact freeLie_subalgebra_eq_top_of_of_mem H_c (fun i => by
      simp [H_c, freeLieToFreeAlg]) x
  have hQ_lift : FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i)) Q = 0 := by
    rw [h_comm P, hP, map_zero]
  have hQ_supp : (faEquiv k S Q).coeff.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hQ0
    apply (faEquiv k S).injective
    ext w
    have hemp' : (faEquiv k S Q).coeff = 0 := Finsupp.support_eq_empty.mp hemp
    simp [hemp']
  let deg : S → ℕ := fun i => lieDeg (f i)
  let D : ℕ := ((faEquiv k S Q).coeff.support.image (wDeg deg)).max' (hQ_supp.image _)
  have hQ_le_D : ∀ w ∈ (faEquiv k S Q).coeff.support, wDeg deg w ≤ D := fun w hw =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hw)
  let Q_D : FreeAlgebra k S :=
    (faEquiv k S).symm (MonoidAlgebra.ofCoeff
      (Finsupp.filter (fun w => wDeg deg w = D) (faEquiv k S Q).coeff))
  have hQD0 : Q_D ≠ 0 := by
    have hD_mem : D ∈ (faEquiv k S Q).coeff.support.image (wDeg deg) := Finset.max'_mem _ _
    obtain ⟨w₀, hw₀, hw₀_deg⟩ := Finset.mem_image.mp hD_mem
    intro h0
    have hc0 : (faEquiv k S Q_D).coeff w₀ = 0 := by
      rw [h0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    simp only [Q_D, AlgEquiv.apply_symm_apply, Finsupp.filter_apply, hw₀_deg] at hc0
    simp at hc0
    exact Finsupp.mem_support_iff.mp hw₀ hc0
  have h_f_le : ∀ (i : S) (w : FreeMonoid X),
      w ∈ (faEquiv k X (freeLieToFreeAlg k X (f i))).coeff.support →
      (FreeMonoid.toList w).length ≤ deg i := by
    intro i w hw
    have h_eq : freeLieToFreeAlg k X (f i) =
        freeLieToFreeAlg k X (lieTopPart (f i)) +
          freeLieToFreeAlg k X (f i - lieTopPart (f i)) := by
      rw [← map_add, add_sub_cancel]
    rw [h_eq, map_add, MonoidAlgebra.coeff_add] at hw
    rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
    · exact le_of_eq (lieTopPart_mem (f i) w hw1)
    · have h_rem := lieHomogDecomp_sum (f i - lieTopPart (f i))
      rw [← h_rem, Finsupp.sum, map_sum, map_sum, MonoidAlgebra.coeff_sum,
        Finsupp.mem_support_iff] at hw2
      simp only [Finset.sum_apply'] at hw2
      obtain ⟨d', hd', hwd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw2
      have hd'_le : d' ≤ lieDeg (f i - lieTopPart (f i)) := lieHomogDecomp_le_lieDeg _ hd'
      have hd'_lt : lieDeg (f i - lieTopPart (f i)) < deg i :=
        lieDeg_sub_lieTopPart_lt (hf_ne i)
      have h_len := lieHomogDecomp_mem (f i - lieTopPart (f i)) d' w (Finsupp.mem_support_iff.mpr hwd')
      omega
  have h_rem_lt : ∀ (i : S) (w : FreeMonoid X),
      w ∈ (faEquiv k X (freeLieToFreeAlg k X (f i - lieTopPart (f i)))).coeff.support →
      (FreeMonoid.toList w).length < deg i := by
    intro i w hw
    have h_rem := lieHomogDecomp_sum (f i - lieTopPart (f i))
    rw [← h_rem, Finsupp.sum, map_sum, map_sum, MonoidAlgebra.coeff_sum,
      Finsupp.mem_support_iff] at hw
    simp only [Finset.sum_apply'] at hw
    obtain ⟨d', hd', hwd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    have hd'_le : d' ≤ lieDeg (f i - lieTopPart (f i)) := lieHomogDecomp_le_lieDeg _ hd'
    have hd'_lt : lieDeg (f i - lieTopPart (f i)) < deg i :=
      lieDeg_sub_lieTopPart_lt (hf_ne i)
    have h_len := lieHomogDecomp_mem (f i - lieTopPart (f i)) d' w (Finsupp.mem_support_iff.mpr hwd')
    omega
  have h_word_bounds : ∀ l : List S,
      (∀ w ∈ (faEquiv k X (FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i))
        ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)))).coeff.support,
        (FreeMonoid.toList w).length ≤ (l.map deg).sum) ∧
      (∀ w ∈ (faEquiv k X (FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i))
          ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) -
        FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i)))
          ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)))).coeff.support,
        (FreeMonoid.toList w).length < (l.map deg).sum) := by
    intro l
    induction l with
    | nil =>
      have h1 : (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList []) (1 : k)) = 1 := by
        apply (faEquiv k S).injective; simp [MonoidAlgebra.one_def]
      rw [h1, map_one, map_one, map_one]
      rw [sub_self, map_zero, MonoidAlgebra.coeff_zero, Finsupp.support_zero]
      constructor
      · intro w hw
        rw [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single] at hw
        have := Finset.mem_singleton.mp (Finsupp.support_single_subset hw)
        rw [this]; simp
      · intro w hw; simp at hw
    | @cons i l ihl =>
      have h_cons : (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList (i :: l)) (1 : k)) =
          FreeAlgebra.ι k i * (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1) := by
        apply (faEquiv k S).injective
        rw [map_mul, AlgEquiv.apply_symm_apply]
        have hι : faEquiv k S (FreeAlgebra.ι k i) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
          simp [faEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
        rw [hι, AlgEquiv.apply_symm_apply, MonoidAlgebra.single_mul_single, one_mul]
        congr 1
      rw [h_cons]
      have hm₁ : FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i))
          (FreeAlgebra.ι k i * (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) =
          freeLieToFreeAlg k X (f i) * FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i))
            ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) := by
        rw [map_mul, FreeAlgebra.lift_ι_apply]
      have hm₂ : FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i)))
          (FreeAlgebra.ι k i * (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) =
          freeLieToFreeAlg k X (lieTopPart (f i)) *
            FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i)))
              ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1)) := by
        rw [map_mul, FreeAlgebra.lift_ι_apply]
      rw [hm₁, hm₂]
      set A := FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i))
        ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1))
      set B := FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i)))
        ((faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1))
      have h_mul_bound : ∀ {x y : FreeAlgebra k X} {dx dy : ℕ},
          (∀ w ∈ (faEquiv k X x).coeff.support, (FreeMonoid.toList w).length ≤ dx) →
          (∀ w ∈ (faEquiv k X y).coeff.support, (FreeMonoid.toList w).length ≤ dy) →
          ∀ w ∈ (faEquiv k X (x * y)).coeff.support, (FreeMonoid.toList w).length ≤ dx + dy := by
        intro x y dx dy hx hy w hw
        rw [Finsupp.mem_support_iff, map_mul, MonoidAlgebra.coeff_mul] at hw
        simp only [Finsupp.sum] at hw
        obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        obtain ⟨v, hv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
        have huv : u * v = w := by by_contra hne; simp [hne] at huv_ne
        rw [← huv, FreeMonoid.toList_mul, List.length_append]
        exact Nat.add_le_add (hx u hu) (hy v hv)
      have h_mul_lt_left : ∀ {x y : FreeAlgebra k X} {dx dy : ℕ},
          (∀ w ∈ (faEquiv k X x).coeff.support, (FreeMonoid.toList w).length < dx) →
          (∀ w ∈ (faEquiv k X y).coeff.support, (FreeMonoid.toList w).length ≤ dy) →
          ∀ w ∈ (faEquiv k X (x * y)).coeff.support, (FreeMonoid.toList w).length < dx + dy := by
        intro x y dx dy hx hy w hw
        rw [Finsupp.mem_support_iff, map_mul, MonoidAlgebra.coeff_mul] at hw
        simp only [Finsupp.sum] at hw
        obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        obtain ⟨v, hv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
        have huv : u * v = w := by by_contra hne; simp [hne] at huv_ne
        rw [← huv, FreeMonoid.toList_mul, List.length_append]
        exact Nat.add_lt_add_of_lt_of_le (hx u hu) (hy v hv)
      have h_mul_lt_right : ∀ {x y : FreeAlgebra k X} {dx dy : ℕ},
          (∀ w ∈ (faEquiv k X x).coeff.support, (FreeMonoid.toList w).length ≤ dx) →
          (∀ w ∈ (faEquiv k X y).coeff.support, (FreeMonoid.toList w).length < dy) →
          ∀ w ∈ (faEquiv k X (x * y)).coeff.support, (FreeMonoid.toList w).length < dx + dy := by
        intro x y dx dy hx hy w hw
        rw [Finsupp.mem_support_iff, map_mul, MonoidAlgebra.coeff_mul] at hw
        simp only [Finsupp.sum] at hw
        obtain ⟨u, hu, hu_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
        obtain ⟨v, hv, huv_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu_ne
        have huv : u * v = w := by by_contra hne; simp [hne] at huv_ne
        rw [← huv, FreeMonoid.toList_mul, List.length_append]
        exact Nat.add_lt_add_of_le_of_lt (hx u hu) (hy v hv)
      simp only [List.map_cons, List.sum_cons]
      refine ⟨h_mul_bound (h_f_le i) ihl.1, ?_⟩
      have h_split : freeLieToFreeAlg k X (f i) * A - freeLieToFreeAlg k X (lieTopPart (f i)) * B =
          freeLieToFreeAlg k X (lieTopPart (f i)) * (A - B) +
            freeLieToFreeAlg k X (f i - lieTopPart (f i)) * A := by
        rw [map_sub]; noncomm_ring
      rw [h_split]
      intro w hw
      rw [map_add, MonoidAlgebra.coeff_add] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with hw1 | hw2
      · exact h_mul_lt_right (fun u hu => le_of_eq (lieTopPart_mem (f i) u hu)) ihl.2 w hw1
      · exact h_mul_lt_left (h_rem_lt i) ihl.1 w hw2
  have h_coeff_D : FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i))) Q_D = 0 := by
    apply (faEquiv k X).injective
    ext w
    rw [map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hlen : (FreeMonoid.toList w).length = D
    · have hQ_eq : Q = ∑ u ∈ (faEquiv k S Q).coeff.support,
          (faEquiv k S Q).coeff u • (faEquiv k S).symm (MonoidAlgebra.single u 1) := by
        apply (faEquiv k S).injective
        ext z
        rw [map_sum, MonoidAlgebra.coeff_sum]
        simp only [Finset.sum_apply', map_smul, AlgEquiv.apply_symm_apply, MonoidAlgebra.coeff_smul,
          MonoidAlgebra.coeff_single, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
          mul_ite, mul_one, mul_zero]
        by_cases hz : z ∈ (faEquiv k S Q).coeff.support
        · rw [Finset.sum_eq_single z (fun v _ hv => ite_eq_right_iff.mpr (fun h => absurd h hv))
            (fun h => absurd hz h)]
          simp
        · simp [Finsupp.notMem_support_iff.mp hz]
      have hQD_eq : Q_D = ∑ u ∈ (faEquiv k S Q).coeff.support,
          if wDeg deg u = D then
            (faEquiv k S Q).coeff u • (faEquiv k S).symm (MonoidAlgebra.single u 1)
          else 0 := by
        apply (faEquiv k S).injective
        ext z
        rw [map_sum, MonoidAlgebra.coeff_sum]
        simp only [Finset.sum_apply', Q_D, AlgEquiv.apply_symm_apply, Finsupp.filter_apply]
        by_cases hz : z ∈ (faEquiv k S Q).coeff.support
        · rw [Finset.sum_eq_single z]
          · split_ifs with hzd
            · simp
            · simp
          · intro v _ hv
            split_ifs with hvd
            · simp [hv.symm]
            · simp
          · intro h; exact absurd hz h
        · have hz0 : (faEquiv k S Q).coeff z = 0 := Finsupp.notMem_support_iff.mp hz
          rw [hz0, ite_self]
          refine (Finset.sum_eq_zero fun v hv => ?_).symm
          split_ifs
          · have hne : v ≠ z := fun h => hz (h ▸ hv)
            simp [hne]
          · simp
      have h0_w : (faEquiv k X (FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i)) Q)).coeff w = 0 := by
        rw [hQ_lift, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      rw [← h0_w, hQ_eq, hQD_eq, map_sum, map_sum, map_sum, map_sum,
        MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum]
      simp only [Finset.sum_apply']
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu_le : wDeg deg u ≤ D := hQ_le_D u hu
      have hu_list : FreeMonoid.ofList (FreeMonoid.toList u) = u := FreeMonoid.ofList_toList u
      have hb := h_word_bounds (FreeMonoid.toList u)
      rw [hu_list] at hb
      have h_wdeg_eq : wDeg deg u = (List.map deg (FreeMonoid.toList u)).sum := by simp [wDeg]
      rw [← h_wdeg_eq] at hb
      split_ifs with hud
      · simp only [map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
        congr 1
        by_contra hne
        have h_sub_ne : (faEquiv k X (FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (f i))
            ((faEquiv k S).symm (MonoidAlgebra.single u 1)) -
          FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i)))
            ((faEquiv k S).symm (MonoidAlgebra.single u 1)))).coeff w ≠ 0 := by
          rw [map_sub, MonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_ne_zero]
          exact Ne.symm hne
        have := hb.2 w (Finsupp.mem_support_iff.mpr h_sub_ne)
        omega
      · rw [map_zero, map_zero, MonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_smul, map_smul,
          MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, eq_comm, mul_eq_zero]
        right
        by_contra hne
        have := hb.1 w (Finsupp.mem_support_iff.mpr hne)
        omega
    · have hQD_hom : IsFaHomogeneous D
          (FreeAlgebra.lift k (fun i => freeLieToFreeAlg k X (lieTopPart (f i))) Q_D) := by
        have hQD_eq : Q_D = ∑ u ∈ (faEquiv k S Q_D).coeff.support,
            (faEquiv k S Q_D).coeff u • (faEquiv k S).symm (MonoidAlgebra.single u 1) := by
          apply (faEquiv k S).injective
          ext z
          rw [map_sum, MonoidAlgebra.coeff_sum]
          simp only [Finset.sum_apply', map_smul, AlgEquiv.apply_symm_apply,
            MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_apply,
            Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
          by_cases hz : z ∈ (faEquiv k S Q_D).coeff.support
          · rw [Finset.sum_eq_single z (fun v _ hv => ite_eq_right_iff.mpr (fun h => absurd h hv))
              (fun h => absurd hz h)]
            simp
          · simp [Finsupp.notMem_support_iff.mp hz]
        rw [hQD_eq, map_sum]
        refine isFaHomogeneous_sum _ _ fun u hu => ?_
        rw [map_smul]
        refine isFaHomogeneous_smul _ ?_
        have hu_deg : wDeg deg u = D := by
          simp only [Q_D, AlgEquiv.apply_symm_apply, Finsupp.mem_support_iff,
            Finsupp.filter_apply] at hu
          by_contra hne
          simp [hne] at hu
        rw [← hu_deg]
        have hu_list : FreeMonoid.ofList (FreeMonoid.toList u) = u := FreeMonoid.ofList_toList u
        rw [← hu_list]
        have h_wdeg_list : wDeg deg (FreeMonoid.ofList (FreeMonoid.toList u)) =
            ((FreeMonoid.toList u).map deg).sum := by simp [wDeg]
        rw [h_wdeg_list]
        induction (FreeMonoid.toList u) with
        | nil =>
          simp only [List.map_nil, List.sum_nil]
          have h1 : (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList []) (1 : k)) = 1 := by
            apply (faEquiv k S).injective; simp [MonoidAlgebra.one_def]
          rw [h1, map_one]
          simpa using isFaHomogeneous_algebraMap (k := k) (X := X) 1
        | @cons i l ihl =>
          simp only [List.map_cons, List.sum_cons]
          have h_cons : (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList (i :: l)) (1 : k)) =
              FreeAlgebra.ι k i * (faEquiv k S).symm (MonoidAlgebra.single (FreeMonoid.ofList l) 1) := by
            apply (faEquiv k S).injective
            rw [map_mul, AlgEquiv.apply_symm_apply]
            have hι : faEquiv k S (FreeAlgebra.ι k i) = MonoidAlgebra.single (FreeMonoid.of i) 1 := by
              simp [faEquiv, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
            rw [hι, AlgEquiv.apply_symm_apply, MonoidAlgebra.single_mul_single, one_mul]
            congr 1
          rw [h_cons, map_mul, FreeAlgebra.lift_ι_apply]
          exact isFaHomogeneous_mul (lieTopPart_mem (f i)) ihl
      by_contra hne
      exact hlen (hQD_hom w (Finsupp.mem_support_iff.mpr hne))
  exact hQD0 (h_top_inj (by simpa using h_coeff_D))

end Grading

public section

/-- **Shirshov's Leading-Term Independence Criterion**: if `f, g : S → FreeLieAlgebra k X`
satisfy that each `g i` is homogeneous of degree `deg i ≥ 1`, `f i - g i` has all terms of
degree `< deg i`, and `g i` does not lie in the Lie subalgebra generated by `{g j | j ≠ i}`,
then `FreeLieAlgebra.lift k f` is injective. -/
theorem shirshov_top_homogeneous_independent {k X S : Type*} [Field k]
    (f g : S → FreeLieAlgebra k X) (deg : S → ℕ)
    (hdeg : ∀ i : S, 1 ≤ deg i)
    (hg_hom : ∀ i : S, ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
        (UniversalEnvelopingAlgebra.ι k (g i)))).coeff.support,
      (FreeMonoid.toList w).length = deg i)
    (hrem : ∀ i : S, ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
        (UniversalEnvelopingAlgebra.ι k (f i - g i)))).coeff.support,
      (FreeMonoid.toList w).length < deg i)
    (hg_indep : ∀ i : S, g i ∉
      LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (g '' { j | j ≠ i })) :
    Function.Injective (FreeLieAlgebra.lift k f : FreeLieAlgebra k S →ₗ⁅k⁆ FreeLieAlgebra k X) := by
  have h_uea_eq : ∀ y : FreeLieAlgebra k X,
      FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
        (UniversalEnvelopingAlgebra.ι k y) = freeLieToFreeAlg k X y := by
    intro y
    rw [freeLieToFreeAlg_eq_uea]
    rfl
  have hg_hom' : ∀ i : S, g i ∈ lieHomogeneous k X (deg i) := by
    intro i w hw
    rw [← h_uea_eq (g i)] at hw
    exact hg_hom i w hw
  have hrem' : ∀ i : S, ∀ w ∈ (faEquiv k X (freeLieToFreeAlg k X (f i - g i))).coeff.support,
      (FreeMonoid.toList w).length < deg i := by
    intro i w hw
    rw [← h_uea_eq (f i - g i)] at hw
    exact hrem i w hw
  have hg_ne : ∀ i : S, g i ≠ 0 := by
    intro i hi
    apply hg_indep i
    rw [hi]
    exact (LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (g '' { j | j ≠ i })).zero_mem
  have hf_ne : ∀ i : S, f i ≠ 0 := by
    intro i hi
    have h_eq : f i - g i = - g i := by rw [hi, zero_sub]
    have h_supp : (faEquiv k X (freeLieToFreeAlg k X (g i))).coeff.support.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hemp
      apply hg_ne i
      apply freeLieToFreeAlg_injective k X
      apply (faEquiv k X).injective
      ext w
      have hemp' : (faEquiv k X (freeLieToFreeAlg k X (g i))).coeff = 0 := Finsupp.support_eq_empty.mp hemp
      simp [hemp']
    obtain ⟨w, hw⟩ := h_supp
    have h1 := hg_hom' i w hw
    have h2 : w ∈ (faEquiv k X (freeLieToFreeAlg k X (f i - g i))).coeff.support := by
      rw [h_eq, map_neg, map_neg, MonoidAlgebra.coeff_neg, Finsupp.support_neg]
      exact hw
    have h3 := hrem' i w h2
    omega
  have h_top_eq : ∀ i : S, lieDeg (f i) = deg i ∧ lieTopPart (f i) = g i := by
    intro i
    have h_gi_mem : g i ∈ lieHomogeneous k X (deg i) := hg_hom' i
    have h_rem_decomp : lieHomogDecomp (f i) = Finsupp.single (deg i) (g i) +
        lieHomogDecomp (f i - g i) := by
      have h_eq : f i = g i + (f i - g i) := by abel
      conv_lhs => rw [h_eq]
      rw [lieHomogDecomp_add, lieHomogDecomp_of_mem h_gi_mem (hdeg i)]
    have h_rem_lt : ∀ d ∈ (lieHomogDecomp (f i - g i)).support, d < deg i := by
      intro d hd
      have h_ne0 : lieHomogDecomp (f i - g i) d ≠ 0 := Finsupp.mem_support_iff.mp hd
      have h_supp : (faEquiv k X (freeLieToFreeAlg k X (lieHomogDecomp (f i - g i) d))).coeff.support.Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]
        intro hemp
        apply h_ne0
        apply freeLieToFreeAlg_injective k X
        apply (faEquiv k X).injective
        ext w
        have hemp' : (faEquiv k X (freeLieToFreeAlg k X (lieHomogDecomp (f i - g i) d))).coeff = 0 :=
          Finsupp.support_eq_empty.mp hemp
        simp [hemp']
      obtain ⟨w, hw⟩ := h_supp
      have h_len := lieHomogDecomp_mem (f i - g i) d w hw
      have hw_rem : w ∈ (faEquiv k X (freeLieToFreeAlg k X (f i - g i))).coeff.support := by
        rw [Finsupp.mem_support_iff]
        have h_sum := lieHomogDecomp_sum (f i - g i)
        rw [← h_sum, Finsupp.sum, map_sum, map_sum, MonoidAlgebra.coeff_sum]
        simp only [Finset.sum_apply']
        rw [Finset.sum_eq_single d]
        · exact Finsupp.mem_support_iff.mp hw
        · intro d' _ hd'
          by_contra hne
          have h_len' := lieHomogDecomp_mem (f i - g i) d' w (Finsupp.mem_support_iff.mpr hne)
          omega
        · intro h; exact absurd hd h
      have := hrem' i w hw_rem
      omega
    have h_deg : lieDeg (f i) = deg i := by
      have h_mem_deg : deg i ∈ (lieHomogDecomp (f i)).support := by
        rw [h_rem_decomp, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
        have h0 : lieHomogDecomp (f i - g i) (deg i) = 0 := by
          by_contra hne
          have := h_rem_lt (deg i) (Finsupp.mem_support_iff.mpr hne)
          omega
        rw [h0, add_zero]
        exact hg_ne i
      refine le_antisymm ?_ (lieHomogDecomp_le_lieDeg (f i) h_mem_deg)
      have hne : (lieHomogDecomp (f i)).support.Nonempty := ⟨deg i, h_mem_deg⟩
      simp only [lieDeg, hne, ↓reduceDIte]
      refine Finset.max'_le _ _ _ fun d hd => ?_
      rw [h_rem_decomp] at hd
      rcases Finset.mem_union.mp (Finsupp.support_add hd) with hd1 | hd2
      · have := Finset.mem_singleton.mp (Finsupp.support_single_subset hd1)
        exact le_of_eq this
      · exact le_of_lt (h_rem_lt d hd2)
    refine ⟨h_deg, ?_⟩
    unfold lieTopPart
    rw [h_deg, h_rem_decomp, Finsupp.add_apply, Finsupp.single_eq_same]
    have h0 : lieHomogDecomp (f i - g i) (deg i) = 0 := by
      by_contra hne
      have := h_rem_lt (deg i) (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [h0, add_zero]
  refine shirshov_top_homogeneous_independent_aux f hf_ne ?_
  intro i hi
  apply hg_indep i
  rw [(h_top_eq i).2] at hi
  have h_img : (fun j => lieTopPart (f j)) '' { j | j ≠ i } = g '' { j | j ≠ i } := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (h_top_eq j).2.symm⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (h_top_eq j).2⟩
  rwa [h_img] at hi

private theorem lieHomogDecomp_lie {k X : Type*} [Field k] (a b : FreeLieAlgebra k X) (d : ℕ) :
    lieHomogDecomp ⁅a, b⁆ d = ∑ d₁ ∈ (lieHomogDecomp a).support,
      ∑ d₂ ∈ (lieHomogDecomp b).support,
        if d₁ + d₂ = d then ⁅lieHomogDecomp a d₁, lieHomogDecomp b d₂⁆ else 0 := by
  let f := lieHomogDecomp a
  let g := lieHomogDecomp b
  let h : ℕ →₀ FreeLieAlgebra k X :=
    f.sum fun d₁ y₁ => g.sum fun d₂ y₂ => Finsupp.single (d₁ + d₂) ⁅y₁, y₂⁆
  have hh_eq : lieHomogDecomp ⁅a, b⁆ = h := by
    refine lieHomogDecomp_eq_of ?_ ?_ ?_
    · intro d'
      dsimp only [h]
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun d₁ _ => ?_
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun d₂ _ => ?_
      rw [Finsupp.single_apply]
      split_ifs with hd'
      · subst hd'
        exact lieHomogeneous_bracket (lieHomogDecomp_mem a d₁) (lieHomogDecomp_mem b d₂)
      · exact (lieHomogeneous k X d').zero_mem
    · dsimp only [h]
      simp only [Finsupp.sum_apply, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun d₁ hd₁ => Finset.sum_eq_zero fun d₂ hd₂ => ?_
      have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 =>
        Finsupp.mem_support_iff.mp hd₁ (by rw [h0, lieHomogDecomp_zero_deg])
      have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 =>
        Finsupp.mem_support_iff.mp hd₂ (by rw [h0, lieHomogDecomp_zero_deg])
      dsimp only
      rw [ite_eq_right_iff.mpr (fun heq => by omega)]
    · dsimp only [h]
      have h_sum_finsupp : ∀ (s' : Finset ℕ) (F : ℕ → ℕ →₀ FreeLieAlgebra k X),
          (∑ i ∈ s', F i).sum (fun _ y => y) = ∑ i ∈ s', (F i).sum (fun _ y => y) := by
        intro s' F
        induction s' using Finset.induction_on with
        | empty => simp
        | @insert x' s' hx' ihs =>
          rw [Finset.sum_insert hx', Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
            ihs, Finset.sum_insert hx']
      change (∑ d₁ ∈ f.support, ∑ d₂ ∈ g.support,
          Finsupp.single (d₁ + d₂) ⁅f d₁, g d₂⁆).sum (fun _ y => y) = ⁅a, b⁆
      rw [h_sum_finsupp, ← lieHomogDecomp_sum a, ← lieHomogDecomp_sum b]
      change ∑ d₁ ∈ f.support, (∑ d₂ ∈ g.support, Finsupp.single (d₁ + d₂) ⁅f d₁, g d₂⁆).sum
          (fun _ y => y) = ⁅∑ d₁ ∈ f.support, f d₁, g.sum (fun _ z => z)⁆
      rw [sum_lie]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [h_sum_finsupp, Finsupp.sum, lie_sum]
      refine Finset.sum_congr rfl fun d₂ _ => by simp
  rw [hh_eq]
  dsimp only [h]
  rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun d₂ _ => ?_
  rw [Finsupp.single_apply, eq_comm]

private theorem lieHomogDecomp_zero {k X : Type*} [Field k] :
    lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
  lieHomogDecomp_eq_of (fun _ => (lieHomogeneous k X _).zero_mem) rfl (by simp)

private theorem lieHomogDecomp_neg {k X : Type*} [Field k] (x : FreeLieAlgebra k X) :
    lieHomogDecomp (-x) = - lieHomogDecomp x := by
  rw [← neg_one_smul k x, lieHomogDecomp_smul, neg_one_smul]

private theorem lieHomogDecomp_sub {k X : Type*} [Field k] (x y : FreeLieAlgebra k X) :
    lieHomogDecomp (x - y) = lieHomogDecomp x - lieHomogDecomp y := by
  rw [sub_eq_add_neg, lieHomogDecomp_add, lieHomogDecomp_neg, sub_eq_add_neg]

private theorem lieHomogDecomp_eq_zero_of_lt {k X : Type*} [Field k] {x : FreeLieAlgebra k X}
    {d : ℕ} (hd : lieDeg x < d) : lieHomogDecomp x d = 0 := by
  by_contra hne
  have := lieHomogDecomp_le_lieDeg x (Finsupp.mem_support_iff.mpr hne)
  omega

universe u_k u_X

/-- **Shirshov-Witt theorem (generating set form)**: Every Lie subalgebra `H` of a free Lie
algebra `FreeLieAlgebra k X` over a field `k` has a free generating set `f : Y → FreeLieAlgebra k X`
whose `FreeLieAlgebra.lift k f` is injective with range equal to `H`. -/
theorem shirshov_witt_exists_basis {k : Type u_k} {X : Type u_X} [Field k]
    (H : LieSubalgebra k (FreeLieAlgebra k X)) :
    ∃ (Y : Type (max u_k u_X)) (f : Y → FreeLieAlgebra k X),
      (∀ y, f y ∈ H) ∧
      Function.Injective (FreeLieAlgebra.lift k f) ∧
      Set.range (FreeLieAlgebra.lift k f) = (H : Set (FreeLieAlgebra k X)) := by
  let H_top (d : ℕ) : Submodule k (FreeLieAlgebra k X) :=
    Submodule.span k { y | ∃ x ∈ H, x ≠ 0 ∧ lieDeg x = d ∧ lieTopPart x = y }
  have hH_top_hom : ∀ d, ∀ y ∈ H_top d, y ∈ lieHomogeneous k X d := by
    intro d y hy
    refine Submodule.span_induction (p := fun y _ => y ∈ lieHomogeneous k X d) ?_
      (lieHomogeneous k X d).zero_mem
      (fun _ _ _ _ ha hb => (lieHomogeneous k X d).add_mem ha hb)
      (fun c _ _ ha => (lieHomogeneous k X d).smul_mem c ha) hy
    rintro z ⟨x, _, _, rfl, rfl⟩
    exact lieTopPart_mem x
  have hH_top_rep : ∀ d, ∀ y ∈ H_top d,
      ∃ x ∈ H, (∀ d' > d, lieHomogDecomp x d' = 0) ∧ lieHomogDecomp x d = y := by
    intro d y hy
    refine Submodule.span_induction
      (p := fun y _ => ∃ x ∈ H, (∀ d' > d, lieHomogDecomp x d' = 0) ∧ lieHomogDecomp x d = y)
      ?_ ⟨0, H.zero_mem, fun _ _ => by
          have h0 : lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
            lieHomogDecomp_eq_of (fun _ => (lieHomogeneous k X _).zero_mem) rfl (by simp)
          simp [h0],
        by
          have h0 : lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
            lieHomogDecomp_eq_of (fun _ => (lieHomogeneous k X _).zero_mem) rfl (by simp)
          simp [h0]⟩ ?_ ?_ hy
    · rintro z ⟨x, hx, _, rfl, rfl⟩
      exact ⟨x, hx, fun d' hd' => lieHomogDecomp_eq_zero_of_lt hd', rfl⟩
    · rintro _ _ _ _ ⟨x₁, hx₁, h₁, rfl⟩ ⟨x₂, hx₂, h₂, rfl⟩
      refine ⟨x₁ + x₂, H.add_mem hx₁ hx₂, fun d' hd' => ?_, ?_⟩
      · rw [lieHomogDecomp_add, Finsupp.add_apply, h₁ d' hd', h₂ d' hd', add_zero]
      · rw [lieHomogDecomp_add, Finsupp.add_apply]
    · rintro c _ _ ⟨x, hx, h₁, rfl⟩
      refine ⟨c • x, H.smul_mem c hx, fun d' hd' => ?_, ?_⟩
      · rw [lieHomogDecomp_smul, Finsupp.smul_apply, h₁ d' hd', smul_zero]
      · rw [lieHomogDecomp_smul, Finsupp.smul_apply]
  have hH_top_witness : ∀ d, ∀ y ∈ H_top d, y ≠ 0 →
      ∃ x ∈ H, x ≠ 0 ∧ lieDeg x = d ∧ lieTopPart x = y := by
    intro d y hy hy0
    obtain ⟨x, hx, hx_gt, hx_d⟩ := hH_top_rep d y hy
    have hx_ne : x ≠ 0 := by
      intro h0
      apply hy0
      rw [← hx_d, h0]
      have : lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
        lieHomogDecomp_eq_of (fun _ => (lieHomogeneous k X _).zero_mem) rfl (by simp)
      simp [this]
    have hx_mem : d ∈ (lieHomogDecomp x).support := by
      rw [Finsupp.mem_support_iff, hx_d]; exact hy0
    have h_deg : lieDeg x = d := by
      refine le_antisymm ?_ (lieHomogDecomp_le_lieDeg x hx_mem)
      have hne : (lieHomogDecomp x).support.Nonempty := ⟨d, hx_mem⟩
      simp only [lieDeg, hne, ↓reduceDIte]
      refine Finset.max'_le _ _ _ fun d' hd' => ?_
      by_contra hlt
      push Not at hlt
      exact Finsupp.mem_support_iff.mp hd' (hx_gt d' hlt)
    refine ⟨x, hx, hx_ne, h_deg, ?_⟩
    unfold lieTopPart
    rw [h_deg, hx_d]
  let gen_lt (d : ℕ) : Set (FreeLieAlgebra k X) := { y | ∃ d' < d, y ∈ H_top d' }
  let L_lt (d : ℕ) : LieSubalgebra k (FreeLieAlgebra k X) :=
    LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (gen_lt d)
  let P (d : ℕ) : Submodule k ↥(H_top d) :=
    (L_lt d).toSubmodule.comap (H_top d).subtype
  let Q (d : ℕ) : Submodule k ↥(H_top d) :=
    Classical.choose (Submodule.exists_isCompl (P d))
  have hPQ : ∀ d, IsCompl (P d) (Q d) := fun d =>
    Classical.choose_spec (Submodule.exists_isCompl (P d))
  let ι (d : ℕ) := Module.Basis.ofVectorSpaceIndex k ↥(Q d)
  let b (d : ℕ) : Module.Basis (ι d) k ↥(Q d) := Module.Basis.ofVectorSpace k ↥(Q d)
  let Y := Σ d : ℕ, ι d
  let g : Y → FreeLieAlgebra k X := fun s => ((b s.1 s.2 : ↥(Q s.1)) : ↥(H_top s.1))
  have hg_mem_Q : ∀ s : Y, (⟨g s, (b s.1 s.2 : ↥(Q s.1)).1.2⟩ : ↥(H_top s.1)) ∈ Q s.1 :=
    fun s => (b s.1 s.2).2
  have hg_mem_top : ∀ s : Y, g s ∈ H_top s.1 := fun s => (b s.1 s.2 : ↥(Q s.1)).1.2
  have hg_ne : ∀ s : Y, g s ≠ 0 := by
    intro s hs
    apply (b s.1).ne_zero s.2
    exact Subtype.ext (Subtype.ext hs)
  have h_lift_witness : ∀ s : Y, ∃ x ∈ H, x ≠ 0 ∧ lieDeg x = s.1 ∧ lieTopPart x = g s :=
    fun s => hH_top_witness s.1 (g s) (hg_mem_top s) (hg_ne s)
  let f : Y → FreeLieAlgebra k X := fun s => Classical.choose (h_lift_witness s)
  have hf_spec : ∀ s : Y, f s ∈ H ∧ f s ≠ 0 ∧ lieDeg (f s) = s.1 ∧ lieTopPart (f s) = g s :=
    fun s => Classical.choose_spec (h_lift_witness s)
  have hdeg_pos : ∀ s : Y, 1 ≤ s.1 := by
    intro s
    rw [← (hf_spec s).2.2.1]
    exact lieDeg_pos_of_ne_zero (hf_spec s).2.1
  have h_uea_eq : ∀ y : FreeLieAlgebra k X,
      FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
        (UniversalEnvelopingAlgebra.ι k y) = freeLieToFreeAlg k X y := by
    intro y
    rw [freeLieToFreeAlg_eq_uea]
    rfl
  have hg_hom : ∀ s : Y, ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
        (UniversalEnvelopingAlgebra.ι k (g s)))).coeff.support,
      (FreeMonoid.toList w).length = s.1 := by
    intro s w hw
    rw [h_uea_eq] at hw
    exact hH_top_hom s.1 (g s) (hg_mem_top s) w hw
  have hrem : ∀ s : Y, ∀ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid
      (FreeLieAlgebra.universalEnvelopingEquivFreeAlgebra k X
        (UniversalEnvelopingAlgebra.ι k (f s - g s)))).coeff.support,
      (FreeMonoid.toList w).length < s.1 := by
    intro s w hw
    rw [h_uea_eq] at hw
    have h_sum := lieHomogDecomp_sum (f s - g s)
    have h_decomp_sub : lieHomogDecomp (f s - g s) =
        lieHomogDecomp (f s) - Finsupp.single s.1 (g s) := by
      rw [lieHomogDecomp_sub, lieHomogDecomp_of_mem (hH_top_hom s.1 (g s) (hg_mem_top s))
        (hdeg_pos s)]
    have hw' : ∃ d ∈ (lieHomogDecomp (f s - g s)).support,
        w ∈ (faEquiv k X (freeLieToFreeAlg k X (lieHomogDecomp (f s - g s) d))).coeff.support := by
      by_contra hnone
      push Not at hnone
      apply Finsupp.mem_support_iff.mp hw
      rw [← h_sum, Finsupp.sum, map_sum, map_sum, MonoidAlgebra.coeff_sum]
      simp only [Finset.sum_apply']
      refine Finset.sum_eq_zero fun d hd => ?_
      by_contra hne
      exact hnone d hd (Finsupp.mem_support_iff.mpr hne)
    obtain ⟨d, hd, hwd⟩ := hw'
    have hlen := lieHomogDecomp_mem (f s - g s) d w hwd
    rw [hlen]
    rw [h_decomp_sub, Finsupp.mem_support_iff, Finsupp.sub_apply] at hd
    by_contra hge
    push Not at hge
    apply hd
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [Finsupp.single_eq_same]
      have htop := (hf_spec s).2.2.2
      unfold lieTopPart at htop
      rw [(hf_spec s).2.2.1] at htop
      rw [htop, sub_self]
    · rw [Finsupp.single_eq_of_ne (ne_of_gt hgt), sub_zero]
      apply lieHomogDecomp_eq_zero_of_lt
      rw [(hf_spec s).2.2.1]
      exact hgt
  have hg_indep : ∀ s : Y,
      g s ∉ LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (g '' { s' | s' ≠ s }) := by
    intro s hs
    -- Step 1: Restrict to generators of degree ≤ s.1
    let T_le : Set (FreeLieAlgebra k X) := g '' { s' | s' ≠ s ∧ s'.1 ≤ s.1 }
    let L_le := LieSubalgebra.lieSpan k (FreeLieAlgebra k X) T_le
    let M₁ : LieSubalgebra k (FreeLieAlgebra k X) :=
      { carrier := { z | ∀ d' ≤ s.1, lieHomogDecomp z d' ∈ L_le }
        zero_mem' := fun d' _ => by
          have : lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
            lieHomogDecomp_eq_of (fun _ => (lieHomogeneous k X _).zero_mem) rfl (by simp)
          simp [this, L_le.zero_mem]
        add_mem' := fun ha hb d' hd' => by
          rw [lieHomogDecomp_add, Finsupp.add_apply]
          exact L_le.add_mem (ha d' hd') (hb d' hd')
        smul_mem' := fun c _ ha d' hd' => by
          rw [lieHomogDecomp_smul, Finsupp.smul_apply]
          exact L_le.smul_mem c (ha d' hd')
        lie_mem' := fun {a b} ha hb d' hd' => by
          rw [lieHomogDecomp_lie]
          refine L_le.toSubmodule.sum_mem fun d₁ _ => L_le.toSubmodule.sum_mem fun d₂ _ => ?_
          split_ifs with heq
          · exact L_le.lie_mem (ha d₁ (by omega)) (hb d₂ (by omega))
          · exact L_le.zero_mem }
    have h_span_M₁ : LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (g '' { s' | s' ≠ s }) ≤ M₁ := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨s', hs', rfl⟩ d' hd'
      rw [lieHomogDecomp_of_mem (hH_top_hom s'.1 (g s') (hg_mem_top s')) (hdeg_pos s'),
        Finsupp.single_apply]
      split_ifs with heq
      · subst heq
        exact LieSubalgebra.subset_lieSpan ⟨s', ⟨hs', hd'⟩, rfl⟩
      · exact L_le.zero_mem
    have hs_le : g s ∈ L_le := by
      have h_in_M₁ := h_span_M₁ hs s.1 le_rfl
      change lieHomogDecomp (g s) s.1 ∈ L_le at h_in_M₁
      rwa [lieHomogDecomp_of_mem (hH_top_hom s.1 (g s) (hg_mem_top s)) (hdeg_pos s),
        Finsupp.single_eq_same] at h_in_M₁
    -- Step 2: Elements of degree = s.1 in L_le lie in (L_lt s.1).toSubmodule ⊔ span k B
    let B : Set (FreeLieAlgebra k X) := g '' { s' | s' ≠ s ∧ s'.1 = s.1 }
    let M₂ : LieSubalgebra k (FreeLieAlgebra k X) :=
      { carrier := { z | (∀ d' < s.1, lieHomogDecomp z d' ∈ L_lt s.1) ∧
          lieHomogDecomp z s.1 ∈ (L_lt s.1).toSubmodule ⊔ Submodule.span k B }
        zero_mem' := by
          have h0 : lieHomogDecomp (0 : FreeLieAlgebra k X) = 0 :=
            lieHomogDecomp_eq_of (fun _ => (lieHomogeneous k X _).zero_mem) rfl (by simp)
          simp [h0, (L_lt s.1).zero_mem]
        add_mem' := fun ha hb => ⟨fun d' hd' => by
            rw [lieHomogDecomp_add, Finsupp.add_apply]
            exact (L_lt s.1).add_mem (ha.1 d' hd') (hb.1 d' hd'), by
            rw [lieHomogDecomp_add, Finsupp.add_apply]
            exact Submodule.add_mem _ ha.2 hb.2⟩
        smul_mem' := fun c _ ha => ⟨fun d' hd' => by
            rw [lieHomogDecomp_smul, Finsupp.smul_apply]
            exact (L_lt s.1).smul_mem c (ha.1 d' hd'), by
            rw [lieHomogDecomp_smul, Finsupp.smul_apply]
            exact Submodule.smul_mem _ c ha.2⟩
        lie_mem' := fun {a b} ha hb => by
          refine ⟨fun d' hd' => ?_, ?_⟩
          · rw [lieHomogDecomp_lie]
            refine (L_lt s.1).toSubmodule.sum_mem fun d₁ _ =>
              (L_lt s.1).toSubmodule.sum_mem fun d₂ _ => ?_
            split_ifs with heq
            · exact (L_lt s.1).lie_mem (ha.1 d₁ (by omega)) (hb.1 d₂ (by omega))
            · exact (L_lt s.1).zero_mem
          · rw [lieHomogDecomp_lie]
            refine Submodule.sum_mem _ fun d₁ hd₁ => Submodule.sum_mem _ fun d₂ hd₂ => ?_
            split_ifs with heq
            · have hd₁_pos : 1 ≤ d₁ := Nat.pos_of_ne_zero fun h0 =>
                Finsupp.mem_support_iff.mp hd₁ (by rw [h0, lieHomogDecomp_zero_deg])
              have hd₂_pos : 1 ≤ d₂ := Nat.pos_of_ne_zero fun h0 =>
                Finsupp.mem_support_iff.mp hd₂ (by rw [h0, lieHomogDecomp_zero_deg])
              exact Submodule.mem_sup_left
                ((L_lt s.1).lie_mem (ha.1 d₁ (by omega)) (hb.1 d₂ (by omega)))
            · exact Submodule.zero_mem _ }
    have h_span_M₂ : L_le ≤ M₂ := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨s', ⟨hs', hs'_le⟩, rfl⟩
      rcases eq_or_lt_of_le hs'_le with hs'_eq | hs'_lt
      · refine ⟨fun d' hd' => ?_, ?_⟩
        · rw [lieHomogDecomp_of_mem (hH_top_hom s'.1 (g s') (hg_mem_top s')) (hdeg_pos s'),
            Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => by omega)]
          exact (L_lt s.1).zero_mem
        · rw [lieHomogDecomp_of_mem (hH_top_hom s'.1 (g s') (hg_mem_top s')) (hdeg_pos s'),
            hs'_eq, Finsupp.single_eq_same]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨s', ⟨hs', hs'_eq⟩, rfl⟩)
      · refine ⟨fun d' hd' => ?_, ?_⟩
        · rw [lieHomogDecomp_of_mem (hH_top_hom s'.1 (g s') (hg_mem_top s')) (hdeg_pos s'),
            Finsupp.single_apply]
          split_ifs with heq
          · subst heq; exact LieSubalgebra.subset_lieSpan ⟨s'.1, hs'_lt, hg_mem_top s'⟩
          · exact (L_lt s.1).zero_mem
        · rw [lieHomogDecomp_of_mem (hH_top_hom s'.1 (g s') (hg_mem_top s')) (hdeg_pos s'),
            Finsupp.single_apply, ite_eq_right_iff.mpr (fun heq => by omega)]
          exact Submodule.zero_mem _
    have hs_sup := (h_span_M₂ hs_le).2
    rw [lieHomogDecomp_of_mem (hH_top_hom s.1 (g s) (hg_mem_top s)) (hdeg_pos s),
      Finsupp.single_eq_same] at hs_sup
    rw [Submodule.mem_sup] at hs_sup
    obtain ⟨u, hu, v, hv, huv⟩ := hs_sup
    let B_Q : Set ↥(Q s.1) := (fun j => b s.1 j) '' { j | j ≠ s.2 }
    have hv_Q : ∃ vQ : ↥(Q s.1), vQ.1.1 = v ∧ vQ ∈ Submodule.span k B_Q := by
      refine Submodule.span_induction (p := fun v _ =>
          ∃ vQ : ↥(Q s.1), vQ.1.1 = v ∧ vQ ∈ Submodule.span k B_Q)
        ?_ ⟨0, rfl, Submodule.zero_mem _⟩ ?_ ?_ hv
      · rintro _ ⟨s', ⟨hs'_ne, hs'_eq⟩, rfl⟩
        rcases s' with ⟨d', j'⟩
        dsimp only at hs'_eq
        subst hs'_eq
        have hj' : j' ≠ s.2 := fun h => hs'_ne (by subst h; rfl)
        exact ⟨b s.1 j', rfl, Submodule.subset_span ⟨j', hj', rfl⟩⟩
      · rintro _ _ _ _ ⟨v₁, hv₁_eq, hv₁⟩ ⟨v₂, hv₂_eq, hv₂⟩
        exact ⟨v₁ + v₂, by simp [hv₁_eq, hv₂_eq], Submodule.add_mem _ hv₁ hv₂⟩
      · rintro c _ _ ⟨v₁, hv₁_eq, hv₁⟩
        exact ⟨c • v₁, by simp [hv₁_eq], Submodule.smul_mem _ c hv₁⟩
    obtain ⟨vQ, hvQ_eq, hvQ_mem⟩ := hv_Q
    have hu_mem : u ∈ H_top s.1 := by
      have h_eq : u = g s - v := eq_sub_of_add_eq huv
      rw [h_eq, ← hvQ_eq]
      exact (H_top s.1).sub_mem (hg_mem_top s) vQ.1.2
    let u_top : ↥(H_top s.1) := ⟨u, hu_mem⟩
    have hu_P : u_top ∈ P s.1 := hu
    have hu_Q : u_top ∈ Q s.1 := by
      have h_eq : u_top = ⟨g s, hg_mem_top s⟩ - vQ.1 := by
        ext1
        simpa [u_top, hvQ_eq] using eq_sub_of_add_eq huv
      rw [h_eq]
      exact (Q s.1).sub_mem (hg_mem_Q s) vQ.2
    have hu0 : u_top = 0 := (hPQ s.1).disjoint.le_bot ⟨hu_P, hu_Q⟩
    have h_gs_eq_v : (⟨g s, hg_mem_top s⟩ : ↥(H_top s.1)) = vQ.1 := by
      have h_eq : (⟨g s, hg_mem_top s⟩ : ↥(H_top s.1)) - vQ.1 = u_top := by
        ext1
        simpa [u_top, hvQ_eq] using (eq_sub_of_add_eq huv).symm
      rw [hu0, sub_eq_zero] at h_eq
      exact h_eq
    have h_b_mem : b s.1 s.2 ∈ Submodule.span k B_Q := by
      have : b s.1 s.2 = vQ := by
        ext1
        exact h_gs_eq_v
      rw [this]
      exact hvQ_mem
    have h_not_mem := (b s.1).linearIndependent.notMem_span_image (s := { j | j ≠ s.2 })
      (fun h => h rfl)
    exact h_not_mem h_b_mem
  have h_inj : Function.Injective (FreeLieAlgebra.lift k f) :=
    shirshov_top_homogeneous_independent f g (fun s => s.1) hdeg_pos hg_hom hrem hg_indep
  have h_mem_H : ∀ y : FreeLieAlgebra k Y, FreeLieAlgebra.lift k f y ∈ H := by
    intro y
    have h_range : FreeLieAlgebra.lift k f y ∈
        LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (Set.range f) := by
      let L_im : LieSubalgebra k (FreeLieAlgebra k X) :=
        (FreeLieAlgebra.lift k f).range
      change FreeLieAlgebra.lift k f y ∈ LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (Set.range f)
      have h_sub : (FreeLieAlgebra.lift k f).range ≤
          LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (Set.range f) := by
        rw [LieHom.range_eq_map, LieSubalgebra.map_le_iff_le_comap, top_le_iff]
        ext y
        simp only [LieSubalgebra.mem_top, iff_true]
        exact freeLie_subalgebra_eq_top_of_of_mem _ (fun s => by
          change FreeLieAlgebra.lift k f (FreeLieAlgebra.of k s) ∈
            LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (Set.range f)
          rw [FreeLieAlgebra.lift_of_apply]
          exact LieSubalgebra.subset_lieSpan ⟨s, rfl⟩) y
      exact h_sub ⟨y, rfl⟩
    have h_span_le : LieSubalgebra.lieSpan k (FreeLieAlgebra k X) (Set.range f) ≤ H := by
      rw [LieSubalgebra.lieSpan_le]
      rintro _ ⟨s, rfl⟩
      exact (hf_spec s).1
    exact h_span_le h_range
  have h_surj : ∀ n : ℕ, ∀ x ∈ H, lieDeg x ≤ n →
      ∃ y : FreeLieAlgebra k Y, FreeLieAlgebra.lift k f y = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro x hx hxn
      by_cases hx0 : x = 0
      · subst hx0
        exact ⟨0, map_zero _⟩
      · have hdx_pos : 1 ≤ lieDeg x := lieDeg_pos_of_ne_zero hx0
        let d := lieDeg x
        have hy_top : lieTopPart x ∈ H_top d :=
          Submodule.subset_span ⟨x, hx, hx0, rfl, rfl⟩
        let y_sub : ↥(H_top d) := ⟨lieTopPart x, hy_top⟩
        have hy_sup : y_sub ∈ P d ⊔ Q d := by
          rw [(hPQ d).codisjoint.eq_top]
          trivial
        rw [Submodule.mem_sup] at hy_sup
        obtain ⟨p_sub, hp_P, q_sub, hq_Q, hpq⟩ := hy_sup
        -- Approximate p_sub ∈ P d ⊆ L_lt d
        let M_approx : LieSubalgebra k (FreeLieAlgebra k X) :=
          { carrier := { w | ∀ m ≤ d, ∃ u : FreeLieAlgebra k Y,
              lieHomogDecomp (FreeLieAlgebra.lift k f u) m = lieHomogDecomp w m ∧
              ∀ m' > m, lieHomogDecomp (FreeLieAlgebra.lift k f u) m' = 0 }
            zero_mem' := fun m _ => ⟨0, by simp [lieHomogDecomp_zero],
              fun m' _ => by simp [lieHomogDecomp_zero]⟩
            add_mem' := fun ha hb m hm => by
              obtain ⟨u₁, h₁, h₁_gt⟩ := ha m hm
              obtain ⟨u₂, h₂, h₂_gt⟩ := hb m hm
              refine ⟨u₁ + u₂, ?_, fun m' hm' => ?_⟩
              · rw [map_add, lieHomogDecomp_add, lieHomogDecomp_add, Finsupp.add_apply,
                  Finsupp.add_apply, h₁, h₂]
              · rw [map_add, lieHomogDecomp_add, Finsupp.add_apply, h₁_gt m' hm', h₂_gt m' hm',
                  add_zero]
            smul_mem' := fun c _ ha m hm => by
              obtain ⟨u, h₁, h₁_gt⟩ := ha m hm
              refine ⟨c • u, ?_, fun m' hm' => ?_⟩
              · rw [map_smul, lieHomogDecomp_smul, lieHomogDecomp_smul, Finsupp.smul_apply,
                  Finsupp.smul_apply, h₁]
              · rw [map_smul, lieHomogDecomp_smul, Finsupp.smul_apply, h₁_gt m' hm', smul_zero]
            lie_mem' := fun {a b} ha hb m hm => by
              have h_term : ∀ d₁ d₂ : ℕ, d₁ + d₂ = m →
                  ∃ u : FreeLieAlgebra k Y,
                    lieHomogDecomp (FreeLieAlgebra.lift k f u) m =
                      ⁅lieHomogDecomp a d₁, lieHomogDecomp b d₂⁆ ∧
                    ∀ m' > m, lieHomogDecomp (FreeLieAlgebra.lift k f u) m' = 0 := by
                intro d₁ d₂ hd₁₂
                obtain ⟨u₁, h₁, h₁_gt⟩ := ha d₁ (by omega)
                obtain ⟨u₂, h₂, h₂_gt⟩ := hb d₂ (by omega)
                refine ⟨⁅u₁, u₂⁆, ?_, fun m' hm' => ?_⟩
                · rw [LieHom.map_lie, lieHomogDecomp_lie]
                  have h_eq : ∀ p₁ ∈ (lieHomogDecomp (FreeLieAlgebra.lift k f u₁)).support,
                      ∀ p₂ ∈ (lieHomogDecomp (FreeLieAlgebra.lift k f u₂)).support,
                        p₁ + p₂ = m → p₁ = d₁ ∧ p₂ = d₂ := by
                    intro p₁ hp₁ p₂ hp₂ hp₁₂
                    have hp₁_le : p₁ ≤ d₁ := by
                      by_contra hlt; push Not at hlt
                      exact Finsupp.mem_support_iff.mp hp₁ (h₁_gt p₁ hlt)
                    have hp₂_le : p₂ ≤ d₂ := by
                      by_contra hlt; push Not at hlt
                      exact Finsupp.mem_support_iff.mp hp₂ (h₂_gt p₂ hlt)
                    omega
                  have h_sum1 : ∀ p₁ ∈ (lieHomogDecomp (FreeLieAlgebra.lift k f u₁)).support,
                      (∑ p₂ ∈ (lieHomogDecomp (FreeLieAlgebra.lift k f u₂)).support,
                        if p₁ + p₂ = m then
                          ⁅lieHomogDecomp (FreeLieAlgebra.lift k f u₁) p₁,
                            lieHomogDecomp (FreeLieAlgebra.lift k f u₂) p₂⁆
                        else 0) =
                      if p₁ = d₁ then
                        if d₂ ∈ (lieHomogDecomp (FreeLieAlgebra.lift k f u₂)).support then
                          ⁅lieHomogDecomp (FreeLieAlgebra.lift k f u₁) d₁,
                            lieHomogDecomp (FreeLieAlgebra.lift k f u₂) d₂⁆
                        else 0
                      else 0 := by
                    intro p₁ hp₁
                    by_cases hp₁_eq : p₁ = d₁
                    · subst hp₁_eq
                      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h)]
                      by_cases hd₂_supp : d₂ ∈ (lieHomogDecomp (FreeLieAlgebra.lift k f u₂)).support
                      · rw [ite_eq_left_iff.mpr (fun h => absurd hd₂_supp h), Finset.sum_eq_single d₂]
                        · rw [ite_eq_left_iff.mpr (fun h => absurd hd₁₂ h)]
                        · intro p₂ hp₂ hp₂_ne
                          rw [ite_eq_right_iff.mpr (fun heq => absurd (h_eq p₁ hp₁ p₂ hp₂ heq).2 hp₂_ne)]
                        · intro habs; exact absurd hd₂_supp habs
                      · rw [ite_eq_right_iff.mpr (fun h => absurd h hd₂_supp)]
                        refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
                        rw [ite_eq_right_iff.mpr (fun heq =>
                          absurd ((h_eq p₁ hp₁ p₂ hp₂ heq).2 ▸ hp₂) hd₂_supp)]
                    · rw [ite_eq_right_iff.mpr (fun h => absurd h hp₁_eq)]
                      refine Finset.sum_eq_zero fun p₂ hp₂ => ?_
                      rw [ite_eq_right_iff.mpr (fun heq =>
                        absurd (h_eq p₁ hp₁ p₂ hp₂ heq).1 hp₁_eq)]
                  rw [Finset.sum_congr rfl h_sum1]
                  simp only [Finset.sum_ite_eq']
                  split_ifs with hd₁_supp hd₂_supp
                  · rw [h₁, h₂]
                  · have h20 : lieHomogDecomp b d₂ = 0 := by
                      rw [← h₂]; exact Finsupp.notMem_support_iff.mp hd₂_supp
                    rw [h20, lie_zero]
                  · have h10 : lieHomogDecomp a d₁ = 0 := by
                      rw [← h₁]; exact Finsupp.notMem_support_iff.mp hd₁_supp
                    rw [h10, zero_lie]
                · rw [LieHom.map_lie, lieHomogDecomp_lie]
                  refine Finset.sum_eq_zero fun p₁ hp₁ => Finset.sum_eq_zero fun p₂ hp₂ => ?_
                  have hp₁_le : p₁ ≤ d₁ := by
                    by_contra hlt; push Not at hlt
                    exact Finsupp.mem_support_iff.mp hp₁ (h₁_gt p₁ hlt)
                  have hp₂_le : p₂ ≤ d₂ := by
                    by_contra hlt; push Not at hlt
                    exact Finsupp.mem_support_iff.mp hp₂ (h₂_gt p₂ hlt)
                  rw [ite_eq_right_iff.mpr (fun heq => by omega)]
              choose U hU using h_term
              let S₁ := (lieHomogDecomp a).support
              let S₂ := (lieHomogDecomp b).support
              let u_sum : FreeLieAlgebra k Y :=
                ∑ d₁ ∈ S₁, ∑ d₂ ∈ S₂,
                  if h : d₁ + d₂ = m then U d₁ d₂ h else 0
              have h_lift_sum : ∀ (s' : Finset ℕ) (F : ℕ → FreeLieAlgebra k Y),
                  FreeLieAlgebra.lift k f (∑ i ∈ s', F i) =
                    ∑ i ∈ s', FreeLieAlgebra.lift k f (F i) := fun s' F =>
                map_sum (FreeLieAlgebra.lift k f).toLinearMap F s'
              have h_decomp_sum : ∀ (s' : Finset ℕ) (F : ℕ → FreeLieAlgebra k X)
                  (k' : ℕ), lieHomogDecomp (∑ i ∈ s', F i) k' = ∑ i ∈ s', lieHomogDecomp (F i) k' := by
                intro s' F k'
                induction s' using Finset.induction_on with
                | empty => simp [lieHomogDecomp_zero]
                | @insert x' s' hx' ihs =>
                  rw [Finset.sum_insert hx', lieHomogDecomp_add, Finsupp.add_apply, ihs,
                    Finset.sum_insert hx']
              refine ⟨u_sum, ?_, fun m' hm' => ?_⟩
              · rw [lieHomogDecomp_lie]
                dsimp only [u_sum]
                rw [h_lift_sum, h_decomp_sum]
                refine Finset.sum_congr rfl fun d₁ _ => ?_
                rw [h_lift_sum, h_decomp_sum]
                refine Finset.sum_congr rfl fun d₂ _ => ?_
                split_ifs with heq
                · exact (hU d₁ d₂ heq).1
                · simp [map_zero, lieHomogDecomp_zero]
              · dsimp only [u_sum]
                rw [h_lift_sum, h_decomp_sum]
                refine Finset.sum_eq_zero fun d₁ _ => ?_
                rw [h_lift_sum, h_decomp_sum]
                refine Finset.sum_eq_zero fun d₂ _ => ?_
                split_ifs with heq
                · exact (hU d₁ d₂ heq).2 m' hm'
                · simp [map_zero, lieHomogDecomp_zero] }
        have h_lt_approx : L_lt d ≤ M_approx := by
          rw [LieSubalgebra.lieSpan_le]
          rintro z ⟨d', hd', hz_top⟩ m hm
          by_cases hz0 : z = 0
          · subst hz0
            exact ⟨0, by simp [lieHomogDecomp_zero],
              fun m' _ => by simp [lieHomogDecomp_zero]⟩
          · obtain ⟨x', hx', hx'0, hx'_deg, hx'_top⟩ := hH_top_witness d' z hz_top hz0
            have hd'_pos : 1 ≤ d' := by rw [← hx'_deg]; exact lieDeg_pos_of_ne_zero hx'0
            rw [lieHomogDecomp_of_mem (hH_top_hom d' z hz_top) hd'_pos, Finsupp.single_apply]
            split_ifs with heq
            · subst heq
              obtain ⟨u, hu⟩ := ihn d' (by omega) x' hx' (le_of_eq hx'_deg)
              refine ⟨u, ?_, fun m' hm' => ?_⟩
              · rw [hu, ← hx'_top]
                unfold lieTopPart
                rw [hx'_deg]
              · rw [hu]
                exact lieHomogDecomp_eq_zero_of_lt (by rw [hx'_deg]; exact hm')
            · exact ⟨0, by simp [lieHomogDecomp_zero],
                fun m' _ => by simp [lieHomogDecomp_zero]⟩
        obtain ⟨u_p, hu_p_d, hu_p_gt⟩ := h_lt_approx hp_P d le_rfl
        have hu_p_d' : lieHomogDecomp (FreeLieAlgebra.lift k f u_p) d = (p_sub : FreeLieAlgebra k X) := by
          rw [hu_p_d]
          change lieHomogDecomp p_sub.1 d = p_sub.1
          rw [lieHomogDecomp_of_mem (hH_top_hom d p_sub.1 p_sub.2) hdx_pos, Finsupp.single_eq_same]
        -- Approximate q_sub ∈ Q d using basis b d
        have hq_span : (⟨q_sub, hq_Q⟩ : ↥(Q d)) ∈ Submodule.span k (Set.range (b d)) := by
          rw [(b d).span_eq]; exact Submodule.mem_top
        have hq_approx : ∃ u_q : FreeLieAlgebra k Y,
            lieHomogDecomp (FreeLieAlgebra.lift k f u_q) d = (q_sub : FreeLieAlgebra k X) ∧
            ∀ m' > d, lieHomogDecomp (FreeLieAlgebra.lift k f u_q) m' = 0 := by
          refine Submodule.span_induction (p := fun q _ => ∃ u_q : FreeLieAlgebra k Y,
              lieHomogDecomp (FreeLieAlgebra.lift k f u_q) d = ((q : ↥(Q d)) : FreeLieAlgebra k X) ∧
              ∀ m' > d, lieHomogDecomp (FreeLieAlgebra.lift k f u_q) m' = 0)
            ?_ ⟨0, by simp [lieHomogDecomp_zero], fun m' _ => by simp [lieHomogDecomp_zero]⟩
            ?_ ?_ hq_span
          · rintro _ ⟨j, rfl⟩
            refine ⟨FreeLieAlgebra.of k ⟨d, j⟩, ?_, fun m' hm' => ?_⟩
            · rw [FreeLieAlgebra.lift_of_apply]
              have := (hf_spec ⟨d, j⟩).2.2.2
              unfold lieTopPart at this
              rw [(hf_spec ⟨d, j⟩).2.2.1] at this
              exact this
            · rw [FreeLieAlgebra.lift_of_apply]
              exact lieHomogDecomp_eq_zero_of_lt (by rw [(hf_spec ⟨d, j⟩).2.2.1]; exact hm')
          · rintro _ _ _ _ ⟨u₁, h₁, h₁_gt⟩ ⟨u₂, h₂, h₂_gt⟩
            refine ⟨u₁ + u₂, ?_, fun m' hm' => ?_⟩
            · rw [map_add, lieHomogDecomp_add, Finsupp.add_apply, h₁, h₂]; rfl
            · rw [map_add, lieHomogDecomp_add, Finsupp.add_apply, h₁_gt m' hm', h₂_gt m' hm',
                add_zero]
          · rintro c _ _ ⟨u₁, h₁, h₁_gt⟩
            refine ⟨c • u₁, ?_, fun m' hm' => ?_⟩
            · rw [map_smul, lieHomogDecomp_smul, Finsupp.smul_apply, h₁]; rfl
            · rw [map_smul, lieHomogDecomp_smul, Finsupp.smul_apply, h₁_gt m' hm', smul_zero]
        obtain ⟨u_q, hu_q_d, hu_q_gt⟩ := hq_approx
        let u := u_p + u_q
        have h_rem_H : x - FreeLieAlgebra.lift k f u ∈ H := H.sub_mem hx (h_mem_H u)
        have h_rem_deg : lieDeg (x - FreeLieAlgebra.lift k f u) < d := by
          by_cases hrem0 : x - FreeLieAlgebra.lift k f u = 0
          · rw [hrem0, lieDeg_zero]; exact hdx_pos
          · have h_mem_sup : lieDeg (x - FreeLieAlgebra.lift k f u) ∈
                (lieHomogDecomp (x - FreeLieAlgebra.lift k f u)).support := by
              rw [Finsupp.mem_support_iff]
              exact lieTopPart_ne_zero hrem0
            by_contra hge
            push Not at hge
            apply Finsupp.mem_support_iff.mp h_mem_sup
            rw [lieHomogDecomp_sub, Finsupp.sub_apply, map_add, lieHomogDecomp_add, Finsupp.add_apply]
            rcases eq_or_lt_of_le hge with heq | hgt
            · have h_eq_d : lieDeg (x - (FreeLieAlgebra.lift k f u_p + FreeLieAlgebra.lift k f u_q)) = d :=
                by simpa [u, map_add] using heq.symm
              rw [h_eq_d, hu_p_d', hu_q_d]
              have h_pq_eq : (p_sub : FreeLieAlgebra k X) + (q_sub : FreeLieAlgebra k X) =
                  lieTopPart x := congrArg Subtype.val hpq
              rw [h_pq_eq]
              have h_top_eq : lieTopPart x = lieHomogDecomp x d := rfl
              rw [h_top_eq, sub_self]
            · have hgt' : d < lieDeg (x - (FreeLieAlgebra.lift k f u_p + FreeLieAlgebra.lift k f u_q)) :=
                by simpa [u, map_add] using hgt
              have hx_gt : lieHomogDecomp x
                  (lieDeg (x - (FreeLieAlgebra.lift k f u_p + FreeLieAlgebra.lift k f u_q))) = 0 :=
                lieHomogDecomp_eq_zero_of_lt hgt'
              rw [hx_gt, hu_p_gt _ hgt', hu_q_gt _ hgt', add_zero, sub_zero]
        obtain ⟨v, hv⟩ := ihn (lieDeg (x - FreeLieAlgebra.lift k f u)) (by omega)
          (x - FreeLieAlgebra.lift k f u) h_rem_H le_rfl
        refine ⟨u + v, ?_⟩
        rw [map_add, hv, add_sub_cancel]
  refine ⟨Y, f, fun s => (hf_spec s).1, h_inj, ?_⟩
  ext x
  simp only [Set.mem_range, SetLike.mem_coe]
  constructor
  · rintro ⟨y, rfl⟩; exact h_mem_H y
  · intro hx; exact h_surj (lieDeg x) x hx le_rfl

/-- **Shirshov-Witt theorem**: Every Lie subalgebra `H` of a free Lie algebra `FreeLieAlgebra k X`
over a field `k` is isomorphic as a Lie algebra over `k` to a free Lie algebra `FreeLieAlgebra k Y`. -/
theorem shirshov_witt {k : Type u_k} {X : Type u_X} [Field k]
    (H : LieSubalgebra k (FreeLieAlgebra k X)) :
    ∃ (Y : Type (max u_k u_X)), Nonempty (FreeLieAlgebra k Y ≃ₗ⁅k⁆ H) := by
  obtain ⟨Y, f, hf_mem, hf_inj, hf_range⟩ := shirshov_witt_exists_basis H
  let φ : FreeLieAlgebra k Y →ₗ⁅k⁆ H :=
    FreeLieAlgebra.lift k (fun y => ⟨f y, hf_mem y⟩)
  have h_comp : H.incl.comp φ = FreeLieAlgebra.lift k f := by
    apply FreeLieAlgebra.hom_ext
    intro y
    simp [φ]
  have h_inj : Function.Injective φ := by
    intro a b hab
    apply hf_inj
    have := congrArg (fun z => (H.incl z : FreeLieAlgebra k X)) hab
    simpa [← LieHom.comp_apply, h_comp] using this
  have h_surj : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    have hx_range : x ∈ Set.range (FreeLieAlgebra.lift k f) := by rw [hf_range]; exact hx
    obtain ⟨y, hy⟩ := hx_range
    refine ⟨y, Subtype.ext ?_⟩
    have h1 : (H.incl (φ y) : FreeLieAlgebra k X) = FreeLieAlgebra.lift k f y := by
      simp [← LieHom.comp_apply, h_comp]
    exact h1.trans hy
  refine ⟨Y, ⟨{ Equiv.ofBijective φ ⟨h_inj, h_surj⟩ with
              map_add' := φ.map_add
              map_smul' := φ.map_smul
              map_lie' := fun {_ _} => φ.map_lie _ _ }⟩⟩

end

end ShirshovWitt
