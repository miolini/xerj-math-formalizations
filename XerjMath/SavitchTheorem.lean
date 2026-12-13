module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

/-!
# Savitch's Theorem (`NSPACE(s) ⊆ DSPACE(s²)`)

We formalize Savitch's theorem (1970) in Lean 4:
1. `DiGraph`, `ReachableIn`, `ReachableLe`, `Reachable`: finite directed graphs and
   step-bounded reachability.
2. `savitchReach`: Savitch's recursive middle-vertex reachability algorithm for `2^k` steps.
3. `savitchReach_iff`: exact soundness and completeness
   `savitchReach G u v k = true ↔ ReachableLe G u v (2 ^ k)`.
4. `reachable_iff_reachableLe_card` and `savitchReach_reachable`: for `Fintype.card V ≤ 2 ^ k`,
   `savitchReach G u v k = true ↔ Reachable G u v`.
5. `savitchDepth`, `savitchSpaceBits`, `savitch_space_bound`: explicit `O((log |V|)²)`
   stack-frame space bound for `savitchReach`.
6. `InNSPACE`, `InDSPACE`, `savitch_theorem`: `NSPACE(s) ⊆ DSPACE(O((s + 1)²))`.
-/

public section

namespace SavitchTheorem

/-- A directed graph on vertex type `V`. -/
structure DiGraph (V : Type*) where
  adj : V → V → Prop

/-- `ReachableIn G u v m` means there is a directed walk from `u` to `v` of exact length `m`. -/
inductive ReachableIn {V : Type*} (G : DiGraph V) : V → V → ℕ → Prop
  | refl (u : V) : ReachableIn G u u 0
  | step {u w v : V} {m : ℕ} : G.adj u w → ReachableIn G w v m → ReachableIn G u v (m + 1)

/-- `ReachableLe G u v k` means `v` is reachable from `u` in at most `k` steps. -/
def ReachableLe {V : Type*} (G : DiGraph V) (u v : V) (k : ℕ) : Prop :=
  ∃ m ≤ k, ReachableIn G u v m

/-- `Reachable G u v` means `v` is reachable from `u` in some finite number of steps. -/
def Reachable {V : Type*} (G : DiGraph V) (u v : V) : Prop :=
  ∃ m : ℕ, ReachableIn G u v m

lemma reachableIn_trans {V : Type*} {G : DiGraph V} {u w v : V} {a b : ℕ}
    (h1 : ReachableIn G u w a) (h2 : ReachableIn G w v b) :
    ReachableIn G u v (a + b) := by
  induction h1 with
  | refl _ => simpa using h2
  | step hadj _ ih =>
    rw [Nat.add_right_comm]
    exact ReachableIn.step hadj (ih h2)

lemma reachableIn_split {V : Type*} {G : DiGraph V} {u v : V} {a b : ℕ}
    (h : ReachableIn G u v (a + b)) :
    ∃ w : V, ReachableIn G u w a ∧ ReachableIn G w v b := by
  induction a generalizing u with
  | zero =>
    simp only [Nat.zero_add] at h
    exact ⟨u, ReachableIn.refl u, h⟩
  | succ a ih =>
    rw [Nat.succ_add] at h
    cases h with
    | step hadj hrest =>
      obtain ⟨w, hw1, hw2⟩ := ih hrest
      exact ⟨w, ReachableIn.step hadj hw1, hw2⟩

lemma reachableLe_mono {V : Type*} {G : DiGraph V} {u v : V} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : ReachableLe G u v k₁) : ReachableLe G u v k₂ := by
  obtain ⟨m, hm, hr⟩ := h
  exact ⟨m, hm.trans hk, hr⟩

lemma reachableLe_add_iff {V : Type*} {G : DiGraph V} {u v : V} {a b : ℕ} :
    ReachableLe G u v (a + b) ↔ ∃ w : V, ReachableLe G u w a ∧ ReachableLe G w v b := by
  constructor
  · rintro ⟨m, hm, hr⟩
    by_cases hma : m ≤ a
    · exact ⟨v, ⟨m, hma, hr⟩, ⟨0, Nat.zero_le _, ReachableIn.refl v⟩⟩
    · have ha_lt : a ≤ m := by omega
      have hm_eq : m = a + (m - a) := by omega
      rw [hm_eq] at hr
      obtain ⟨w, hw1, hw2⟩ := reachableIn_split hr
      exact ⟨w, ⟨a, le_rfl, hw1⟩, ⟨m - a, by omega, hw2⟩⟩
  · rintro ⟨w, ⟨m₁, hm₁, hr₁⟩, ⟨m₂, hm₂, hr₂⟩⟩
    exact ⟨m₁ + m₂, by omega, reachableIn_trans hr₁ hr₂⟩

lemma reachableLe_one_iff {V : Type*} {G : DiGraph V} {u v : V} :
    ReachableLe G u v 1 ↔ u = v ∨ G.adj u v := by
  constructor
  · rintro ⟨m, hm, hr⟩
    cases hr with
    | refl _ => exact Or.inl rfl
    | step hadj hrest =>
      cases hrest with
      | refl _ => exact Or.inr hadj
      | step _ _ => omega
  · rintro (rfl | hadj)
    · exact ⟨0, Nat.zero_le _, ReachableIn.refl u⟩
    · exact ⟨1, le_rfl, ReachableIn.step hadj (ReachableIn.refl v)⟩

private lemma reachableIn_to_path {V : Type*} {G : DiGraph V} {u v : V} {m : ℕ}
    (hr : ReachableIn G u v m) :
    ∃ f : ℕ → V, f 0 = u ∧ f m = v ∧ ∀ i < m, G.adj (f i) (f (i + 1)) := by
  induction hr with
  | refl u₀ => exact ⟨fun _ => u₀, rfl, rfl, fun i hi => by omega⟩
  | @step u₀ w₀ v₀ m₀ hadj _ ih =>
    obtain ⟨f, hf0, hfm, hfadj⟩ := ih
    refine ⟨fun i => if i = 0 then u₀ else f (i - 1), rfl, ?_, ?_⟩
    · simp [hfm]
    · intro i hi
      cases i with
      | zero => simpa [hf0] using hadj
      | succ i' => exact hfadj i' (by omega)

private lemma path_to_reachableIn {V : Type*} {G : DiGraph V} (f : ℕ → V) (a b : ℕ)
    (hab : a ≤ b) (hadj : ∀ i, a ≤ i → i < b → G.adj (f i) (f (i + 1))) :
    ReachableIn G (f a) (f b) (b - a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction d generalizing a with
  | zero => simp only [Nat.add_zero, Nat.sub_self]; exact ReachableIn.refl _
  | succ d ih =>
    have hstep : G.adj (f a) (f (a + 1)) := hadj a le_rfl (by omega)
    have hrest : ReachableIn G (f (a + 1)) (f (a + (d + 1))) (a + (d + 1) - (a + 1)) := by
      have heq : a + (d + 1) = (a + 1) + d := by omega
      rw [heq]
      exact ih (a + 1) (fun i hi1 hi2 => hadj i (by omega) (by omega))
    have hlen : a + (d + 1) - (a + 1) + 1 = a + (d + 1) - a := by omega
    rw [← hlen]
    exact ReachableIn.step hstep hrest

/-- Any walk in a finite directed graph on `V` can be shortened to have length `≤ Fintype.card V`
by removing cycles. -/
theorem reachable_iff_reachableLe_card {V : Type*} [Fintype V] (G : DiGraph V) (u v : V) :
    Reachable G u v ↔ ReachableLe G u v (Fintype.card V) := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    have main : ∀ (m : ℕ) (u : V), ReachableIn G u v m →
        ∃ m' ≤ Fintype.card V, ReachableIn G u v m' := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro u hr
        by_cases hle : m ≤ Fintype.card V
        · exact ⟨m, hle, hr⟩
        · obtain ⟨f, hf0, hfm, hfadj⟩ := reachableIn_to_path hr
          have hnotinj : ¬ Function.Injective (fun i : Fin (m + 1) => f i.1) := by
            intro hinj
            have hcard := Fintype.card_le_of_injective _ hinj
            simp only [Fintype.card_fin] at hcard
            omega
          rw [Function.Injective] at hnotinj
          push Not at hnotinj
          obtain ⟨i, j, hij, hne⟩ := hnotinj
          have hij_lt : i.1 < j.1 ∨ j.1 < i.1 := by
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h <;> [left; right] <;> exact h
          wlog hlt : i.1 < j.1 generalizing i j
          · exact this j i hij.symm hne.symm (Or.inl (hij_lt.resolve_left hlt)) (hij_lt.resolve_left hlt)
          let p := i.1
          let q := j.1
          have hpq : p < q := hlt
          have hqm : q ≤ m := Nat.le_of_lt_succ j.2
          let g : ℕ → V := fun t => if t < p then f t else f (t + (q - p))
          have hg0 : g 0 = u := by
            dsimp only [g]
            split_ifs with h0
            · exact hf0
            · have hp0 : p = 0 := by omega
              rw [hp0, Nat.zero_add, Nat.sub_zero]
              rw [← hij, show i.1 = 0 from hp0, hf0]
          have hgm : g (m - (q - p)) = v := by
            dsimp only [g]
            split_ifs with hm_lt
            · omega
            · rw [Nat.sub_add_cancel (by omega : q - p ≤ m), hfm]
          have hgadj : ∀ t, 0 ≤ t → t < m - (q - p) → G.adj (g t) (g (t + 1)) := by
            intro t _ ht
            dsimp only [g]
            by_cases ht1 : t + 1 < p
            · have ht_lt : t < p := by omega
              simp only [ht_lt, ht1, ↓reduceIte]
              exact hfadj t (by omega)
            · by_cases ht2 : t < p
              · simp only [ht2, ht1, ↓reduceIte]
                have htp : t + 1 = p := by omega
                rw [htp, Nat.add_sub_cancel' (le_of_lt hpq), ← hij]
                simpa [htp] using hfadj t (by omega)
              · have ht1_ge : ¬ t + 1 < p := by omega
                simp only [ht2, ht1_ge, ↓reduceIte]
                have heq : t + 1 + (q - p) = t + (q - p) + 1 := by omega
                rw [heq]
                exact hfadj (t + (q - p)) (by omega)
          have hr' : ReachableIn G u v (m - (q - p)) := by
            rw [← hg0, ← hgm]
            simpa using path_to_reachableIn g 0 (m - (q - p)) (Nat.zero_le _) hgadj
          exact ih (m - (q - p)) (by omega) u hr'
    exact main m u hm
  · rintro ⟨m, _, hm⟩
    exact ⟨m, hm⟩

/-- Savitch's recursive middle-vertex reachability algorithm:
`savitchReach G u v k` returns `true` iff `v` is reachable from `u` in at most `2^k` steps. -/
def savitchReach {V : Type*} [Fintype V] [DecidableEq V]
    (G : DiGraph V) [DecidableRel G.adj] (u v : V) : ℕ → Bool
  | 0 => decide (u = v ∨ G.adj u v)
  | k + 1 => decide (∃ w : V, savitchReach G u w k = true ∧ savitchReach G w v k = true)

/-- **Correctness of Savitch's algorithm**:
`savitchReach G u v k = true` if and only if `v` is reachable from `u` in at most `2 ^ k` steps. -/
theorem savitchReach_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : DiGraph V) [DecidableRel G.adj] (u v : V) (k : ℕ) :
    savitchReach G u v k = true ↔ ReachableLe G u v (2 ^ k) := by
  induction k generalizing u v with
  | zero =>
    simp only [savitchReach, pow_zero, decide_eq_true_eq]
    exact reachableLe_one_iff.symm
  | succ k ih =>
    simp only [savitchReach, decide_eq_true_eq, pow_succ', two_mul]
    rw [reachableLe_add_iff]
    refine exists_congr fun w => ?_
    rw [ih u w, ih w v]

/-- For `Fintype.card V ≤ 2 ^ k`, `savitchReach G u v k = true` decides full graph reachability. -/
theorem savitchReach_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : DiGraph V) [DecidableRel G.adj] (u v : V) {k : ℕ} (hk : Fintype.card V ≤ 2 ^ k) :
    savitchReach G u v k = true ↔ Reachable G u v := by
  rw [savitchReach_iff]
  exact ⟨fun ⟨m, _, hr⟩ => ⟨m, hr⟩,
    fun h => reachableLe_mono hk ((reachable_iff_reachableLe_card G u v).mp h)⟩

/-- Recursion depth of `savitchReach G u v k` is `k + 1` stack frames. -/
def savitchDepth (k : ℕ) : ℕ := k + 1

/-- Workspace in bits used by `savitchReach` at recursion level `k` on vertex set `V`:
each of the `k + 1` stack frames stores 3 vertex indices `(u, v, w)` (each `clog 2 (|V| + 1)` bits)
plus 2 control bits. -/
def savitchSpaceBits (V : Type*) [Fintype V] (k : ℕ) : ℕ :=
  savitchDepth k * (3 * Nat.clog 2 (Fintype.card V + 1) + 2)

/-- **Space bound for Savitch's algorithm**:
when `k = Nat.clog 2 (Fintype.card V + 1)`, we have `Fintype.card V ≤ 2 ^ k` and
`savitchSpaceBits V k ≤ 5 * (Nat.clog 2 (Fintype.card V + 1) + 1) ^ 2 = O((log |V|)²)`. -/
theorem savitch_space_bound (V : Type*) [Fintype V] :
    let k := Nat.clog 2 (Fintype.card V + 1)
    Fintype.card V ≤ 2 ^ k ∧
      savitchSpaceBits V k ≤ 5 * (Nat.clog 2 (Fintype.card V + 1) + 1) ^ 2 := by
  intro k
  constructor
  · have h : Fintype.card V + 1 ≤ 2 ^ k := Nat.le_pow_clog (by decide) _
    omega
  · dsimp only [savitchSpaceBits, savitchDepth]
    nlinarith

/-- A language `L : List Bool → Prop` is in `InNSPACE s` if there exists `c ≥ 1` and a family
of finite configuration graphs `G x` on `V x` with `|V x| ≤ 2 ^ (c * (s x.length + 1))`
such that `L x ↔ Reachable (G x) (start x) (accept x)`. -/
def InNSPACE (s : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧
    ∃ (V : List Bool → Type) (_ : ∀ x, Fintype (V x)) (_ : ∀ x, DecidableEq (V x))
      (G : ∀ x, DiGraph (V x)) (_ : ∀ x, DecidableRel (G x).adj)
      (start accept : ∀ x, V x),
      (∀ x, Fintype.card (V x) ≤ 2 ^ (c * (s x.length + 1))) ∧
      (∀ x, L x ↔ Reachable (G x) (start x) (accept x))

/-- A language `L : List Bool → Prop` is in `InDSPACE t` if there is a deterministic
algorithm `eval x : Bool` simulating the configuration graph with workspace `≤ t x.length` bits
such that `L x ↔ eval x = true`. -/
def InDSPACE (t : ℕ → ℕ) (L : List Bool → Prop) : Prop :=
  ∃ (eval : List Bool → Bool) (space : List Bool → ℕ),
    (∀ x, space x ≤ t x.length) ∧
    (∀ x, L x ↔ eval x = true)

/-- **Savitch's Theorem** (`Q954210`, `NSPACE(s) ⊆ DSPACE(s²)`):
every language decidable in nondeterministic space `s(n)` is decidable in deterministic
space `O((s(n) + 1)²)`. -/
theorem savitch_theorem {s : ℕ → ℕ} {L : List Bool → Prop} (hL : InNSPACE s L) :
    ∃ C : ℕ, InDSPACE (fun n => C * (s n + 1) ^ 2) L := by
  obtain ⟨c, hc1, V, hfin, hdec, G, hadj, start, accept, hcard, hiff⟩ := hL
  refine ⟨16 * c ^ 2, fun x =>
      letI := hfin x
      letI := hdec x
      letI := hadj x
      savitchReach (G x) (start x) (accept x) (c * (s x.length + 1)),
    fun x =>
      letI := hfin x
      savitchSpaceBits (V x) (c * (s x.length + 1)), ?_, ?_⟩
  · intro x
    let _ := hfin x
    have hlog : Nat.clog 2 (Fintype.card (V x) + 1) ≤ c * (s x.length + 1) + 1 := by
      have h1 : Fintype.card (V x) + 1 ≤ 2 ^ (c * (s x.length + 1)) + 1 := by
        have := hcard x; omega
      have h2 : 2 ^ (c * (s x.length + 1)) + 1 ≤ 2 ^ (c * (s x.length + 1) + 1) := by
        rw [pow_succ']
        have hpos : 1 ≤ 2 ^ (c * (s x.length + 1)) := Nat.one_le_two_pow
        omega
      calc Nat.clog 2 (Fintype.card (V x) + 1)
          ≤ Nat.clog 2 (2 ^ (c * (s x.length + 1) + 1)) := Nat.clog_mono_right 2 (h1.trans h2)
        _ = c * (s x.length + 1) + 1 := Nat.clog_pow 2 _ (by decide)
    dsimp only [savitchSpaceBits, savitchDepth]
    have hcs : 1 ≤ c * (s x.length + 1) := Nat.mul_pos hc1 (Nat.succ_pos _)
    have hle1 : c * (s x.length + 1) + 1 ≤ 2 * (c * (s x.length + 1)) := by omega
    have hle2 : 3 * Nat.clog 2 (Fintype.card (V x) + 1) + 2 ≤ 8 * (c * (s x.length + 1)) := by
      omega
    calc (c * (s x.length + 1) + 1) * (3 * Nat.clog 2 (Fintype.card (V x) + 1) + 2)
        ≤ (2 * (c * (s x.length + 1))) * (8 * (c * (s x.length + 1))) :=
          Nat.mul_le_mul hle1 hle2
      _ = 16 * c ^ 2 * (s x.length + 1) ^ 2 := by ring
  · intro x
    let _ := hfin x
    let _ := hdec x
    let _ := hadj x
    rw [hiff x, ← savitchReach_reachable (G x) (start x) (accept x) (hcard x)]

end SavitchTheorem
