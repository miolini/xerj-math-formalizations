module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Set.Basic

import Mathlib.Data.List.Count
import Mathlib.Tactic.Common

/-!
# The CAP Theorem (Brewer / Gilbert–Lynch)

This file formalizes the Gilbert–Lynch impossibility proof of the **CAP theorem** (`Q856032`)
for asynchronous distributed read/write register protocols: no distributed protocol can
simultaneously guarantee **Atomic Consistency (Linearizability)**, **Availability**, and
**Partition Tolerance** across a nontrivial partition of the network.

## Main definitions and results

* `CAPTheorem.Protocol`: an asynchronous message-passing protocol over `Node`
  implementing a read/write register with value type `Val`.
* `CAPTheorem.Step` / `CAPTheorem.runSteps`: execution traces of client requests and
  asynchronous message deliveries.
* `CAPTheorem.StepPartitioned`: partition-respecting execution steps where all messages
  between `G₁` and `G₂` are dropped/delayed.
* `CAPTheorem.IsAvailable`: every node in a partition component can complete any `read` or
  `write` request using only intra-component message deliveries.
* `CAPTheorem.IsLinearizable`: atomic consistency (every completed `read` with no preceding
  `write` returns the initial value `v₀`, and every completed `read` invoked strictly after a
  completed `write v` with no subsequent `write` returns `v`).
* `CAPTheorem.cap_theorem`: no protocol can simultaneously satisfy `IsLinearizable` and
  `IsAvailable` under a network partition `(G₁, G₂)` whenever `Val` has at least two
  distinct values `v₁ ≠ v₀`.
-/

@[expose] public section

namespace CAPTheorem

/-- Client operations on a shared read/write register. -/
inductive Op (Val : Type*) where
  | write (v : Val)
  | read
  deriving DecidableEq

/-- An asynchronous message-passing protocol over `Node` for a read/write register on `Val`. -/
structure Protocol (Node Val : Type*) where
  /-- Per-node local state type. -/
  State : Node → Type*
  /-- Message payload type. -/
  Msg : Type*
  /-- Initial local state of each node. -/
  init : ∀ i : Node, State i
  /-- Local state transition on receiving a client request `op` at node `i`. -/
  onReq : ∀ i : Node, State i → Op Val → State i × List (Node × Msg)
  /-- Local state transition on delivering a message from `src` to `dst`. -/
  onRecv : ∀ dst : Node, State dst → Node → Msg → State dst × List (Node × Msg)
  /-- Whether a `write v` request at node `i` has completed in state `s`. -/
  writeAck : ∀ i : Node, State i → Val → Bool
  /-- Value returned by a completed `read` at node `i` in state `s` (`none` if still pending). -/
  readResult : ∀ i : Node, State i → Option Val

/-- Network configuration: per-node local states and in-flight message multiset. -/
structure Config {Node Val : Type*} (P : Protocol Node Val) where
  state : ∀ i : Node, P.State i
  inFlight : List (Node × Node × P.Msg)

/-- Initial configuration of protocol `P`. -/
def initConfig {Node Val : Type*} (P : Protocol Node Val) : Config P where
  state := P.init
  inFlight := []

/-- An atomic execution step in the asynchronous network:
either a client invokes `op` at node `i`, or an in-flight message `(src, dst, m)` is delivered. -/
inductive Step (Node Val Msg : Type*) where
  | req (i : Node) (op : Op Val)
  | deliver (src dst : Node) (m : Msg)

/-- Apply one asynchronous step to a configuration. -/
def applyStep {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (c : Config P) : Step Node Val P.Msg → Config P
  | .req i op =>
    let (s', out) := P.onReq i (c.state i) op
    { state := fun j => if h : j = i then h ▸ s' else c.state j
      inFlight := c.inFlight ++ out.map (fun ⟨dst, m⟩ => (i, dst, m)) }
  | .deliver src dst m =>
    if (src, dst, m) ∈ c.inFlight then
      let (s', out) := P.onRecv dst (c.state dst) src m
      { state := fun j => if h : j = dst then h ▸ s' else c.state j
        inFlight := c.inFlight.erase (src, dst, m) ++ out.map (fun ⟨d, m'⟩ => (dst, d, m')) }
    else c

/-- Execute a finite list of steps starting from `c`. -/
def runSteps {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (c : Config P) : List (Step Node Val P.Msg) → Config P
  | [] => c
  | st :: rest => runSteps P (applyStep P c st) rest

lemma runSteps_append {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (c : Config P) (s₁ s₂ : List (Step Node Val P.Msg)) :
    runSteps P c (s₁ ++ s₂) = runSteps P (runSteps P c s₁) s₂ := by
  induction s₁ generalizing c with
  | nil => rfl
  | cons st rest ih => simp [runSteps, ih]

/-- A step is **partition-respecting** for `(G₁, G₂)` if it does not deliver any message
between `G₁` and `G₂`. -/
def StepPartitioned {Node Val Msg : Type*} (G₁ G₂ : Set Node) :
    Step Node Val Msg → Prop
  | .req _ _ => True
  | .deliver src dst _ => (src ∈ G₁ → dst ∉ G₂) ∧ (src ∈ G₂ → dst ∉ G₁)

/-- A step acts **purely inside `G`** (client request in `G`, or message delivery with both
endpoints in `G`). -/
def StepIn {Node Val Msg : Type*} (G : Set Node) : Step Node Val Msg → Prop
  | .req i _ => i ∈ G
  | .deliver src dst _ => src ∈ G ∧ dst ∈ G

private lemma false_of_disjoint {α : Type*} {A B : Set α} (h : Disjoint A B) {x : α}
    (hA : x ∈ A) (hB : x ∈ B) : False :=
  h (x := {x}) (fun _ hy => by cases hy; exact hA) (fun _ hy => by cases hy; exact hB) rfl

lemma StepIn.partitioned_left {Node Val Msg : Type*} {G₁ G₂ : Set Node}
    (hdisj : Disjoint G₁ G₂) {st : Step Node Val Msg} (hst : StepIn G₁ st) :
    StepPartitioned G₁ G₂ st := by
  cases st with
  | req _ _ => trivial
  | deliver src dst _ =>
    exact ⟨fun _ h2 => false_of_disjoint hdisj hst.2 h2,
      fun h2 _ => false_of_disjoint hdisj hst.1 h2⟩

lemma StepIn.partitioned_right {Node Val Msg : Type*} {G₁ G₂ : Set Node}
    (hdisj : Disjoint G₁ G₂) {st : Step Node Val Msg} (hst : StepIn G₂ st) :
    StepPartitioned G₁ G₂ st := by
  cases st with
  | req _ _ => trivial
  | deliver src dst _ =>
    exact ⟨fun h1 _ => false_of_disjoint hdisj h1 hst.1,
      fun _ h1 => false_of_disjoint hdisj h1 hst.2⟩

/-- A step is a **message delivery purely inside `G`**. -/
def DeliverIn {Node Val Msg : Type*} (G : Set Node) : Step Node Val Msg → Prop
  | .req _ _ => False
  | .deliver src dst _ => src ∈ G ∧ dst ∈ G

lemma DeliverIn.stepIn {Node Val Msg : Type*} {G : Set Node} {st : Step Node Val Msg}
    (h : DeliverIn G st) : StepIn G st := by
  cases st with
  | req _ _ => exact False.elim h
  | deliver _ _ _ => exact h

lemma DeliverIn.ne_req {Node Val Msg : Type*} {G : Set Node} {st : Step Node Val Msg}
    (h : DeliverIn G st) (i : Node) (op : Op Val) : st ≠ Step.req i op := by
  cases st with
  | req _ _ => exact False.elim h
  | deliver _ _ _ => intro h'; cases h'

lemma DeliverIn.partitioned_left {Node Val Msg : Type*} {G₁ G₂ : Set Node}
    (hdisj : Disjoint G₁ G₂) {st : Step Node Val Msg} (hst : DeliverIn G₁ st) :
    StepPartitioned G₁ G₂ st :=
  StepIn.partitioned_left hdisj hst.stepIn

/-- **Availability** under a network partition `(G₁, G₂)`:
From any reachable partitioned configuration `runSteps P (initConfig P) tr`, any node `i ∈ G`
(`G ∈ {G₁, G₂}`) receiving any operation `op` can complete `op` via a finite schedule of
intra-component message deliveries inside `G`. -/
def IsAvailable {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (G₁ G₂ : Set Node) : Prop :=
  ∀ (G : Set Node), (G = G₁ ∨ G = G₂) →
    ∀ (tr : List (Step Node Val P.Msg)),
      (∀ st ∈ tr, StepPartitioned G₁ G₂ st) →
      ∀ (i : Node) (_ : i ∈ G) (op : Op Val),
        ∃ (sched : List (Step Node Val P.Msg)),
          (∀ st ∈ sched, DeliverIn G st) ∧
          let c' := runSteps P (applyStep P (runSteps P (initConfig P) tr) (.req i op)) sched
          match op with
          | .write v => P.writeAck i (c'.state i) v = true
          | .read => (P.readResult i (c'.state i)).isSome

/-- **Atomic Consistency (Linearizability)** with initial register value `v₀`:
1. In any execution trace containing no `write` requests, any completed `read` returns `v₀`.
2. If a `write v` request is invoked at `n₁` and completes (`writeAck = true`), and then a
   subsequent execution trace `tr₂` containing no `write` requests runs, any completed `read`
   at `n₂` must return `v`. -/
def IsLinearizable {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (v₀ : Val) : Prop :=
  (∀ (tr : List (Step Node Val P.Msg)),
    (∀ i v, Step.req i (Op.write v) ∉ tr) →
    ∀ (i : Node) (r : Val),
      P.readResult i ((runSteps P (initConfig P) tr).state i) = some r →
      r = v₀) ∧
  (∀ (tr₁ tr₂ : List (Step Node Val P.Msg)) (n₁ n₂ : Node) (v : Val),
    (∀ i w, Step.req i (Op.write w) ∉ tr₁) →
    (∀ i w, Step.req i (Op.write w) ∉ tr₂) →
    P.writeAck n₁ ((runSteps P (initConfig P) (Step.req n₁ (.write v) :: tr₁)).state n₁) v = true →
    ∀ (r : Val),
      P.readResult n₂ ((runSteps P (initConfig P)
        ((Step.req n₁ (.write v) :: tr₁) ++ tr₂)).state n₂) = some r →
      r = v)

/-- Indistinguishability step lemma: if `c₁` and `c₂` agree on all local states in `G` and on
the multiplicities of all in-flight messages with both endpoints in `G`, then applying any
`StepIn G` step preserves this agreement. -/
private lemma applyStep_in_congr {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (G : Set Node) (c₁ c₂ : Config P)
    (hstate : ∀ j ∈ G, c₁.state j = c₂.state j)
    (hmsg : ∀ src dst m, src ∈ G → dst ∈ G →
      c₁.inFlight.count (src, dst, m) = c₂.inFlight.count (src, dst, m))
    (st : Step Node Val P.Msg) (hst : StepIn G st) :
    (∀ j ∈ G, (applyStep P c₁ st).state j = (applyStep P c₂ st).state j) ∧
    (∀ src dst m, src ∈ G → dst ∈ G →
      (applyStep P c₁ st).inFlight.count (src, dst, m) =
        (applyStep P c₂ st).inFlight.count (src, dst, m)) := by
  cases st with
  | req i op =>
    have hi : i ∈ G := hst
    have hsi : c₁.state i = c₂.state i := hstate i hi
    simp only [applyStep]
    constructor
    · intro j hj
      by_cases hji : j = i
      · subst hji; simp [hsi]
      · simp [hji, hstate j hj]
    · intro src dst m hsrc hdst
      simp only [List.count_append, hmsg src dst m hsrc hdst, hsi]
  | deliver src₀ dst₀ m₀ =>
    rcases hst with ⟨hsrc₀, hdst₀⟩
    have hcnt : c₁.inFlight.count (src₀, dst₀, m₀) = c₂.inFlight.count (src₀, dst₀, m₀) :=
      hmsg src₀ dst₀ m₀ hsrc₀ hdst₀
    have hmem : (src₀, dst₀, m₀) ∈ c₁.inFlight ↔ (src₀, dst₀, m₀) ∈ c₂.inFlight := by
      simp only [← List.count_pos_iff, hcnt]
    have hsd : c₁.state dst₀ = c₂.state dst₀ := hstate dst₀ hdst₀
    simp only [applyStep]
    by_cases h1 : (src₀, dst₀, m₀) ∈ c₁.inFlight
    · have h2 : (src₀, dst₀, m₀) ∈ c₂.inFlight := hmem.mp h1
      simp only [h1, h2, ↓reduceIte]
      constructor
      · intro j hj
        by_cases hjd : j = dst₀
        · subst hjd; simp [hsd]
        · simp [hjd, hstate j hj]
      · intro src dst m hsrc hdst
        simp only [List.count_append, hsd]
        rw [List.count_erase, List.count_erase, hmsg src dst m hsrc hdst]
    · have h2 : (src₀, dst₀, m₀) ∉ c₂.inFlight := fun h => h1 (hmem.mpr h)
      simp only [h1, h2, ↓reduceIte]
      exact ⟨hstate, hmsg⟩

private lemma runSteps_in_congr {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] (G : Set Node) (c₁ c₂ : Config P)
    (hstate : ∀ j ∈ G, c₁.state j = c₂.state j)
    (hmsg : ∀ src dst m, src ∈ G → dst ∈ G →
      c₁.inFlight.count (src, dst, m) = c₂.inFlight.count (src, dst, m))
    (sched : List (Step Node Val P.Msg)) (hsched : ∀ st ∈ sched, StepIn G st) :
    ∀ j ∈ G, (runSteps P c₁ sched).state j = (runSteps P c₂ sched).state j := by
  induction sched generalizing c₁ c₂ with
  | nil => exact hstate
  | cons st rest ih =>
    have hst : StepIn G st := hsched st (by simp)
    have hrest : ∀ s ∈ rest, StepIn G s := fun s hs => hsched s (by simp [hs])
    obtain ⟨hs', hm'⟩ := applyStep_in_congr P G c₁ c₂ hstate hmsg st hst
    exact ih _ _ hs' hm' hrest

/-- Running steps inside `G₁` does not change local states or intra-`G₂` in-flight messages
for `G₂` disjoint from `G₁`. -/
private lemma runSteps_in_disjoint_preserves {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg] {G₁ G₂ : Set Node} (hdisj : Disjoint G₁ G₂)
    (c : Config P) (sched : List (Step Node Val P.Msg)) (hsched : ∀ st ∈ sched, StepIn G₁ st) :
    (∀ j ∈ G₂, (runSteps P c sched).state j = c.state j) ∧
    (∀ src dst m, src ∈ G₂ → dst ∈ G₂ →
      (runSteps P c sched).inFlight.count (src, dst, m) = c.inFlight.count (src, dst, m)) := by
  induction sched generalizing c with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | cons st rest ih =>
    have hst : StepIn G₁ st := hsched st (by simp)
    have hrest : ∀ s ∈ rest, StepIn G₁ s := fun s hs => hsched s (by simp [hs])
    have hone : (∀ j ∈ G₂, (applyStep P c st).state j = c.state j) ∧
        (∀ src dst m, src ∈ G₂ → dst ∈ G₂ →
          (applyStep P c st).inFlight.count (src, dst, m) = c.inFlight.count (src, dst, m)) := by
      cases st with
      | req i op =>
        have hi : i ∈ G₁ := hst
        have hni : i ∉ G₂ := fun h2 => false_of_disjoint hdisj hi h2
        simp only [applyStep]
        constructor
        · intro j hj
          have hji : j ≠ i := fun h => hni (h ▸ hj)
          simp [hji]
        · intro src dst m hsrc hdst
          rw [List.count_append]
          have hzero : (List.map (fun x => (i, x.1, x.2)) (P.onReq i (c.state i) op).2).count
              (src, dst, m) = 0 := by
            rw [List.count_eq_zero]
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨_, _, heq⟩ := hmem
            have : i = src := congrArg Prod.fst heq
            exact hni (this ▸ hsrc)
          rw [hzero, Nat.add_zero]
      | deliver src₀ dst₀ m₀ =>
        rcases hst with ⟨hsrc₀, hdst₀⟩
        have hndst₀ : dst₀ ∉ G₂ := fun h2 => false_of_disjoint hdisj hdst₀ h2
        simp only [applyStep]
        by_cases hmem : (src₀, dst₀, m₀) ∈ c.inFlight
        · simp only [hmem, ↓reduceIte]
          constructor
          · intro j hj
            have hjd : j ≠ dst₀ := fun h => hndst₀ (h ▸ hj)
            simp [hjd]
          · intro src dst m hsrc hdst
            rw [List.count_append, List.count_erase]
            have hne : ¬ ((src₀, dst₀, m₀) == (src, dst, m)) := by
              simp only [beq_iff_eq, Prod.mk.injEq]
              rintro ⟨_, h2, _⟩
              exact hndst₀ (h2 ▸ hdst)
            have hzero : (List.map (fun x => (dst₀, x.1, x.2))
                (P.onRecv dst₀ (c.state dst₀) src₀ m₀).2).count (src, dst, m) = 0 := by
              rw [List.count_eq_zero]
              intro hm
              rw [List.mem_map] at hm
              obtain ⟨_, _, heq⟩ := hm
              have : dst₀ = src := congrArg Prod.fst heq
              exact hndst₀ (this ▸ hsrc)
            simp [hne, hzero]
        · simp only [hmem, ↓reduceIte]
          exact ⟨fun _ _ => trivial, fun _ _ _ _ _ => trivial⟩
    obtain ⟨hs_rest, hm_rest⟩ := ih (applyStep P c st) hrest
    exact ⟨fun j hj => (hs_rest j hj).trans (hone.1 j hj),
      fun src dst m hsrc hdst => (hm_rest src dst m hsrc hdst).trans (hone.2 src dst m hsrc hdst)⟩

/-- **The CAP Theorem** (Brewer 2000; Gilbert–Lynch 2002; Xerj Math `Q856032`):
For any network with nonempty disjoint partition components `G₁, G₂` and any register value
type `Val` with at least two distinct values `v₁ ≠ v₀`, no asynchronous distributed
protocol `P` can simultaneously satisfy both **Atomic Consistency (Linearizability)** and
**Availability** under a network partition `(G₁, G₂)`. -/
theorem cap_theorem {Node Val : Type*} [DecidableEq Node]
    (P : Protocol Node Val) [DecidableEq P.Msg]
    {G₁ G₂ : Set Node} (hG₁ : G₁.Nonempty) (hG₂ : G₂.Nonempty) (hdisj : Disjoint G₁ G₂)
    {v₀ v₁ : Val} (hne : v₁ ≠ v₀) :
    ¬ (IsLinearizable P v₀ ∧ IsAvailable P G₁ G₂) := by
  rintro ⟨⟨hlin₀, hlin₁⟩, havail⟩
  obtain ⟨n₁, hn₁⟩ := hG₁
  obtain ⟨n₂, hn₂⟩ := hG₂
  -- Phase 1: Under partition, execute `write v₁` at `n₁ ∈ G₁` until it completes.
  obtain ⟨sched₁, hsched₁_deliv, hresp₁⟩ :=
    havail G₁ (Or.inl rfl) [] (fun _ h => by cases h) n₁ hn₁ (.write v₁)
  have hsched₁_in : ∀ st ∈ sched₁, StepIn G₁ st := fun st hst => (hsched₁_deliv st hst).stepIn
  have hsched₁_no_write : ∀ i w, Step.req i (Op.write w) ∉ sched₁ :=
    fun i w hmem => (hsched₁_deliv _ hmem).ne_req i (.write w) rfl
  let tr₁ : List (Step Node Val P.Msg) := Step.req n₁ (.write v₁) :: sched₁
  have htr₁_part : ∀ st ∈ tr₁, StepPartitioned G₁ G₂ st := by
    intro st hst
    rw [List.mem_cons] at hst; rcases hst with rfl | hmem
    · trivial
    · exact (hsched₁_deliv st hmem).partitioned_left hdisj
  -- Phase 2: In a fresh run with no writes, invoke `read` at `n₂ ∈ G₂` until it completes.
  obtain ⟨sched₂, hsched₂_deliv, hresp₂⟩ :=
    havail G₂ (Or.inr rfl) [] (fun _ h => by cases h) n₂ hn₂ .read
  have hsched₂_in : ∀ st ∈ sched₂, StepIn G₂ st := fun st hst => (hsched₂_deliv st hst).stepIn
  let tr₂ : List (Step Node Val P.Msg) := Step.req n₂ .read :: sched₂
  have htr₂_no_write : ∀ i w, Step.req i (Op.write w) ∉ tr₂ := by
    intro i w hmem
    rcases List.mem_cons.mp hmem with heq | hmem
    · cases heq
    · exact (hsched₂_deliv _ hmem).ne_req i (.write w) rfl
  -- By linearizability on `tr₂` (which has no writes), `n₂` must read `v₀`.
  obtain ⟨r₂, hr₂⟩ := Option.isSome_iff_exists.mp hresp₂
  have hr₂_eq : r₂ = v₀ := hlin₀ tr₂ htr₂_no_write n₂ r₂ hr₂
  -- Phase 3: Now run `tr₁ ++ tr₂`. Since `tr₁` only acts inside `G₁` (disjoint from `G₂`),
  -- `G₂` cannot distinguish `runSteps P (initConfig P) tr₁` from `initConfig P`!
  have htr₁_in : ∀ st ∈ tr₁, StepIn G₁ st := by
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hmem
    · exact hn₁
    · exact hsched₁_in st hmem
  have hpres := runSteps_in_disjoint_preserves P hdisj (initConfig P) tr₁ htr₁_in
  have htr₂_in : ∀ st ∈ tr₂, StepIn G₂ st := by
    intro st hst
    rcases List.mem_cons.mp hst with rfl | hmem
    · exact hn₂
    · exact hsched₂_in st hmem
  have hcongr := runSteps_in_congr P G₂
    (runSteps P (initConfig P) tr₁) (initConfig P) hpres.1 hpres.2 tr₂ htr₂_in n₂ hn₂
  -- Thus `n₂` reads the exact same value `r₂ = v₀` at the end of `tr₁ ++ tr₂`!
  have hr₂_comb : P.readResult n₂ ((runSteps P (initConfig P) (tr₁ ++ tr₂)).state n₂) = some r₂ := by
    rw [runSteps_append, hcongr]
    exact hr₂
  -- Yet `tr₁` completed `write v₁` before `tr₂` began, so linearizability requires `r₂ = v₁`!
  have hr₂_v₁ : r₂ = v₁ :=
    hlin₁ sched₁ tr₂ n₁ n₂ v₁ hsched₁_no_write htr₂_no_write hresp₁ r₂ hr₂_comb
  exact hne (hr₂_v₁.symm.trans hr₂_eq)

end CAPTheorem

end
