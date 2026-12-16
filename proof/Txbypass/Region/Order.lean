import Txbypass.Region.Solve

/-!
# The order of the states, and what is monotone in it

`State.le` orders the states: `dead` is below every state, `opened` below
`closed`, and a state where `err` holds the begin's error on every path is
below one where it does not. `join` is the least state above two, and
`step`, `run`, `edge` and `inState` keep the order. The termination proof and
both directions of the exactness proof stand on these.
-/

namespace Txbypass.Region

/-- Every state. A fact of every state, or every two or three, is checked by
`decide` on this list. -/
def State.every : List State :=
  [.dead, .opened true, .opened false, .closed true true, .closed true false,
    .closed false true, .closed false false]

theorem State.mem_every (s : State) : s ∈ State.every := by
  rcases s with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ <;> decide

/-- `a` is below `b`. -/
def State.le : State → State → Prop
  | .dead, _ => True
  | .opened h, .opened h' => h' = true → h = true
  | .opened h, .closed h' _ => h' = true → h = true
  | .closed h c, .closed h' c' => (h' = true → h = true) ∧ (c' = true → c = true)
  | _, _ => False

instance (a b : State) : Decidable (a.le b) := by
  cases a <;> cases b <;> simp only [State.le] <;> infer_instance

/-- How high a state is: each step up the order adds one. -/
def State.height : State → Nat
  | .dead => 0
  | .opened h => 1 + (if h then 0 else 1)
  | .closed h c => 2 + (if h then 0 else 1) + (if c then 0 else 1)

theorem State.le_refl (a : State) : a.le a := by
  cases a <;> simp [State.le]

theorem State.le_trans {a b c : State} (h1 : a.le b) (h2 : b.le c) : a.le c :=
  (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every, ∀ c ∈ State.every, a.le b → b.le c → a.le c)
    a (State.mem_every a) b (State.mem_every b) c (State.mem_every c) h1 h2

theorem State.dead_le (a : State) : State.dead.le a := trivial

theorem State.height_le_four (a : State) : a.height ≤ 4 :=
  (by decide : ∀ a ∈ State.every, a.height ≤ 4) a (State.mem_every a)

theorem State.height_mono {a b : State} (h : a.le b) : a.height ≤ b.height :=
  (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every, a.le b → a.height ≤ b.height)
    a (State.mem_every a) b (State.mem_every b) h

theorem State.height_lt {a b : State} (h : a.le b) (hne : a ≠ b) : a.height < b.height :=
  (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every, a.le b → a ≠ b → a.height < b.height)
    a (State.mem_every a) b (State.mem_every b) h hne

theorem State.le_dead {a : State} (h : a.le .dead) : a = .dead := by
  cases a <;> simp_all [State.le]

theorem join_ge (a b : State) : a.le (Variant.real.join a b) ∧ b.le (Variant.real.join a b) :=
  (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every,
      a.le (Variant.real.join a b) ∧ b.le (Variant.real.join a b))
    a (State.mem_every a) b (State.mem_every b)

theorem join_le {a b x : State} (ha : a.le x) (hb : b.le x) : (Variant.real.join a b).le x :=
  (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every, ∀ x ∈ State.every,
      a.le x → b.le x → (Variant.real.join a b).le x)
    a (State.mem_every a) b (State.mem_every b) x (State.mem_every x) ha hb

theorem State.failed_mono {a b : State} (h : a.le b) : a.failed.le b.failed :=
  (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every, a.le b → a.failed.le b.failed)
    a (State.mem_every a) b (State.mem_every b) h

theorem step_mono (i : Instr) {a b : State} (h : a.le b) : (step i a).le (step i b) := by
  cases i <;>
  exact (by decide : ∀ a ∈ State.every, ∀ b ∈ State.every, a.le b → (step _ a).le (step _ b))
    a (State.mem_every a) b (State.mem_every b) h

theorem run_mono (is : List Instr) {a b : State} (h : a.le b) : (run is a).le (run is b) := by
  induction is generalizing a b with
  | nil => simpa [run] using h
  | cons i is ih => exact ih (step_mono i h)

/-- The edge from `p` keeps the order. -/
def edgeF (f : Bool) (s : State) : State := if f = true then s.failed else s

theorem edgeF_mono (f : Bool) {a b : State} (h : a.le b) : (edgeF f a).le (edgeF f b) := by
  cases f
  · simpa [edgeF] using h
  · simpa [edgeF] using State.failed_mono h

theorem Graph.edge_real (g : Graph) (e : Entry) (p b : Nat) :
    g.edge .real e p b = edgeF (g.failedEdge p b) (run (g.blk p).instrs (e p)) := by
  simp [Graph.edge, edgeF, State.failed]

/-- An entry below another, block by block. -/
def Entry.le (e e' : Entry) : Prop := ∀ c, (e c).le (e' c)

theorem Graph.edge_mono (g : Graph) {e e' : Entry} (h : Entry.le e e') (p b : Nat) :
    (g.edge .real e p b).le (g.edge .real e' p b) := by
  rw [g.edge_real, g.edge_real]
  exact edgeF_mono _ (run_mono _ (h p))

theorem join_mono {a a' b b' : State} (ha : a.le a') (hb : b.le b') :
    (Variant.real.join a b).le (Variant.real.join a' b') :=
  join_le (State.le_trans ha (join_ge a' b').1) (State.le_trans hb (join_ge a' b').2)

theorem foldl_join_mono (f f' : Nat → State) (h : ∀ p, (f p).le (f' p))
    (ps : List Nat) {a a' : State} (ha : a.le a') :
    (ps.foldl (fun acc p => Variant.real.join acc (f p)) a).le
      (ps.foldl (fun acc p => Variant.real.join acc (f' p)) a') := by
  induction ps generalizing a a' with
  | nil => simpa using ha
  | cons p ps ih => exact ih (join_mono ha (h p))

theorem foldl_join_ge (f : Nat → State) (ps : List Nat) (a : State) :
    a.le (ps.foldl (fun acc p => Variant.real.join acc (f p)) a) ∧
      ∀ p ∈ ps, (f p).le (ps.foldl (fun acc p => Variant.real.join acc (f p)) a) := by
  induction ps generalizing a with
  | nil => simp [State.le_refl]
  | cons q ps ih =>
    obtain ⟨h1, h2⟩ := ih (Variant.real.join a (f q))
    refine ⟨by simp only [List.foldl_cons]; exact State.le_trans (join_ge _ _).1 h1, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.foldl_cons]; exact State.le_trans (join_ge _ _).2 h1
    · exact h2 p hp

theorem foldl_join_le (f : Nat → State) (ps : List Nat) (a x : State)
    (ha : a.le x) (h : ∀ p ∈ ps, (f p).le x) :
    (ps.foldl (fun acc p => Variant.real.join acc (f p)) a).le x := by
  induction ps generalizing a with
  | nil => simpa using ha
  | cons q ps ih =>
    apply ih
    · exact join_le ha (h q (by simp))
    · intro p hp
      exact h p (by simp [hp])

theorem Graph.inState_mono (g : Graph) {e e' : Entry} (h : Entry.le e e') (b : Nat) :
    (g.inState .real e b).le (g.inState .real e' b) :=
  foldl_join_mono _ _ (fun p => g.edge_mono h p b) _ (State.le_refl _)

theorem Graph.edge_le_inState (g : Graph) (e : Entry) {p b : Nat}
    (hp : p ∈ (g.blk b).preds) :
    (g.edge .real e p b).le (g.inState .real e b) :=
  (foldl_join_ge (fun p => g.edge .real e p b) _ _).2 p hp

theorem Graph.inState_le (g : Graph) (e : Entry) (b : Nat) (x : State)
    (h : ∀ p ∈ (g.blk b).preds, (g.edge .real e p b).le x) :
    (g.inState .real e b).le x :=
  foldl_join_le _ _ _ _ (State.dead_le x) h

end Txbypass.Region
