import Txbypass.Region.Solve

/-!
# The order of the states, and what is monotone in it

`State.rank` orders the states. `join` is the larger of two, and `step`,
`run`, `edge` and `inState` keep the order. The termination proof and both
directions of the exactness proof stand on these.
-/

namespace Txbypass.Region

theorem State.rank_inj {a b : State} (h : a.rank = b.rank) : a = b := by
  cases a <;> cases b <;> simp_all [State.rank]

theorem State.rank_le_two (a : State) : a.rank ≤ 2 := by
  cases a <;> simp [State.rank]

theorem join_rank (a b : State) :
    (Variant.real.join a b).rank = max a.rank b.rank := by
  cases a <;> cases b <;> simp [Variant.join, State.rank]

theorem step_mono (i : Instr) {a b : State} (h : a.rank ≤ b.rank) :
    (step i a).rank ≤ (step i b).rank := by
  cases i <;> cases a <;> cases b <;> simp_all [step, State.rank]

theorem run_mono (is : List Instr) {a b : State} (h : a.rank ≤ b.rank) :
    (run is a).rank ≤ (run is b).rank := by
  induction is generalizing a b with
  | nil => simpa [run] using h
  | cons i is ih => exact ih (step_mono i h)

/-- The edge from `p` keeps the order. -/
def edgeF (f : Bool) (s : State) : State :=
  if s = .opened ∧ f = true then .closed else s

theorem edgeF_mono (f : Bool) {a b : State} (h : a.rank ≤ b.rank) :
    (edgeF f a).rank ≤ (edgeF f b).rank := by
  cases f <;> cases a <;> cases b <;> simp_all [edgeF, State.rank]

theorem Graph.edge_real (g : Graph) (e : Entry) (p b : Nat) :
    g.edge .real e p b = edgeF (g.failedEdge p b) (run (g.blk p).instrs (e p)) := by
  simp [Graph.edge, edgeF]

/-- An entry below another, block by block. -/
def Entry.le (e e' : Entry) : Prop := ∀ c, (e c).rank ≤ (e' c).rank

theorem Graph.edge_mono (g : Graph) {e e' : Entry} (h : Entry.le e e') (p b : Nat) :
    (g.edge .real e p b).rank ≤ (g.edge .real e' p b).rank := by
  rw [g.edge_real, g.edge_real]
  exact edgeF_mono _ (run_mono _ (h p))

theorem foldl_join_mono (f f' : Nat → State) (h : ∀ p, (f p).rank ≤ (f' p).rank)
    (ps : List Nat) {a a' : State} (ha : a.rank ≤ a'.rank) :
    (ps.foldl (fun acc p => Variant.real.join acc (f p)) a).rank ≤
      (ps.foldl (fun acc p => Variant.real.join acc (f' p)) a').rank := by
  induction ps generalizing a a' with
  | nil => simpa using ha
  | cons p ps ih =>
    apply ih
    rw [join_rank, join_rank]
    have := h p
    omega

theorem foldl_join_ge (f : Nat → State) (ps : List Nat) (a : State) :
    a.rank ≤ (ps.foldl (fun acc p => Variant.real.join acc (f p)) a).rank ∧
      ∀ p ∈ ps, (f p).rank ≤ (ps.foldl (fun acc p => Variant.real.join acc (f p)) a).rank := by
  induction ps generalizing a with
  | nil => simp
  | cons q ps ih =>
    obtain ⟨h1, h2⟩ := ih (Variant.real.join a (f q))
    rw [join_rank] at h1
    refine ⟨by simp only [List.foldl_cons]; omega, ?_⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp only [List.foldl_cons]; omega
    · exact h2 p hp

theorem foldl_join_le (f : Nat → State) (ps : List Nat) (a x : State)
    (ha : a.rank ≤ x.rank) (h : ∀ p ∈ ps, (f p).rank ≤ x.rank) :
    (ps.foldl (fun acc p => Variant.real.join acc (f p)) a).rank ≤ x.rank := by
  induction ps generalizing a with
  | nil => simpa using ha
  | cons q ps ih =>
    apply ih
    · rw [join_rank]
      have := h q (by simp)
      omega
    · intro p hp
      exact h p (by simp [hp])

theorem Graph.inState_mono (g : Graph) {e e' : Entry} (h : Entry.le e e') (b : Nat) :
    (g.inState .real e b).rank ≤ (g.inState .real e' b).rank :=
  foldl_join_mono _ _ (fun p => g.edge_mono h p b) _ (Nat.le_refl _)

theorem Graph.edge_le_inState (g : Graph) (e : Entry) {p b : Nat}
    (hp : p ∈ (g.blk b).preds) :
    (g.edge .real e p b).rank ≤ (g.inState .real e b).rank :=
  (foldl_join_ge (fun p => g.edge .real e p b) _ _).2 p hp

theorem Graph.inState_le (g : Graph) (e : Entry) (b : Nat) (x : State)
    (h : ∀ p ∈ (g.blk b).preds, (g.edge .real e p b).rank ≤ x.rank) :
    (g.inState .real e b).rank ≤ x.rank :=
  foldl_join_le _ _ _ _ (by simp [State.rank]) h

end Txbypass.Region
