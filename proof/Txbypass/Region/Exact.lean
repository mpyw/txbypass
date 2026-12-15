import Txbypass.Region.Ends
import Txbypass.Region.Wf

/-!
# `solve` gives the state on every path from the entry

`Graph.inside_iff`: the transaction is open before an instruction, as
`solve` says it, exactly when some path from the entry reaches the
instruction, and on every such path it is open (`Opens`). `Graph.closed_iff`:
`solve` says closed exactly when some path reaches it where it is not open.

The proof has two halves, each by induction on the length of a path. A path
ends in a state at most the entry `solve` gives its block (`walk_le`), since
the entries are a fixpoint. And `solve`'s entries are at most `mop`, the join
over every path, since `mop` is a fixpoint from above (`mop_postfix`) and the
passes start below it.
-/

namespace Txbypass.Region

/-- What `solve` gives, with what the proofs need of it. -/
theorem Graph.solve_spec (g : Graph) (start : State) :
    ∃ e k, g.solve .real start = some (e, k) ∧
      (∀ b ∈ g.rest, g.inState .real e b = e b) ∧ e 0 = start ∧
      (∀ x : Entry, (∀ b ∈ g.rest, (g.inState .real x b).rank ≤ (x b).rank) →
          (start.rank ≤ (x 0).rank) → Entry.le e x) := by
  obtain ⟨e, k, h, _, _, hfix, hout, hbelow⟩ := g.loop_props g.bound (init .real start)
    (g.init_inv start) (by rw [init_measure]; simp [bound])
  have h0 : (0 : Nat) ∉ g.rest := fun h => by have := mem_rest.1 h; omega
  refine ⟨e, k, h, hfix, by rw [hout 0 h0]; simp [init], fun x hx h0x => hbelow x hx ?_⟩
  intro c
  by_cases hc : c = 0
  · subst hc; simpa [init] using h0x
  · simp [init, hc, State.rank]

/-- The state at the end of a walk, from the state at its last block's entry. -/
theorem Graph.evalT_next (g : Graph) (s : State) (t : List Ev) (p q : Nat) :
    evalT s (t ++ (g.blk p).instrs.map .ins ++ [.edge (g.failedEdge p q)]) =
      edgeF (g.failedEdge p q) (run (g.blk p).instrs (evalT s t)) := by
  rw [evalT_append, evalT_append, evalT_ins]
  rfl

/-- Soundness at the entry of a block: a walk ends in a state at most the
entry `solve` gives. -/
theorem Graph.walk_le {g : Graph} (hwf : g.wf = true) {e : Entry}
    (hfix : ∀ b ∈ g.rest, g.inState .real e b = e b) (start : State) (h0 : e 0 = start)
    {b : Nat} {t : List Ev} (hw : Walk g b t) : (evalT start t).rank ≤ (e b).rank := by
  induction hw with
  | entry => simp [evalT, h0]
  | @next p q t _ hq _ ih =>
    obtain ⟨hqn, hpq⟩ := wf_succ hwf hq
    have hq0 : q ≠ 0 := by
      intro h; subst h
      rw [wf_entry hwf] at hpq
      simp at hpq
    rw [evalT_next, ← hfix q (mem_rest.2 ⟨by omega, hqn⟩)]
    refine Nat.le_trans ?_ (g.edge_le_inState e hpq)
    rw [g.edge_real]
    exact edgeF_mono _ (run_mono _ ih)

open Classical in
/-- The join of the states of every walk to the entry of `b`. -/
noncomputable def Graph.mop (g : Graph) (start : State) (b : Nat) : State :=
  if ∃ t, Walk g b t ∧ evalT start t = .closed then .closed
  else if ∃ t, Walk g b t ∧ evalT start t = .opened then .opened
  else .dead

theorem Graph.mop_ge (g : Graph) (start : State) {b : Nat} {t : List Ev} (hw : Walk g b t) :
    (evalT start t).rank ≤ (g.mop start b).rank := by
  unfold mop
  cases h : evalT start t with
  | dead => simp [State.rank]
  | opened =>
    have : ∃ t, Walk g b t ∧ evalT start t = .opened := ⟨t, hw, h⟩
    split <;> simp_all [State.rank]
  | closed =>
    have : ∃ t, Walk g b t ∧ evalT start t = .closed := ⟨t, hw, h⟩
    simp [this, State.rank]

theorem Graph.mop_attained (g : Graph) (start : State) {b : Nat} (h : ∃ t, Walk g b t) :
    ∃ t, Walk g b t ∧ evalT start t = g.mop start b := by
  unfold mop
  split
  · rename_i hc; exact hc
  · split
    · rename_i ho; exact ho
    · rename_i hc ho
      obtain ⟨t, ht⟩ := h
      refine ⟨t, ht, ?_⟩
      cases hv : evalT start t with
      | dead => rfl
      | opened => exact absurd ⟨t, ht, hv⟩ ho
      | closed => exact absurd ⟨t, ht, hv⟩ hc

theorem Graph.mop_dead (g : Graph) (start : State) {b : Nat} (h : ¬ ∃ t, Walk g b t) :
    g.mop start b = .dead := by
  unfold mop
  have h1 : ¬ ∃ t, Walk g b t ∧ evalT start t = .closed := fun ⟨t, ht, _⟩ => h ⟨t, ht⟩
  have h2 : ¬ ∃ t, Walk g b t ∧ evalT start t = .opened := fun ⟨t, ht, _⟩ => h ⟨t, ht⟩
  simp [h1, h2]

/-- `mop` is a fixpoint from above: the join of its own edges into a block is
at most its entry. -/
theorem Graph.mop_postfix {g : Graph} (hwf : g.wf = true) (start : State) :
    ∀ b ∈ g.rest, (g.inState .real (g.mop start) b).rank ≤ (g.mop start b).rank := by
  intro b _
  apply g.inState_le
  intro p hp
  have hb := wf_pred hwf hp
  have hx := wf_no_exit hwf hb
  rw [g.edge_real]
  by_cases hw : ∃ t, Walk g p t
  · obtain ⟨t, ht, hv⟩ := g.mop_attained start hw
    rw [← hv, ← evalT_next]
    exact g.mop_ge start (Walk.next ht hb hx)
  · rw [g.mop_dead start hw]
    have hnb : Instr.begin ∉ (g.blk p).instrs := fun h => hw (wf_begin hwf h)
    rw [run_dead hnb]
    cases g.failedEdge p b <;> simp [edgeF, State.rank]

/-- The state `solve` gives before an instruction is at most `mop`'s, and at
least that of every path to it. -/
theorem Graph.at_bounds {g : Graph} (hwf : g.wf = true) (start : State) (b i : Nat) :
    (∀ t, Walk g b t →
      (run ((g.blk b).instrs.take i) (evalT start t)).rank ≤ (g.stateAt .real start b i).rank) ∧
    (g.stateAt .real start b i).rank ≤
      (run ((g.blk b).instrs.take i) (g.mop start b)).rank := by
  obtain ⟨e, k, hs, hfix, h0, hbelow⟩ := g.solve_spec start
  have hat : g.stateAt .real start b i = run ((g.blk b).instrs.take i) (e b) := by
    simp [stateAt, hs]
  rw [hat]
  refine ⟨fun t ht => run_mono _ (walk_le hwf hfix start h0 ht), run_mono _ ?_⟩
  refine hbelow _ (mop_postfix hwf start) ?_ b
  have := g.mop_ge start (b := 0) .entry
  simpa [evalT] using this

theorem Graph.reaches_eval {g : Graph} {b i : Nat} {t₀ : List Ev} (s : State) :
    evalT s (t₀ ++ ((g.blk b).instrs.take i).map .ins) =
      run ((g.blk b).instrs.take i) (evalT s t₀) := by
  rw [evalT_append, evalT_ins]

/-- Without a walk to `b`, `solve` gives `dead` at each instruction of `b`. -/
theorem Graph.at_unreached {g : Graph} (hwf : g.wf = true) (start : State) {b i : Nat}
    (h : ¬ ∃ t, Walk g b t) : g.stateAt .real start b i = .dead := by
  have hle := (at_bounds hwf start b i).2
  rw [g.mop_dead start h] at hle
  have hnb : Instr.begin ∉ (g.blk b).instrs.take i :=
    fun hm => h (wf_begin hwf (List.mem_of_mem_take hm))
  rw [run_dead hnb] at hle
  apply State.rank_inj
  simp only [State.rank] at hle ⊢
  omega

/-- `region` says the transaction is open before instruction `i` of block `b`
exactly when some path from the entry reaches it, and the transaction is open
on every such path. `start` is the state at the entry: `closed` for the
begin's function, `opened` for the body of a range over a function. -/
theorem Graph.inside_iff {g : Graph} (hwf : g.wf = true) {start : State} (hs : start ≠ .dead)
    {b i : Nat} (hi : i < (g.blk b).instrs.length) :
    g.stateAt .real start b i = .opened ↔
      (∃ t, g.Reaches b i t) ∧ ∀ t, g.Reaches b i t → Opens start t := by
  obtain ⟨hlow, hup⟩ := at_bounds hwf start b i
  constructor
  · intro hat
    have hw : ∃ t, Walk g b t := by
      refine Classical.byContradiction fun hw => ?_
      rw [at_unreached hwf start hw] at hat
      cases hat
    obtain ⟨t₀, ht₀⟩ := hw
    refine ⟨⟨_, hi, t₀, ht₀, rfl⟩, ?_⟩
    rintro t ⟨_, t₁, ht₁, rfl⟩
    rw [← evalT_opened_iff hs]
    have h1 := hlow t₁ ht₁
    rw [hat, ← reaches_eval] at h1
    have h2 := evalT_ne_dead hs (t₁ ++ ((g.blk b).instrs.take i).map .ins)
    apply State.rank_inj
    revert h1 h2
    cases evalT start (t₁ ++ ((g.blk b).instrs.take i).map .ins) <;> simp [State.rank]
  · rintro ⟨⟨_, _, t₀, ht₀, _⟩, hall⟩
    obtain ⟨t₁, ht₁, hv⟩ := g.mop_attained start ⟨t₀, ht₀⟩
    have hop := (evalT_opened_iff hs _).2 (hall _ ⟨hi, t₁, ht₁, rfl⟩)
    rw [reaches_eval, hv] at hop
    rw [hop] at hup
    have h1 := hlow t₀ ht₀
    rw [← reaches_eval] at h1
    have h2 := evalT_ne_dead hs (t₀ ++ ((g.blk b).instrs.take i).map .ins)
    apply State.rank_inj
    revert h1 h2 hup
    cases evalT start (t₀ ++ ((g.blk b).instrs.take i).map .ins) <;>
      cases g.stateAt .real start b i <;> simp [State.rank]

/-- `region` says the transaction is closed before instruction `i` of block
`b` exactly when some path from the entry reaches it where the transaction is
not open. `endsIteration` reads this state at the returns of a body. -/
theorem Graph.closed_iff {g : Graph} (hwf : g.wf = true) {start : State} (hs : start ≠ .dead)
    {b i : Nat} (hi : i < (g.blk b).instrs.length) :
    g.stateAt .real start b i = .closed ↔ ∃ t, g.Reaches b i t ∧ ¬ Opens start t := by
  obtain ⟨hlow, hup⟩ := at_bounds hwf start b i
  constructor
  · intro hat
    have hw : ∃ t, Walk g b t := by
      refine Classical.byContradiction fun hw => ?_
      rw [at_unreached hwf start hw] at hat
      cases hat
    obtain ⟨t₁, ht₁, hv⟩ := g.mop_attained start hw
    refine ⟨_, ⟨hi, t₁, ht₁, rfl⟩, fun hop => ?_⟩
    rw [← evalT_opened_iff hs, reaches_eval, hv] at hop
    rw [hop, hat] at hup
    simp [State.rank] at hup
  · rintro ⟨t, ⟨_, t₀, ht₀, rfl⟩, hno⟩
    rw [← evalT_opened_iff hs] at hno
    have h1 := hlow t₀ ht₀
    rw [← reaches_eval] at h1
    have h2 := evalT_ne_dead hs (t₀ ++ ((g.blk b).instrs.take i).map .ins)
    apply State.rank_inj
    revert h1 h2 hno
    cases evalT start (t₀ ++ ((g.blk b).instrs.take i).map .ins) <;>
      cases g.stateAt .real start b i <;> simp [State.rank]

end Txbypass.Region
