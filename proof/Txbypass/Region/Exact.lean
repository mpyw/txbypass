import Txbypass.Region.Ends
import Txbypass.Region.Wf

/-!
# `solve` gives the state on every path from the entry

`Graph.inside_iff`: the transaction is open before an instruction, as
`solve` says it, exactly when some path from the entry that takes part
reaches the instruction, and on every such path it is open. A path takes
part when no check on it sees the begin's error set (`Takes`): the begin
failed there, or its error was seen `nil` before. `Graph.closed_iff`: `solve`
says closed exactly when some path that takes part reaches it where the
transaction is not open. `Graph.dead_iff`: `solve` says dead exactly when no
path that takes part reaches it.

The proof has two halves, each by induction on the length of a path. A path
ends in a state at most the entry `solve` gives its block (`walk_le`), since
the entries are a fixpoint. And `solve`'s entries are at most `mop`, the state
of the set of every run to the block (`absOf`), since `mop` is a fixpoint
from above (`mop_postfix`) and the passes start below it. A step of the rule
on the state of a set of runs is at most the state of the runs after the
step (`step_absOf`).
-/

namespace Txbypass.Region

/-- What `solve` gives, with what the proofs need of it. -/
theorem Graph.solve_spec (g : Graph) (start : State) :
    ∃ e k, g.solve .real start = some (e, k) ∧
      (∀ b ∈ g.rest, g.inState .real e b = e b) ∧ e 0 = start ∧
      (∀ x : Entry, (∀ b ∈ g.rest, (g.inState .real x b).le (x b)) →
          start.le (x 0) → Entry.le e x) := by
  obtain ⟨e, k, h, _, _, hfix, hout, hbelow⟩ := g.loop_props g.bound (init .real start)
    (g.init_inv start) (by rw [init_measure]; simp [bound])
  have h0 : (0 : Nat) ∉ g.rest := fun h => by have := mem_rest.1 h; omega
  refine ⟨e, k, h, hfix, by rw [hout 0 h0]; simp [init], fun x hx h0x => hbelow x hx ?_⟩
  intro c
  by_cases hc : c = 0
  · subst hc; simpa [init] using h0x
  · simp [init, hc, State.dead_le]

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
    {b : Nat} {t : List Ev} (hw : Walk g b t) : (evalT start t).le (e b) := by
  induction hw with
  | entry => simpa [evalT, h0] using State.le_refl start
  | @next p q t _ hq _ ih =>
    obtain ⟨hqn, hpq⟩ := wf_succ hwf hq
    have hq0 : q ≠ 0 := by
      intro h; subst h
      rw [wf_entry hwf] at hpq
      simp at hpq
    rw [evalT_next, ← hfix q (mem_rest.2 ⟨by omega, hqn⟩)]
    refine State.le_trans ?_ (g.edge_le_inState e hpq)
    rw [g.edge_real]
    exact edgeF_mono _ (run_mono _ ih)

/-! ### The state of a set of runs -/

open Classical in
/-- The state of the runs `P`: dead with none, closed with a closed one, open
otherwise; with whether `err` holds the begin's error on every run, and on
every closed one. -/
noncomputable def absOf (P : Run → Prop) : State :=
  if ∃ r, P r ∧ r.isOpen = false then
    .closed (decide (∀ r, P r → r.holds = true))
      (decide (∀ r, P r → r.isOpen = false → r.holds = true))
  else if ∃ r, P r then .opened (decide (∀ r, P r → r.holds = true))
  else .dead

/-- What `absOf` is, case by case. -/
theorem absOf_cases (P : Run → Prop) :
    (absOf P = .dead ∧ ∀ r, ¬ P r) ∨
    (∃ h, absOf P = .opened h ∧ (∃ r, P r) ∧ (∀ r, P r → r.isOpen = true) ∧
      (h = true ↔ ∀ r, P r → r.holds = true)) ∨
    (∃ h c, absOf P = .closed h c ∧ (∃ r, P r ∧ r.isOpen = false) ∧
      (h = true ↔ ∀ r, P r → r.holds = true) ∧
      (c = true ↔ ∀ r, P r → r.isOpen = false → r.holds = true)) := by
  unfold absOf
  split
  · rename_i hc
    exact .inr (.inr ⟨_, _, rfl, hc, by simp, by simp⟩)
  · rename_i hc
    split
    · rename_i he
      refine .inr (.inl ⟨_, rfl, he, fun r hr => ?_, by simp⟩)
      cases ho : r.isOpen
      · exact absurd ⟨r, hr, ho⟩ hc
      · rfl
    · rename_i he
      exact .inl ⟨rfl, fun r hr => he ⟨r, hr⟩⟩

theorem opened_le_absOf {P : Run → Prop} {h : Bool} (he : ∃ r, P r)
    (hh : (∀ r, P r → r.holds = true) → h = true) : (State.opened h).le (absOf P) := by
  rcases absOf_cases P with ⟨_, hn⟩ | ⟨h', ha, _, _, hiff⟩ | ⟨h', c', ha, _, hiff, _⟩
  · obtain ⟨r, hr⟩ := he; exact absurd hr (hn r)
  · rw [ha]; exact fun h1 => hh (hiff.1 h1)
  · rw [ha]; exact fun h1 => hh (hiff.1 h1)

theorem closed_le_absOf {P : Run → Prop} {h c : Bool} (he : ∃ r, P r ∧ r.isOpen = false)
    (hh : (∀ r, P r → r.holds = true) → h = true)
    (hc : (∀ r, P r → r.isOpen = false → r.holds = true) → c = true) :
    (State.closed h c).le (absOf P) := by
  rcases absOf_cases P with ⟨_, hn⟩ | ⟨h', ha, _, hall, _⟩ | ⟨h', c', ha, _, hiff, hciff⟩
  · obtain ⟨r, hr, _⟩ := he; exact absurd hr (hn r)
  · obtain ⟨r, hr, ho⟩ := he; rw [hall r hr] at ho; cases ho
  · rw [ha]; exact ⟨fun h1 => hh (hiff.1 h1), fun c1 => hc (hciff.1 c1)⟩

/-- A run of `P` is at most its state. -/
theorem of_le_absOf {P : Run → Prop} {r : Run} (hr : P r) : (State.of (some r)).le (absOf P) := by
  rcases r with ⟨_ | _, hold⟩
  · exact closed_le_absOf ⟨_, hr, rfl⟩ (fun h => h _ hr) (fun h => h _ hr rfl)
  · exact opened_le_absOf ⟨_, hr⟩ (fun h => h _ hr)

theorem absOf_mono {P Q : Run → Prop} (h : ∀ r, P r → Q r) : (absOf P).le (absOf Q) := by
  rcases absOf_cases P with ⟨ha, _⟩ | ⟨hp, ha, he, _, hiff⟩ | ⟨hp, c, ha, he, hiff, hciff⟩
  · rw [ha]; exact State.dead_le _
  · rw [ha]
    obtain ⟨r, hr⟩ := he
    exact opened_le_absOf ⟨r, h r hr⟩ (fun hq => hiff.2 fun r hr => hq r (h r hr))
  · rw [ha]
    obtain ⟨r, hr, ho⟩ := he
    exact closed_le_absOf ⟨r, h r hr, ho⟩ (fun hq => hiff.2 fun r hr => hq r (h r hr))
      (fun hq => hciff.2 fun r hr => hq r (h r hr))

theorem run_mono_evalT (u : List Ev) {a b : State} (h : a.le b) : (evalT a u).le (evalT b u) := by
  induction u generalizing a b with
  | nil => exact h
  | cons e u ih =>
    apply ih
    cases e with
    | ins i => exact step_mono i h
    | edge f => exact edgeF_mono f h

/-- The runs of `P`, after `u`. -/
def afterAll (P : Run → Prop) (u : List Ev) : Run → Prop :=
  fun r' => ∃ r, P r ∧ r.after u = some r'

/-- A step of the rule on the state of `P` is at most the state of the runs
of `P` after the step. -/
theorem step_absOf (P : Run → Prop) (e : Ev) :
    (e.step (absOf P)).le (absOf (afterAll P [e])) := by
  have hrun : ∀ r, r.after [e] = e.run r := by
    intro r; simp only [Run.after]; cases e.run r <;> rfl
  have mem : ∀ {r r'}, P r → e.run r = some r' → afterAll P [e] r' :=
    fun hr he => ⟨_, hr, by rw [hrun]; exact he⟩
  have back : ∀ {r'}, afterAll P [e] r' → ∃ r, P r ∧ e.run r = some r' :=
    fun ⟨r, hr, he⟩ => ⟨r, hr, by rw [← hrun]; exact he⟩
  rcases absOf_cases P with ⟨ha, _⟩ | ⟨h, ha, ⟨r₁, hr₁⟩, hall, hiff⟩ |
      ⟨h, c, ha, ⟨r₁, hr₁, hc₁⟩, hiff, hciff⟩
  · rw [ha, show e.step .dead = .dead from Ev.step_of e none]; exact State.dead_le _
  all_goals rw [ha]
  · -- open
    have notAll : h = false → ∃ r, P r ∧ r.holds = false := by
      intro hf
      refine Classical.byContradiction fun hn => ?_
      have : h = true := hiff.2 fun r hr => by
        cases hh : r.holds
        · exact absurd ⟨r, hr, hh⟩ hn
        · rfl
      rw [hf] at this; cases this
    have same : (∀ r, e.run r = some r) → (State.opened h).le (absOf (afterAll P [e])) := by
      intro hid; rw [← ha]; exact absOf_mono fun r hr => mem hr (hid r)
    have kill : (∀ r, r.holds = false → e.run r = some r) →
        (State.opened h).failed.le (absOf (afterAll P [e])) := by
      intro hk
      cases h
      · obtain ⟨r, hr, hh⟩ := notAll rfl
        exact opened_le_absOf ⟨_, mem hr (hk r hh)⟩ (fun hq => by simpa [hh] using hq _ (mem hr (hk r hh)))
      · exact State.dead_le _
    rcases e with ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _⟩
    · exact opened_le_absOf ⟨_, mem hr₁ rfl⟩ (fun _ => rfl)
    · refine closed_le_absOf ⟨_, mem hr₁ rfl, rfl⟩ (fun hq => hiff.2 fun r hr => ?_)
        (fun hq => hiff.2 fun r hr => ?_)
      · simpa using hq _ (mem hr rfl)
      · simpa using hq _ (mem hr rfl) rfl
    · refine opened_le_absOf ⟨_, mem hr₁ rfl⟩ (fun hq => ?_)
      simpa using hq _ (mem hr₁ rfl)
    · exact kill fun r hh => by simp [Ev.run, hh]
    · exact same fun _ => rfl
    · exact same fun _ => rfl
    · exact same fun _ => rfl
    · exact kill fun r hh => by simp [Ev.run, hh]
  · -- closed
    have notAll : h = false → ∃ r, P r ∧ r.holds = false := by
      intro hf
      refine Classical.byContradiction fun hn => ?_
      have : h = true := hiff.2 fun r hr => by
        cases hh : r.holds
        · exact absurd ⟨r, hr, hh⟩ hn
        · rfl
      rw [hf] at this; cases this
    have notClosed : c = false → ∃ r, P r ∧ r.isOpen = false ∧ r.holds = false := by
      intro hf
      refine Classical.byContradiction fun hn => ?_
      have : c = true := hciff.2 fun r hr ho => by
        cases hh : r.holds
        · exact absurd ⟨r, hr, ho, hh⟩ hn
        · rfl
      rw [hf] at this; cases this
    have same : (∀ r, e.run r = some r) → (State.closed h c).le (absOf (afterAll P [e])) := by
      intro hid; rw [← ha]; exact absOf_mono fun r hr => mem hr (hid r)
    have kill : (∀ r, r.holds = false → e.run r = some r) →
        (State.closed h c).failed.le (absOf (afterAll P [e])) := by
      intro hk
      cases h
      · cases c
        · obtain ⟨r, hr, ho, hh⟩ := notClosed rfl
          exact closed_le_absOf ⟨_, mem hr (hk r hh), ho⟩
            (fun hq => by simpa [hh] using hq _ (mem hr (hk r hh)))
            (fun hq => by simpa [hh] using hq _ (mem hr (hk r hh)) ho)
        · obtain ⟨r, hr, hh⟩ := notAll rfl
          exact opened_le_absOf ⟨_, mem hr (hk r hh)⟩
            (fun hq => by simpa [hh] using hq _ (mem hr (hk r hh)))
      · exact State.dead_le _
    rcases e with ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _⟩
    · exact opened_le_absOf ⟨_, mem hr₁ rfl⟩ (fun _ => rfl)
    · refine closed_le_absOf ⟨_, mem hr₁ rfl, rfl⟩ (fun hq => hiff.2 fun r hr => ?_)
        (fun hq => hiff.2 fun r hr => ?_)
      · simpa using hq _ (mem hr rfl)
      · simpa using hq _ (mem hr rfl) rfl
    · refine closed_le_absOf ⟨_, mem hr₁ rfl, by simpa [Ev.run] using hc₁⟩ (fun hq => ?_) (fun hq => ?_)
      · simpa using hq _ (mem hr₁ rfl)
      · simpa using hq _ (mem hr₁ rfl) (by simpa using hc₁)
    · exact kill fun r hh => by simp [Ev.run, hh]
    · exact same fun _ => rfl
    · exact same fun _ => rfl
    · exact same fun _ => rfl
    · exact kill fun r hh => by simp [Ev.run, hh]

theorem afterAll_nil (P : Run → Prop) : afterAll P [] = P := by
  funext r'; apply propext
  exact ⟨fun ⟨r, hr, he⟩ => by cases he; exact hr, fun hr => ⟨r', hr, rfl⟩⟩

theorem afterAll_cons (P : Run → Prop) (e : Ev) (u : List Ev) :
    ∀ r', afterAll (afterAll P [e]) u r' → afterAll P (e :: u) r' := by
  rintro r' ⟨r₁, ⟨r, hr, he⟩, hu⟩
  refine ⟨r, hr, ?_⟩
  simp only [Run.after] at he ⊢
  cases h : e.run r with
  | none => rw [h] at he; cases he
  | some r₂ => rw [h] at he; cases he; exact hu

/-- The steps of the rule along `u`, on the state of `P`, give at most the
state of the runs of `P` after `u`. -/
theorem evalT_absOf (P : Run → Prop) (u : List Ev) :
    (evalT (absOf P) u).le (absOf (afterAll P u)) := by
  induction u generalizing P with
  | nil => rw [afterAll_nil]; exact State.le_refl _
  | cons e u ih =>
    show (evalT (e.step (absOf P)) u).le _
    refine State.le_trans (run_mono_evalT u (step_absOf P e)) ?_
    exact State.le_trans (ih _) (absOf_mono (afterAll_cons P e u))

/-! ### Every path to a block -/

/-- The runs of the paths from the entry that take part and reach block `b`,
from `r₀`. -/
def Graph.RunsTo (g : Graph) (r₀ : Run) (b : Nat) : Run → Prop :=
  fun r => ∃ t, Walk g b t ∧ r₀.after t = some r

/-- The state of every path to the entry of `b`. -/
noncomputable def Graph.mop (g : Graph) (r₀ : Run) (b : Nat) : State := absOf (g.RunsTo r₀ b)

/-- `mop` is a fixpoint from above: the join of its own edges into a block is
at most its entry. -/
theorem Graph.mop_postfix {g : Graph} (hwf : g.wf = true) (r₀ : Run) :
    ∀ b ∈ g.rest, (g.inState .real (g.mop r₀) b).le (g.mop r₀ b) := by
  intro b _
  apply g.inState_le
  intro p hp
  have hb := wf_pred hwf hp
  have hx := wf_no_exit hwf hb
  have hev : ∀ x, edgeF (g.failedEdge p b) (run (g.blk p).instrs x) =
      evalT x ((g.blk p).instrs.map .ins ++ [.edge (g.failedEdge p b)]) := by
    intro x; rw [evalT_append, evalT_ins]; rfl
  rw [g.edge_real, hev]
  refine State.le_trans (evalT_absOf _ _) (absOf_mono ?_)
  rintro r' ⟨r, ⟨t, ht, hr⟩, hu⟩
  refine ⟨_, Walk.next ht hb hx, ?_⟩
  rw [Run.after_append, Run.after_append, hr]
  simpa [Run.after_append] using hu

/-- The runs of the paths that take part and reach instruction `i` of `b`. -/
def Graph.RunsAt (g : Graph) (r₀ : Run) (b i : Nat) : Run → Prop :=
  fun r => ∃ t, g.Reaches b i t ∧ r₀.after t = some r

/-- The state `solve` gives before an instruction is at least that of every
path to it, and at most that of the set of runs that reach it. -/
theorem Graph.at_bounds {g : Graph} (hwf : g.wf = true) (r₀ : Run) {b i : Nat}
    (hi : i < (g.blk b).instrs.length) :
    (∀ t, g.Reaches b i t → (State.of (r₀.after t)).le (g.stateAt .real (State.of (some r₀)) b i)) ∧
    (g.stateAt .real (State.of (some r₀)) b i).le (absOf (g.RunsAt r₀ b i)) := by
  obtain ⟨e, k, hs, hfix, h0, hbelow⟩ := g.solve_spec (State.of (some r₀))
  have hat : g.stateAt .real (State.of (some r₀)) b i = run ((g.blk b).instrs.take i) (e b) := by
    simp [stateAt, hs]
  rw [hat]
  refine ⟨fun t ⟨_, t₀, ht₀, ht⟩ => ?_, ?_⟩
  · rw [ht, ← evalT_of, evalT_append, evalT_ins]
    exact run_mono _ (walk_le hwf hfix _ h0 ht₀)
  · have hle := hbelow _ (mop_postfix hwf r₀) (of_le_absOf ⟨[], .entry, rfl⟩) b
    refine State.le_trans (run_mono _ hle) ?_
    rw [← evalT_ins]
    refine State.le_trans (evalT_absOf _ _) (absOf_mono ?_)
    rintro r' ⟨r, ⟨t, ht, hr⟩, hu⟩
    exact ⟨_, ⟨hi, t, ht, rfl⟩, by rw [Run.after_append, hr]; exact hu⟩

/-- `region` says the transaction is open before instruction `i` of block `b`
exactly when some path from the entry that takes part reaches it, and the
transaction is open on every such path. `r₀` is the run at the entry:
`Run.outside` for the begin's function, `Run.inside` for the body of a range
over a function. -/
theorem Graph.inside_iff {g : Graph} (hwf : g.wf = true) (r₀ : Run)
    {b i : Nat} (hi : i < (g.blk b).instrs.length) :
    (g.stateAt .real (State.of (some r₀)) b i).status = .opened ↔
      (∃ t, g.Reaches b i t ∧ Takes r₀ t) ∧ ∀ t, g.Reaches b i t → Takes r₀ t → Opens r₀ t := by
  obtain ⟨hlow, hup⟩ := at_bounds hwf r₀ hi
  constructor
  · intro hat
    refine ⟨?_, fun t ht hk => ?_⟩
    · rcases absOf_cases (g.RunsAt r₀ b i) with ⟨ha, _⟩ | ⟨_, _, ⟨r, t, ht, hr⟩, _⟩ |
          ⟨_, _, _, ⟨r, ⟨t, ht, hr⟩, _⟩, _⟩
      · rw [ha] at hup
        rw [State.le_dead hup] at hat; cases hat
      · exact ⟨t, ht, by simp [Takes, hr]⟩
      · exact ⟨t, ht, by simp [Takes, hr]⟩
    · have h1 := hlow t ht
      cases hr : r₀.after t with
      | none => simp [Takes, hr] at hk
      | some r =>
        refine ⟨r, hr, ?_⟩
        rw [hr] at h1
        revert h1 hat
        rcases r with ⟨_ | _, _⟩ <;> cases g.stateAt .real (State.of (some r₀)) b i <;>
          simp [State.of, State.le, State.status]
  · rintro ⟨⟨t, ht, hk⟩, hall⟩
    have hopen : ∀ r, g.RunsAt r₀ b i r → r.isOpen = true := by
      rintro r ⟨t, ht, hr⟩
      obtain ⟨r', hr', ho⟩ := hall t ht (by simp [Takes, hr])
      rw [hr] at hr'; cases hr'; exact ho
    cases hr : r₀.after t with
    | none => simp [Takes, hr] at hk
    | some r =>
      have h1 := hlow t ht
      rw [hr] at h1
      have ho := hopen r ⟨t, ht, hr⟩
      rcases absOf_cases (g.RunsAt r₀ b i) with ⟨_, hn⟩ | ⟨_, ha, _⟩ | ⟨_, _, _, ⟨r', hr', hc⟩, _⟩
      · exact absurd ⟨t, ht, hr⟩ (hn r)
      · rw [ha] at hup
        revert h1 hup
        rcases r with ⟨_ | _, _⟩ <;> cases g.stateAt .real (State.of (some r₀)) b i <;>
          simp_all [State.of, State.le, State.status]
      · rw [hopen r' hr'] at hc; cases hc

/-- `region` says the transaction is closed before instruction `i` of block
`b` exactly when some path from the entry that takes part reaches it where
the transaction is not open. `endsIteration` reads this state at the returns
of a body. -/
theorem Graph.closed_iff {g : Graph} (hwf : g.wf = true) (r₀ : Run)
    {b i : Nat} (hi : i < (g.blk b).instrs.length) :
    (g.stateAt .real (State.of (some r₀)) b i).status = .closed ↔
      ∃ t, g.Reaches b i t ∧ Takes r₀ t ∧ ¬ Opens r₀ t := by
  obtain ⟨hlow, hup⟩ := at_bounds hwf r₀ hi
  constructor
  · intro hat
    rcases absOf_cases (g.RunsAt r₀ b i) with ⟨ha, _⟩ | ⟨_, ha, _⟩ | ⟨_, _, _, ⟨r, ⟨t, ht, hr⟩, hc⟩, _⟩
    · rw [ha] at hup; rw [State.le_dead hup] at hat; cases hat
    · rw [ha] at hup
      revert hat hup
      cases g.stateAt .real (State.of (some r₀)) b i <;> simp [State.le, State.status]
    · refine ⟨t, ht, by simp [Takes, hr], fun ⟨r', hr', ho⟩ => ?_⟩
      rw [hr] at hr'; cases hr'; rw [hc] at ho; cases ho
  · rintro ⟨t, ht, hk, hno⟩
    have h1 := hlow t ht
    cases hr : r₀.after t with
    | none => simp [Takes, hr] at hk
    | some r =>
      rw [hr] at h1
      rcases r with ⟨_ | _, _⟩
      · revert h1
        cases g.stateAt .real (State.of (some r₀)) b i <;> simp [State.of, State.le, State.status]
      · exact absurd ⟨_, hr, rfl⟩ hno

/-- `region` says no path reaches instruction `i` of block `b` exactly when
no path from the entry that takes part reaches it: on every path to it, a
check saw the begin's error set. -/
theorem Graph.dead_iff {g : Graph} (hwf : g.wf = true) (r₀ : Run)
    {b i : Nat} (hi : i < (g.blk b).instrs.length) :
    g.stateAt .real (State.of (some r₀)) b i = .dead ↔ ∀ t, g.Reaches b i t → ¬ Takes r₀ t := by
  obtain ⟨hlow, hup⟩ := at_bounds hwf r₀ hi
  constructor
  · intro hat t ht hk
    have h1 := hlow t ht
    rw [hat] at h1
    cases hr : r₀.after t with
    | none => simp [Takes, hr] at hk
    | some r => rw [hr] at h1; exact State.of_ne_dead r (State.le_dead h1)
  · intro hn
    rcases absOf_cases (g.RunsAt r₀ b i) with ⟨ha, _⟩ | ⟨_, _, ⟨r, t, ht, hr⟩, _⟩ |
        ⟨_, _, _, ⟨r, ⟨t, ht, hr⟩, _⟩, _⟩
    · rw [ha] at hup; exact State.le_dead hup
    · exact absurd (by simp [Takes, hr]) (hn t ht)
    · exact absurd (by simp [Takes, hr]) (hn t ht)

end Txbypass.Region
