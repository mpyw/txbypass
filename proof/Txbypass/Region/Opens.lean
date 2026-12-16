import Txbypass.Region.Order
import Txbypass.Region.Path

/-!
# The state a path ends in

`evalT start t` runs the events of a path with the steps of the rule.
`State.of` reads one run as a state: no run, an open one, or a closed one,
with whether `err` holds the begin's error. `evalT_of` proves that the steps
of the rule, run along a path, give the state of the run after it. So the
theorems about `solve` can be stated with `Run`, which does not read the rule.
-/

namespace Txbypass.Region

/-- An event, with the steps of the rule. -/
def Ev.step : Ev → State → State
  | .ins i, s => Region.step i s
  | .edge f, s => edgeF f s

def evalT (start : State) (t : List Ev) : State := t.foldl (fun s e => e.step s) start

theorem evalT_append (s : State) (t u : List Ev) :
    evalT s (t ++ u) = evalT (evalT s t) u := by
  simp [evalT, List.foldl_append]

theorem evalT_ins (s : State) (is : List Instr) :
    evalT s (is.map .ins) = run is s := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => exact ih (step i s)

/-- One run, or none, as a state. -/
def State.of : Option Run → State
  | none => .dead
  | some ⟨true, h⟩ => .opened h
  | some ⟨false, h⟩ => .closed h h

theorem Ev.step_of (e : Ev) (x : Option Run) :
    e.step (State.of x) = State.of (x.bind e.run) := by
  rcases x with _ | ⟨_ | _, _ | _⟩ <;>
    rcases e with ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _⟩ <;> rfl

theorem evalT_dead (t : List Ev) : evalT .dead t = .dead := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    have : e.step .dead = .dead := Ev.step_of e none
    simp only [evalT, List.foldl_cons, this]
    exact ih

/-- The steps of the rule, run along a path, give the state of the run
after it. -/
theorem evalT_of (r : Run) (t : List Ev) : evalT (State.of (some r)) t = State.of (r.after t) := by
  induction t generalizing r with
  | nil => rfl
  | cons e t ih =>
    show evalT (e.step (State.of (some r))) t = _
    rw [Ev.step_of]
    cases h : e.run r with
    | none => simpa [Run.after, h, State.of] using evalT_dead t
    | some r' => simpa [Run.after, h] using ih r'

theorem Run.after_append (r : Run) (t u : List Ev) :
    r.after (t ++ u) = (r.after t).bind (·.after u) := by
  induction t generalizing r with
  | nil => rfl
  | cons e t ih =>
    simp only [List.cons_append, Run.after]
    cases e.run r with
    | none => rfl
    | some r' => exact ih r'

theorem run_dead (is : List Instr) : run is .dead = .dead := by
  rw [← evalT_ins]; exact evalT_dead _

theorem State.of_ne_dead (r : Run) : State.of (some r) ≠ .dead := by
  rcases r with ⟨_ | _, _⟩ <;> simp [State.of]

end Txbypass.Region
