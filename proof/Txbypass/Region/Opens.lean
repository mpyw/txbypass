import Txbypass.Region.Order
import Txbypass.Region.Path

/-!
# The state a path ends in

`evalT start t` runs the events of a path with the steps of the rule. It is
the bridge between the two sides: `evalT_opened_iff` proves that it is
`opened` exactly when `Opens start t` holds, so the theorems about `solve`
can be stated with `Opens`, which does not read the rule.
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

theorem step_ne_dead (i : Instr) {s : State} (h : s ≠ .dead) : step i s ≠ .dead := by
  cases i <;> cases s <;> simp_all [step]

theorem evalT_ne_dead {s : State} (h : s ≠ .dead) (t : List Ev) : evalT s t ≠ .dead := by
  induction t generalizing s with
  | nil => exact h
  | cons e t ih =>
    apply ih
    cases e with
    | ins i => exact step_ne_dead i h
    | edge f => cases f <;> cases s <;> simp_all [Ev.step, edgeF]

theorem run_dead {is : List Instr} (h : Instr.begin ∉ is) : run is .dead = .dead := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [List.mem_cons, not_or] at h
    have : step i .dead = .dead := by cases i <;> simp_all [step]
    simp only [run, List.foldl_cons, this]
    exact ih h.2

/-- The last of a list that ends in `[e]`. -/
theorem last_of_snoc {t pre post : List Ev} {e b : Ev} (h : t ++ [e] = pre ++ b :: post) :
    (post = [] ∧ e = b ∧ t = pre) ∨ ∃ L, post = L ++ [e] ∧ t = pre ++ b :: L := by
  rcases List.eq_nil_or_concat post with rfl | ⟨L, x, rfl⟩
  · have := List.append_inj' h (by simp)
    simp only [List.cons.injEq, and_true] at this
    exact Or.inl ⟨rfl, this.2, this.1⟩
  · have h' : t ++ [e] = (pre ++ b :: L) ++ [x] := by simpa using h
    have := List.append_inj' h' (by simp)
    simp only [List.cons.injEq, and_true] at this
    exact Or.inr ⟨L, by rw [this.2, List.concat_eq_append], this.1⟩

theorem opens_snoc_closes {s : State} {t : List Ev} {e : Ev} (he : e.closes = true) :
    ¬ Opens s (t ++ [e]) := by
  rintro (⟨pre, post, h, hpost⟩ | ⟨_, hall⟩)
  · rcases last_of_snoc h with ⟨_, rfl, _⟩ | ⟨L, rfl, _⟩
    · simp [Ev.closes] at he
    · have := hpost e (by simp)
      rw [he] at this
      cases this
  · have := hall e (by simp)
    rw [he] at this
    cases this

theorem opens_snoc_begin (s : State) (t : List Ev) : Opens s (t ++ [.ins .begin]) :=
  Or.inl ⟨t, [], by simp, by simp⟩

theorem opens_snoc_neutral {s : State} {t : List Ev} {e : Ev} (he : e.closes = false)
    (hb : e ≠ .ins .begin) : Opens s (t ++ [e]) ↔ Opens s t := by
  constructor
  · rintro (⟨pre, post, h, hpost⟩ | ⟨hs, hall⟩)
    · rcases last_of_snoc h with ⟨_, rfl, _⟩ | ⟨L, rfl, rfl⟩
      · exact absurd rfl hb
      · exact Or.inl ⟨pre, L, rfl, fun x hx => hpost x (by simp [hx])⟩
    · exact Or.inr ⟨hs, fun x hx => hall x (by simp [hx])⟩
  · rintro (⟨pre, post, rfl, hpost⟩ | ⟨hs, hall⟩)
    · refine Or.inl ⟨pre, post ++ [e], by simp, fun x hx => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hpost x hx
      · exact he
    · refine Or.inr ⟨hs, fun x hx => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hall x hx
      · exact he

theorem opens_nil (s : State) : Opens s [] ↔ s = .opened := by
  constructor
  · rintro (⟨pre, post, h, _⟩ | ⟨hs, _⟩)
    · simp at h
    · exact hs
  · intro hs
    exact Or.inr ⟨hs, by simp⟩

/-- The steps of the rule, run along a path, give `opened` exactly when the
transaction is open after it. -/
theorem evalT_opened_iff {s : State} (hs : s ≠ .dead) (t : List Ev) :
    evalT s t = .opened ↔ Opens s t := by
  suffices h : ∀ n (t : List Ev), t.length = n → (evalT s t = .opened ↔ Opens s t) from
    h _ t rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [List.eq_nil_of_length_eq_zero ht]
    simp [evalT, opens_nil]
  | succ n ihn =>
    intro t ht
    rcases List.eq_nil_or_concat t with rfl | ⟨t, e, rfl⟩
    · simp at ht
    rw [List.concat_eq_append] at ht ⊢
    have ih := ihn t (by simp at ht; omega)
    have hne := evalT_ne_dead hs t
    rw [evalT_append]
    cases e with
    | ins i =>
      cases i with
      | begin => simp [evalT, Ev.step, step, opens_snoc_begin]
      | ends =>
        simp only [opens_snoc_closes (e := .ins .ends) rfl, iff_false]
        cases h : evalT s t <;> simp_all [evalT, Ev.step, step]
      | exit =>
        rw [opens_snoc_neutral rfl (by simp)]
        simpa [evalT, Ev.step, step] using ih
      | other =>
        rw [opens_snoc_neutral rfl (by simp)]
        simpa [evalT, Ev.step, step] using ih
    | edge f =>
      cases f with
      | true =>
        simp only [opens_snoc_closes (e := .edge true) rfl, iff_false]
        cases h : evalT s t <;> simp_all [evalT, Ev.step, edgeF]
      | false =>
        rw [opens_snoc_neutral rfl (by simp)]
        simpa [evalT, Ev.step, edgeF] using ih

end Txbypass.Region
