import Txbypass.Bound.Facts
import Txbypass.Bound.Run

/-!
# A yes from the walk holds on every run

`Graph.bound_sound` (#209): when `scopeValueBound` says a value is bound,
no run uses it but through a call given the transaction. That holds with the value copied
between variables back and forth (#208), and through literals that capture
them, since a run is any sequence of the instructions.

`Graph.Inv` is what every point of a run keeps, with `S` the variables the
walk read:

* a value holding `obj` passes the walk's checks (`valOK`), and a place
  holding it is a variable in `S`.
* a variable in `S` points to a variable in `S`, or nowhere. A value that
  points to a variable in `S` is in `S`, and no place holds such a pointer.
* a value pointing into `obj` is only stored to, and no place holds such a
  pointer, but a place inside `obj`.
* a package-level variable points to itself.

Each variable the walk read has no other name (`Graph.walk_plain`).
`Counter.lean` shows the rule of #210 wrong without that: a field, a
pointer to the variable, a free variable written, and a package-level
variable (#250, #251).
-/

namespace Txbypass.Bound

/-- What every point of a run keeps. See the header. -/
structure Graph.Inv (g : Graph) (S : List Nat) (m : Mach) : Prop where
  obj : ∀ x, m.reg x = .obj → g.valOK S x
  memObj : ∀ l, m.mem l = .obj → ∃ a ∈ S, l = .cell a
  named : ∀ y ∈ S, m.reg y = .junk ∨ ∃ a ∈ S, m.reg y = .ptr (.cell a)
  ptrIn : ∀ y a, m.reg y = .ptr (.cell a) → a ∈ S → y ∈ S
  memPtr : ∀ l a, m.mem l = .ptr (.cell a) → a ∉ S
  inObj : ∀ y l, m.reg y = .ptr l → l.inObj = true → g.storesOnly y = true
  memIn : ∀ l l', m.mem l = .ptr l' → l'.inObj = true → l.inObj = true
  glob : ∀ x ∈ g.globals, m.reg x = .ptr (.cell x)

theorem Graph.storesOnly_store {g : Graph} {y : Nat} (h : g.storesOnly y = true) {r : Instr}
    (hr : r ∈ g.refs y) : ∃ a x, r = .store a x ∧ a = y := by
  unfold storesOnly at h
  have := List.all_eq_true.1 h r hr
  cases r with
  | store a x => exact ⟨a, x, rfl, by simpa using this⟩
  | _ => simp at this

variable {g : Graph} {v : Nat} {S : List Nat}

theorem Graph.Inv.set {m : Mach} (hI : g.Inv S m) {y : Nat} {w : Val} (hy : y ∉ g.globals)
    (h1 : w = .obj → g.valOK S y)
    (h2 : ∀ a, w = .ptr (.cell a) → a ∈ S → y ∈ S)
    (h3 : y ∈ S → w = .junk ∨ ∃ a ∈ S, w = .ptr (.cell a))
    (h4 : ∀ l, w = .ptr l → l.inObj = true → g.storesOnly y = true) : g.Inv S (m.set y w) := by
  have r : ∀ z, (m.set y w).reg z = if z = y then w else m.reg z := fun _ => rfl
  refine ⟨fun x hx => ?_, hI.memObj, fun z hz => ?_, fun z a hz ha => ?_, hI.memPtr,
    fun z l hz hl => ?_, hI.memIn, fun x hx => ?_⟩
  · rw [r] at hx; split at hx
    · subst x; exact h1 hx
    · exact hI.obj x hx
  · rw [r]; split
    · subst z; exact h3 hz
    · exact hI.named z hz
  · rw [r] at hz; split at hz
    · subst z; exact h2 a hz ha
    · exact hI.ptrIn z a hz ha
  · rw [r] at hz; split at hz
    · subst z; exact h4 l hz hl
    · exact hI.inObj z l hz hl
  · rw [r]; split
    · subst x; exact absurd hx hy
    · exact hI.glob x hx

theorem Graph.Inv.put {m : Mach} (hI : g.Inv S m) {l : Loc} {w : Val}
    (h1 : w = .obj → ∃ a ∈ S, l = .cell a)
    (h2 : ∀ a, w = .ptr (.cell a) → a ∉ S)
    (h3 : ∀ l', w = .ptr l' → l'.inObj = true → l.inObj = true) : g.Inv S (m.put l w) := by
  have r : ∀ k, (m.put l w).mem k = if k = l then w else m.mem k := fun _ => rfl
  refine ⟨hI.obj, fun k hk => ?_, hI.named, hI.ptrIn, fun k a hk => ?_, hI.inObj,
    fun k l' hk hl => ?_, hI.glob⟩
  · rw [r] at hk; split at hk
    · subst k; exact h1 hk
    · exact hI.memObj k hk
  · rw [r] at hk; split at hk
    · exact h2 a hk
    · exact hI.memPtr k a hk
  · rw [r] at hk; split at hk
    · subst k; exact h3 l' hk hl
    · exact hI.memIn k l' hk hl

theorem Graph.Inv.notGlobalObj {m : Mach} (hI : g.Inv S m) {y : Nat} (hy : m.reg y = .obj) :
    y ∉ g.globals := fun hg => by rw [hI.glob y hg] at hy; cases hy

theorem Graph.Inv.notGlobalIn {m : Mach} (hI : g.Inv S m) {y : Nat} {l : Loc} (hy : m.reg y = .ptr l)
    (hl : l.inObj = true) : y ∉ g.globals := fun hg => by
  rw [hI.glob y hg] at hy; cases hy; simp [Loc.inObj] at hl

/-- A referrer of a value that holds `obj` is one the walk accepts. -/
theorem Graph.Inv.refObj {m : Mach} (hI : g.Inv S m) {y : Nat} {ins : Instr} (hy : m.reg y = .obj)
    (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) : g.refOKv S y ins :=
  hI.obj y hy ins (g.mem_refs (hI.notGlobalObj hy) hi ho)

/-- A referrer of a value that points to a variable in `S` is one the walk
accepts. -/
theorem Graph.Ctx.refCell (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {y a : Nat} {ins : Instr}
    (hy : m.reg y = .ptr (.cell a)) (ha : a ∈ S) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    g.refOKa S y ins :=
  have hyS := hI.ptrIn y a hy ha
  c.addr y hyS ins (g.mem_refs (c.notGlobal hyS) hi ho)

/-- A referrer of a value that points into `obj` is a store to it. -/
theorem Graph.Inv.refIn {m : Mach} (hI : g.Inv S m) {y : Nat} {l : Loc} {ins : Instr}
    (hy : m.reg y = .ptr l) (hl : l.inObj = true) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    ∃ a x, ins = .store a x ∧ a = y :=
  g.storesOnly_store (hI.inObj y l hy hl) (g.mem_refs (hI.notGlobalIn hy hl) hi ho)

end Txbypass.Bound
