import Txbypass.Bound.Facts
import Txbypass.Bound.Run

/-!
# A yes from the walk holds on every run

`Graph.bound_sound` (#209): when `scopeValueBound` says a value is bound,
no run uses it but through a call given the transaction. That holds with the value copied
between variables back and forth (#208), through literals that capture
them, and through fields of struct variables and copies of them (#258),
since a run is any sequence of the instructions.

`Graph.Bad S w` says `w` can lead to `obj`, with `S` the places the walk
read: it is `obj`, points into it, points to a variable in `S`, to a struct
variable whose field is in `S` or to that field, or is a struct with such a
field. `Graph.Inv` is what every point of a run keeps:

* a value holding `obj` passes the walk's checks (`valOK`), and a place
  holding it is a variable or a field in `S`.
* a variable in `S` points to a variable in `S`, or nowhere. A value that
  points to a variable in `S` is in `S`, one that points to a struct
  variable in `S` is that variable, and one that points to a field in `S`
  is an address of it.
* a value pointing into `obj` is only stored to.
* a struct value holds in each field `obj`, for a copy the walk read, or a
  value that is not bad, and no struct.
* no place holds a bad value but `obj`, or a pointer into `obj` inside
  `obj`, and no place holds a struct.
* a package-level variable points to itself, a variable of the function to
  itself or nowhere, and a field address of one to its field or nowhere.

Each variable the walk read has no other name (`Graph.walk_plain`).
`Counter.lean` shows the rule of #210 wrong without that: a field, a
pointer to the variable, a free variable written, and a package-level
variable (#250, #251).
-/

namespace Txbypass.Bound

/-- Whether a value is a struct. -/
def Val.isAgg : Val → Bool
  | .agg _ => true
  | _ => false

/-- `w` can lead to `obj`. See the header. -/
def Graph.Bad (g : Graph) (S : List Place) : Val → Prop
  | .obj => True
  | .ptr l => l.inObj = true ∨ (∃ a, Place.var a ∈ S ∧ l = .cell a) ∨
      ∃ s i, Place.fld s i ∈ S ∧ (l = .cell s ∨ l = .fld (.cell s) i)
  | .agg fs => ∃ i, g.Bad S (fs i)
  | .junk => False

/-- What every point of a run keeps. See the header. -/
structure Graph.Inv (g : Graph) (S : List Place) (m : Mach) : Prop where
  obj : ∀ x, m.reg x = .obj → g.valOK S x
  memObj : ∀ l, m.mem l = .obj →
    (∃ a, Place.var a ∈ S ∧ l = .cell a) ∨ ∃ s i, Place.fld s i ∈ S ∧ l = .fld (.cell s) i
  named : ∀ y, Place.var y ∈ S → m.reg y = .junk ∨ ∃ a, Place.var a ∈ S ∧ m.reg y = .ptr (.cell a)
  ptrIn : ∀ y a, m.reg y = .ptr (.cell a) → Place.var a ∈ S → Place.var y ∈ S
  memPtr : ∀ l a, m.mem l = .ptr (.cell a) → Place.var a ∉ S
  inObj : ∀ y l, m.reg y = .ptr l → l.inObj = true → g.storesOnly y = true
  memIn : ∀ l l', m.mem l = .ptr l' → l'.inObj = true → l.inObj = true
  glob : ∀ x ∈ g.globals, m.reg x = .ptr (.cell x)
  stPtr : ∀ y s i, m.reg y = .ptr (.cell s) → Place.fld s i ∈ S → y = s
  memSt : ∀ l s i, m.mem l = .ptr (.cell s) → Place.fld s i ∉ S
  fldPtr : ∀ y s i, m.reg y = .ptr (.fld (.cell s) i) → Place.fld s i ∈ S → Instr.field s y i ∈ g.instrs
  memFld : ∀ l s i, m.mem l = .ptr (.fld (.cell s) i) → Place.fld s i ∉ S
  agg : ∀ y fs, m.reg y = .agg fs → ∀ i, (fs i = .obj → g.copyOK S y i) ∧
    (fs i = .obj ∨ ¬ g.Bad S (fs i)) ∧ (fs i).isAgg = false
  memAgg : ∀ l, (m.mem l).isAgg = false
  allocReg : ∀ s, Instr.alloc s ∈ g.instrs → m.reg s = .junk ∨ m.reg s = .ptr (.cell s)
  fieldReg : ∀ s a i, Instr.field s a i ∈ g.instrs → Instr.alloc s ∈ g.instrs →
    m.reg a = .junk ∨ m.reg a = .ptr (.fld (.cell s) i)

theorem Graph.storesOnly_store {g : Graph} {y : Nat} (h : g.storesOnly y = true) {r : Instr}
    (hr : r ∈ g.refs y) : ∃ a x, r = .store a x ∧ a = y := by
  unfold storesOnly at h
  have := List.all_eq_true.1 h r hr
  cases r with
  | store a x => exact ⟨a, x, rfl, by simpa using this⟩
  | _ => simp at this

variable {g : Graph} {v : Nat} {S : List Place}

/-- What `Mach.set` must keep. -/
structure Graph.SetOK (g : Graph) (S : List Place) (y : Nat) (w : Val) : Prop where
  notGlobal : y ∉ g.globals
  obj : w = .obj → g.valOK S y
  ptrIn : ∀ a, w = .ptr (.cell a) → Place.var a ∈ S → Place.var y ∈ S
  named : Place.var y ∈ S → w = .junk ∨ ∃ a, Place.var a ∈ S ∧ w = .ptr (.cell a)
  inObj : ∀ l, w = .ptr l → l.inObj = true → g.storesOnly y = true
  stPtr : ∀ s i, w = .ptr (.cell s) → Place.fld s i ∈ S → y = s
  fldPtr : ∀ s i, w = .ptr (.fld (.cell s) i) → Place.fld s i ∈ S → Instr.field s y i ∈ g.instrs
  agg : ∀ fs, w = .agg fs → ∀ i, (fs i = .obj → g.copyOK S y i) ∧
    (fs i = .obj ∨ ¬ g.Bad S (fs i)) ∧ (fs i).isAgg = false
  allocReg : Instr.alloc y ∈ g.instrs → w = .junk ∨ w = .ptr (.cell y)
  fieldReg : ∀ s i, Instr.field s y i ∈ g.instrs → Instr.alloc s ∈ g.instrs →
    w = .junk ∨ w = .ptr (.fld (.cell s) i)

theorem Graph.Inv.set {m : Mach} (hI : g.Inv S m) {y : Nat} {w : Val} (h : g.SetOK S y w) :
    g.Inv S (m.set y w) := by
  have r : ∀ z, (m.set y w).reg z = if z = y then w else m.reg z := fun _ => rfl
  refine ⟨fun x hx => ?_, hI.memObj, fun z hz => ?_, fun z a hz ha => ?_, hI.memPtr,
    fun z l hz hl => ?_, hI.memIn, fun x hx => ?_, fun z s i hz hs => ?_, hI.memSt,
    fun z s i hz hs => ?_, hI.memFld, fun z fs hz => ?_, hI.memAgg, fun s hs => ?_,
    fun s a i hf ha => ?_⟩
  · rw [r] at hx; split at hx
    · subst x; exact h.obj hx
    · exact hI.obj x hx
  · rw [r]; split
    · subst z; exact h.named hz
    · exact hI.named z hz
  · rw [r] at hz; split at hz
    · subst z; exact h.ptrIn a hz ha
    · exact hI.ptrIn z a hz ha
  · rw [r] at hz; split at hz
    · subst z; exact h.inObj l hz hl
    · exact hI.inObj z l hz hl
  · rw [r]; split
    · subst x; exact absurd hx h.notGlobal
    · exact hI.glob x hx
  · rw [r] at hz; split at hz
    · subst z; exact h.stPtr s i hz hs
    · exact hI.stPtr z s i hz hs
  · rw [r] at hz; split at hz
    · subst z; exact h.fldPtr s i hz hs
    · exact hI.fldPtr z s i hz hs
  · rw [r] at hz; split at hz
    · subst z; exact h.agg fs hz
    · exact hI.agg z fs hz
  · rw [r]; split
    · subst s; exact h.allocReg hs
    · exact hI.allocReg s hs
  · rw [r]; split
    · subst a; exact h.fieldReg s i hf ha
    · exact hI.fieldReg s a i hf ha

/-- What a place may be given. -/
structure Graph.PutOK (g : Graph) (S : List Place) (l : Loc) (w : Val) : Prop where
  obj : w = .obj → (∃ a, Place.var a ∈ S ∧ l = .cell a) ∨ ∃ s i, Place.fld s i ∈ S ∧ l = .fld (.cell s) i
  ptr : ∀ a, w = .ptr (.cell a) → Place.var a ∉ S
  inObj : ∀ l', w = .ptr l' → l'.inObj = true → l.inObj = true
  st : ∀ s i, w = .ptr (.cell s) → Place.fld s i ∉ S
  fld : ∀ s i, w = .ptr (.fld (.cell s) i) → Place.fld s i ∉ S
  agg : w.isAgg = false

theorem Graph.Inv.put {m : Mach} (hI : g.Inv S m) {l : Loc} {w : Val} (h : g.PutOK S l w) :
    g.Inv S (m.put l w) := by
  have r : ∀ k, (m.put l w).mem k = if k = l then w else m.mem k := fun _ => rfl
  refine ⟨hI.obj, fun k hk => ?_, hI.named, hI.ptrIn, fun k a hk => ?_, hI.inObj,
    fun k l' hk hl => ?_, hI.glob, hI.stPtr, fun k s i hk => ?_, hI.fldPtr, fun k s i hk => ?_,
    hI.agg, fun k => ?_, hI.allocReg, hI.fieldReg⟩
  · rw [r] at hk; split at hk
    · subst k; exact h.obj hk
    · exact hI.memObj k hk
  · rw [r] at hk; split at hk
    · exact h.ptr a hk
    · exact hI.memPtr k a hk
  · rw [r] at hk; split at hk
    · subst k; exact h.inObj l' hk hl
    · exact hI.memIn k l' hk hl
  · rw [r] at hk; split at hk
    · exact h.st s i hk
    · exact hI.memSt k s i hk
  · rw [r] at hk; split at hk
    · exact h.fld s i hk
    · exact hI.memFld k s i hk
  · rw [r]; split
    · exact h.agg
    · exact hI.memAgg k

theorem Graph.Inv.putFields {m : Mach} (hI : g.Inv S m) {l : Loc} {fs : Nat → Val}
    (h : ∀ i, g.PutOK S (.fld l i) (fs i)) : g.Inv S (m.putFields l fs) := by
  have r : ∀ k, (m.putFields l fs).mem k = match k with
      | .fld l' i => if l' = l then fs i else m.mem k
      | _ => m.mem k := fun _ => rfl
  -- each place either takes a field of `fs` or keeps what it held
  have hk : ∀ k, (m.putFields l fs).mem k = m.mem k ∨ ∃ i, k = .fld l i ∧ (m.putFields l fs).mem k = fs i := by
    intro k
    rw [r]
    cases k with
    | fld l' i =>
      by_cases e : l' = l
      · subst e; exact .inr ⟨i, rfl, by simp⟩
      · exact .inl (by simp [e])
    | _ => exact .inl rfl
  refine ⟨hI.obj, fun k h' => ?_, hI.named, hI.ptrIn, fun k a h' => ?_, hI.inObj,
    fun k l' h' hl => ?_, hI.glob, hI.stPtr, fun k s i h' => ?_, hI.fldPtr, fun k s i h' => ?_,
    hI.agg, fun k => ?_, hI.allocReg, hI.fieldReg⟩ <;>
  rcases hk k with e | ⟨i, rfl, e⟩
  · rw [e] at h'; exact hI.memObj k h'
  · rw [e] at h'; exact (h i).obj h'
  · rw [e] at h'; exact hI.memPtr k a h'
  · rw [e] at h'; exact (h i).ptr a h'
  · rw [e] at h'; exact hI.memIn k l' h' hl
  · rw [e] at h'; exact (h i).inObj l' h' hl
  · rw [e] at h'; exact hI.memSt k s i h'
  · rw [e] at h'; exact (h i).st s _ h'
  · rw [e] at h'; exact hI.memFld k s i h'
  · rw [e] at h'; exact (h i).fld s _ h'
  · rw [e]; exact hI.memAgg k
  · rw [e]; exact (h i).agg

theorem Graph.Inv.notGlobalObj {m : Mach} (hI : g.Inv S m) {y : Nat} (hy : m.reg y = .obj) :
    y ∉ g.globals := fun hg => by rw [hI.glob y hg] at hy; cases hy

theorem Graph.Inv.notGlobalIn {m : Mach} (hI : g.Inv S m) {y : Nat} {l : Loc} (hy : m.reg y = .ptr l)
    (hl : l.inObj = true) : y ∉ g.globals := fun hg => by
  rw [hI.glob y hg] at hy; cases hy; simp [Loc.inObj] at hl

theorem Graph.Inv.notGlobalAgg {m : Mach} (hI : g.Inv S m) {y : Nat} {fs : Nat → Val} (hy : m.reg y = .agg fs) :
    y ∉ g.globals := fun hg => by rw [hI.glob y hg] at hy; cases hy

/-- A referrer of a value that holds `obj` is one the walk accepts. -/
theorem Graph.Inv.refObj {m : Mach} (hI : g.Inv S m) {y : Nat} {ins : Instr} (hy : m.reg y = .obj)
    (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) : g.refOKv S y ins :=
  hI.obj y hy ins (g.mem_refs (hI.notGlobalObj hy) hi ho)

/-- A referrer of a value that points to a variable in `S` is one the walk
accepts. -/
theorem Graph.Ctx.refCell (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {y a : Nat} {ins : Instr}
    (hy : m.reg y = .ptr (.cell a)) (ha : Place.var a ∈ S) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    g.refOKa S y ins :=
  have hyS := hI.ptrIn y a hy ha
  c.addr y hyS ins (g.mem_refs (c.notGlobal hyS) hi ho)

/-- A referrer of a value that points into `obj` is a store to it. -/
theorem Graph.Inv.refIn {m : Mach} (hI : g.Inv S m) {y : Nat} {l : Loc} {ins : Instr}
    (hy : m.reg y = .ptr l) (hl : l.inObj = true) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    ∃ a x, ins = .store a x ∧ a = y :=
  g.storesOnly_store (hI.inObj y l hy hl) (g.mem_refs (hI.notGlobalIn hy hl) hi ho)

theorem Graph.Ctx.allocNotGlobal (c : g.Ctx v S) {s : Nat} (hs : Instr.alloc s ∈ g.instrs) : s ∉ g.globals :=
  fun hg => (g.wf_facts c.wf).2.2.1 s (.inr (.inr hg)) (g.mem_defined hs (by simp [Instr.defs]))

/-- A referrer of the struct variable whose field the walk read is one the
walk accepts. -/
theorem Graph.Ctx.refSt (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {y s i : Nat} {ins : Instr}
    (hy : m.reg y = .ptr (.cell s)) (hs : Place.fld s i ∈ S) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    g.refOKs S s i ins := by
  have e := hI.stPtr y s i hy hs
  subst e
  obtain ⟨hok, ha⟩ := c.fld y i hs
  exact hok ins (g.mem_refs (c.allocNotGlobal ha) hi ho)

/-- A referrer of an address of a field the walk read is one the walk
accepts. -/
theorem Graph.Ctx.refName (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {y s i : Nat} {ins : Instr}
    (hy : m.reg y = .ptr (.fld (.cell s) i)) (hs : Place.fld s i ∈ S) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    g.refOKn S y ins := by
  have hf := hI.fldPtr y s i hy hs
  obtain ⟨hok, ha⟩ := c.fld s i hs
  have hn := hok _ (g.mem_refs (c.allocNotGlobal ha) hf (by simp [Instr.ops])) rfl
  have hyg : y ∉ g.globals :=
    fun hg => (g.wf_facts c.wf).2.2.1 y (.inr (.inr hg)) (g.mem_defined hf (by simp [Instr.defs]))
  exact hn ins (g.mem_refs hyg hi ho)

/-- A referrer of a struct value whose field holds `obj` is one the walk
accepts. -/
theorem Graph.Inv.refAgg {m : Mach} (hI : g.Inv S m) {y i : Nat} {fs : Nat → Val} {ins : Instr}
    (hy : m.reg y = .agg fs) (hfs : fs i = .obj) (hi : ins ∈ g.instrs) (ho : y ∈ ins.ops) :
    g.refOKc S y i ins :=
  (hI.agg y fs hy i).1 hfs ins (g.mem_refs (hI.notGlobalAgg hy) hi ho)

/-- A bad value in a register is one of the shapes of `Graph.Bad`, with a
struct's bad field `obj`. -/
theorem Graph.Inv.badReg {m : Mach} (hI : g.Inv S m) {y : Nat} (h : g.Bad S (m.reg y)) :
    m.reg y = .obj ∨ (∃ l, m.reg y = .ptr l ∧ l.inObj = true) ∨
    (∃ a, Place.var a ∈ S ∧ m.reg y = .ptr (.cell a)) ∨
    (∃ s i, Place.fld s i ∈ S ∧ m.reg y = .ptr (.cell s)) ∨
    (∃ s i, Place.fld s i ∈ S ∧ m.reg y = .ptr (.fld (.cell s) i)) ∨
    ∃ fs i, m.reg y = .agg fs ∧ fs i = .obj := by
  match hr : m.reg y, h with
  | .obj, _ => exact .inl rfl
  | .ptr l, h =>
    rcases h with h | ⟨a, ha, rfl⟩ | ⟨s, i, hs, rfl | rfl⟩
    · exact .inr (.inl ⟨l, rfl, h⟩)
    · exact .inr (.inr (.inl ⟨a, ha, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨s, i, hs, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨s, i, hs, rfl⟩))))
  | .agg fs, h =>
    obtain ⟨i, hb⟩ := h
    rcases (hI.agg y fs hr i).2.1 with e | hn
    · exact .inr (.inr (.inr (.inr (.inr ⟨fs, i, rfl, e⟩))))
    · exact absurd hb hn
  | .junk, h => exact h.elim

/-- A bad value in a place is `obj`, or a pointer into `obj` from inside
it. -/
theorem Graph.Inv.badMem {m : Mach} (hI : g.Inv S m) {l : Loc} (h : g.Bad S (m.mem l)) :
    m.mem l = .obj ∨ ∃ l', m.mem l = .ptr l' ∧ l'.inObj = true ∧ l.inObj = true := by
  match hr : m.mem l, h with
  | .obj, _ => exact .inl rfl
  | .ptr l', h =>
    rcases h with h | ⟨a, ha, rfl⟩ | ⟨s, i, hs, rfl | rfl⟩
    · exact .inr ⟨l', rfl, h, hI.memIn l l' hr h⟩
    · exact absurd ha (hI.memPtr l a hr)
    · exact absurd hs (hI.memSt l s i hr)
    · exact absurd hs (hI.memFld l s i hr)
  | .agg fs, _ => have := hI.memAgg l; rw [hr] at this; simp [Val.isAgg] at this
  | .junk, h => exact h.elim

end Txbypass.Bound
