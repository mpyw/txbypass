import Txbypass.Bound.Closed

/-!
# What the hypotheses give

`Graph.wf` and what `Graph.walk_closed` gives, unpacked into the facts the
run invariant of `Sound.lean` uses. `Graph.walk_plain`: on a graph that
passes `Graph.wf`, each variable the walk read has no name the walk did not
read (`Graph.Plain`). `Graph.Ctx` bundles them.
-/

namespace Txbypass.Bound

theorem Graph.mem_refs {g : Graph} {x : Nat} {ins : Instr} (hx : x ∉ g.globals) (hi : ins ∈ g.instrs)
    (ho : x ∈ ins.ops) : ins ∈ g.refs x := by
  unfold refs
  simp only [hx, ite_false]
  exact List.mem_filter.2 ⟨hi, decide_eq_true ho⟩

theorem Graph.mem_defined {g : Graph} {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs) :
    y ∈ g.defined :=
  List.mem_flatMap.2 ⟨ins, hi, hy⟩

theorem Graph.mem_freeVars {g : Graph} {bs : List (Nat × Nat)} {p : Nat × Nat} (hi : Instr.close bs ∈ g.instrs)
    (hp : p ∈ bs) : p.2 ∈ g.freeVars :=
  List.mem_flatMap.2 ⟨.close bs, hi, List.mem_map.2 ⟨p, hp, rfl⟩⟩

theorem Graph.binder_some {g : Graph} {fv b : Nat} (h : g.binder fv = some b) :
    ∃ bs, Instr.close bs ∈ g.instrs ∧ (b, fv) ∈ bs := by
  obtain ⟨i, hi, hf⟩ := List.exists_of_findSome?_eq_some h
  cases i with
  | close bs =>
    simp only [Option.map_eq_some_iff] at hf
    obtain ⟨p, hp, rfl⟩ := hf
    have e : p.2 = fv := by simpa using List.find?_some hp
    exact ⟨bs, hi, by rw [← e]; exact List.mem_of_find?_eq_some hp⟩
  | _ => simp at hf

theorem nodup_flatMap_unique {α β : Type} {f : α → List β} {y : β} :
    ∀ {l : List α} {a b : α}, (l.flatMap f).Nodup → a ∈ l → b ∈ l → y ∈ f a → y ∈ f b → a = b
  | c :: l, a, b, hn, ha, hb, hya, hyb => by
    rw [List.flatMap_cons, List.nodup_append] at hn
    obtain ⟨-, hn', hdis⟩ := hn
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · rw [ea, eb]
    · rw [ea] at hya
      exact absurd rfl (hdis y hya y (List.mem_flatMap.2 ⟨b, hb', hyb⟩))
    · rw [eb] at hyb
      exact absurd rfl (hdis y hyb y (List.mem_flatMap.2 ⟨a, ha', hya⟩))
    · exact nodup_flatMap_unique hn' ha' hb' hya hyb

theorem freeOf_of_mem : ∀ {bs : List (Nat × Nat)} {p : Nat × Nat}, (bs.map (·.1)).Nodup → p ∈ bs →
    freeOf bs p.1 = some p.2
  | q :: bs, p, hn, hp => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold freeOf
    rw [List.find?_cons]
    by_cases e : q.1 = p.1
    · simp only [e, beq_self_eq_true, Option.map_some, Option.some.injEq]
      rcases List.mem_cons.1 hp with rfl | hp
      · rfl
      · exact absurd (List.mem_map.2 ⟨p, hp, e.symm⟩) hn.1
    · have hne : (q.1 == p.1) = false := by simpa using e
      rw [hne]
      rcases List.mem_cons.1 hp with rfl | hp
      · exact absurd rfl e
      · exact freeOf_of_mem hn.2 hp

/-- `Graph.wf`, unpacked. -/
theorem Graph.wf_facts {g : Graph} {v : Nat} (h : g.wf v = true) :
    g.defined.Nodup ∧
    (∀ bs, Instr.close bs ∈ g.instrs → (bs.map (·.1)).Nodup ∧ ∀ p ∈ bs, g.binder p.2 = some p.1) ∧
    (∀ x, x ∈ g.freeVars ∨ x = v ∨ x ∈ g.globals → x ∉ g.defined) ∧
    (∀ x, x = v ∨ x ∈ g.globals → x ∉ g.freeVars) ∧
    v ∉ g.globals := by
  simp only [Graph.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.mem_append, List.mem_singleton] at h
  obtain ⟨⟨⟨⟨hn, hc⟩, hd⟩, hf⟩, hv⟩ := h
  refine ⟨hn, fun bs hb => ?_, fun x hx => hd x (by
    rcases hx with h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h), fun x hx => hf x hx, hv⟩
  have := hc _ hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at this
  exact this

theorem freeOf_mem {bs : List (Nat × Nat)} {b a : Nat} (h : freeOf bs b = some a) : (b, a) ∈ bs := by
  unfold freeOf at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have e : p.1 = b := by simpa using List.find?_some hp
  rw [← e]; exact List.mem_of_find?_eq_some hp

/-- A variable whose every name the walk reads: a variable of the function
(`alloc`), or a free variable bound to a variable in `S`, and never stored
as a value. -/
def Graph.Plain (g : Graph) (S : List Place) (p : Nat) : Prop :=
  (Instr.alloc p ∈ g.instrs ∨ ∃ b, g.binder p = some b ∧ .var b ∈ S) ∧ ∀ q, Instr.store q p ∉ g.instrs

/-- When the walk answers `only`, every variable it read is `Graph.Plain`.
Go checks each part: `scopeVariable` follows a store only into a variable
of the function, `scopeVarBound` enters a free variable only from the
variable a literal binds it to, and fails on a store of the address. -/
theorem Graph.walk_plain {g : Graph} {v : Nat} {b : Bool} {S : List Place} (hwf : g.wf v = true)
    (hw : g.walk .real v = some (b, true, S)) : ∀ p, Place.var p ∈ S → g.Plain S p := by
  obtain ⟨-, hc, hdf, hf, -⟩ := g.wf_facts hwf
  intro p hp
  obtain ⟨hA, hE⟩ := (walk_closed hw).2 _ hp
  have origin : Instr.alloc p ∈ g.instrs ∨ ∃ b, g.binder p = some b ∧ .var b ∈ S := by
    rcases hE with h | ⟨bs, b', hi, hb, hfr⟩
    · exact .inl h
    · exact .inr ⟨b', (hc bs hi).2 _ (freeOf_mem hfr), hb⟩
  refine ⟨origin, fun q hq => ?_⟩
  have hng : p ∉ g.globals := by
    intro hg
    rcases origin with h | ⟨b', hb', -⟩
    · exact hdf p (.inr (.inr hg)) (g.mem_defined h (by simp [Instr.defs]))
    · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb'
      exact hf p (.inr hg) (g.mem_freeVars hbs hm)
  exact hA _ (g.mem_refs hng hq (by simp [Instr.ops])) rfl

/-- The hypotheses of `Graph.bound_sound`, with what the walk gives. `S` is
the set of places the walk read. -/
structure Graph.Ctx (g : Graph) (v : Nat) (S : List Place) : Prop where
  wf : g.wf v = true
  val : g.valOK S v
  addr : ∀ a, Place.var a ∈ S → g.addrOK S a
  plain : ∀ p, Place.var p ∈ S → g.Plain S p
  fld : ∀ s i, Place.fld s i ∈ S → g.fldOK S s i ∧ Instr.alloc s ∈ g.instrs

variable {g : Graph} {v : Nat} {S : List Place}

theorem Graph.Ctx.notGlobal (c : g.Ctx v S) {p : Nat} (hp : Place.var p ∈ S) : p ∉ g.globals := by
  obtain ⟨-, -, hd, hf, -⟩ := g.wf_facts c.wf
  intro hg
  rcases (c.plain p hp).1 with h | ⟨b, hb, -⟩
  · exact hd p (.inr (.inr hg)) (g.mem_defined h (by simp [Instr.defs]))
  · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
    exact hf p (.inr hg) (g.mem_freeVars hbs hm)

/-- A variable the walk read is defined by its `alloc` alone. -/
theorem Graph.Ctx.defAlloc (c : g.Ctx v S) {y : Nat} {ins : Instr} (hy : Place.var y ∈ S) (hi : ins ∈ g.instrs) (hd : y ∈ ins.defs) :
    ins = .alloc y := by
  obtain ⟨hn, -, hdf, -, -⟩ := g.wf_facts c.wf
  rcases (c.plain y hy).1 with h | ⟨b, hb, -⟩
  · exact nodup_flatMap_unique hn hi h hd (by simp [Instr.defs])
  · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
    exact absurd (g.mem_defined hi hd) (hdf y (.inl (g.mem_freeVars hbs hm)))

/-- A free variable the walk read is bound to a variable it read. -/
theorem Graph.Ctx.binderIn (c : g.Ctx v S) {y b : Nat} {bs : List (Nat × Nat)} (hy : Place.var y ∈ S) (hi : Instr.close bs ∈ g.instrs)
    (hm : (b, y) ∈ bs) : Place.var b ∈ S := by
  obtain ⟨-, hc, hdf, -, -⟩ := g.wf_facts c.wf
  rcases (c.plain y hy).1 with h | ⟨b', hb', hS⟩
  · exact absurd (g.mem_defined h (by simp [Instr.defs])) (hdf y (.inl (g.mem_freeVars hi hm)))
  · have := (hc bs hi).2 _ hm
    simp only [hb', Option.some.injEq] at this
    exact this ▸ hS

theorem Graph.Ctx.notStored (c : g.Ctx v S) {p q : Nat} (hp : Place.var p ∈ S) : Instr.store q p ∉ g.instrs :=
  (c.plain p hp).2 q

/-- The variable a store writes, when the walk read it, was read with every
free variable on the way to it. -/
theorem Graph.Ctx.rootIn (c : g.Ctx v S) : ∀ {n a r : Nat}, g.root n a = some r → Place.var r ∈ S → Place.var a ∈ S
  | 0, _, _, h, _ => by simp [Graph.root] at h
  | n + 1, a, r, h, hr => by
    simp only [Graph.root] at h
    split at h
    · cases h; exact hr
    · cases hb : g.binder a with
      | none => simp [hb] at h
      | some b =>
        simp only [hb, Option.bind_some] at h
        have hbS := c.rootIn h hr
        obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
        have hok := c.addr b hbS (.close bs)
          (g.mem_refs (c.notGlobal hbS) hbs (List.mem_map.2 ⟨_, hm, rfl⟩))
        exact hok a (freeOf_of_mem ((g.wf_facts c.wf).2.1 bs hbs).1 hm)

theorem Graph.Ctx.notV (c : g.Ctx v S) : Place.var v ∉ S := by
  obtain ⟨-, -, hdf, hf, -⟩ := g.wf_facts c.wf
  intro hv
  rcases (c.plain v hv).1 with h | ⟨b, hb, -⟩
  · exact hdf v (.inr (.inl rfl)) (g.mem_defined h (by simp [Instr.defs]))
  · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
    exact hf v (.inl rfl) (g.mem_freeVars hbs hm)

end Txbypass.Bound
