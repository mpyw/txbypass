import Txbypass.Bound.Closed

/-!
# What the hypotheses give

`Graph.wf` and `Graph.plainIn` unpacked into the facts the run invariant of
`Sound.lean` uses, and `Graph.Ctx`, which bundles them with what
`Graph.walk_closed` gives.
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

theorem Graph.plainIn_true {g : Graph} {S : List Nat} {p : Nat} (h : g.plainIn S p = true) :
    (Instr.alloc p ∈ g.instrs ∨ ∃ b, g.binder p = some b ∧ b ∈ S) ∧ ∀ q, Instr.store q p ∉ g.instrs := by
  unfold plainIn at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun q hq => by simpa using h2 _ hq⟩
  rcases h1 with h1 | h1
  · exact .inl h1
  · right
    revert h1
    cases g.binder p with
    | some b => intro h1; exact ⟨b, rfl, by simpa using h1⟩
    | none => intro h1; simp at h1

/-- The hypotheses of `Graph.bound_sound`, with what the walk gives. `S` is
the set of variables the walk read. -/
structure Graph.Ctx (g : Graph) (v : Nat) (S : List Nat) : Prop where
  wf : g.wf v = true
  val : g.valOK S v
  addr : ∀ a ∈ S, g.addrOK S a
  plain : ∀ p ∈ S, g.plainIn S p = true

variable {g : Graph} {v : Nat} {S : List Nat}

theorem Graph.Ctx.notGlobal (c : g.Ctx v S) {p : Nat} (hp : p ∈ S) : p ∉ g.globals := by
  obtain ⟨-, -, hd, hf, -⟩ := g.wf_facts c.wf
  intro hg
  rcases (g.plainIn_true (c.plain p hp)).1 with h | ⟨b, hb, -⟩
  · exact hd p (.inr (.inr hg)) (g.mem_defined h (by simp [Instr.defs]))
  · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
    exact hf p (.inr hg) (g.mem_freeVars hbs hm)

/-- A variable the walk read is defined by its `alloc` alone. -/
theorem Graph.Ctx.defAlloc (c : g.Ctx v S) {y : Nat} {ins : Instr} (hy : y ∈ S) (hi : ins ∈ g.instrs) (hd : y ∈ ins.defs) :
    ins = .alloc y := by
  obtain ⟨hn, -, hdf, -, -⟩ := g.wf_facts c.wf
  rcases (g.plainIn_true (c.plain y hy)).1 with h | ⟨b, hb, -⟩
  · exact nodup_flatMap_unique hn hi h hd (by simp [Instr.defs])
  · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
    exact absurd (g.mem_defined hi hd) (hdf y (.inl (g.mem_freeVars hbs hm)))

/-- A free variable the walk read is bound to a variable it read. -/
theorem Graph.Ctx.binderIn (c : g.Ctx v S) {y b : Nat} {bs : List (Nat × Nat)} (hy : y ∈ S) (hi : Instr.close bs ∈ g.instrs)
    (hm : (b, y) ∈ bs) : b ∈ S := by
  obtain ⟨-, hc, hdf, -, -⟩ := g.wf_facts c.wf
  rcases (g.plainIn_true (c.plain y hy)).1 with h | ⟨b', hb', hS⟩
  · exact absurd (g.mem_defined h (by simp [Instr.defs])) (hdf y (.inl (g.mem_freeVars hi hm)))
  · have := (hc bs hi).2 _ hm
    simp only [hb', Option.some.injEq] at this
    exact this ▸ hS

theorem Graph.Ctx.notStored (c : g.Ctx v S) {p q : Nat} (hp : p ∈ S) : Instr.store q p ∉ g.instrs :=
  (g.plainIn_true (c.plain p hp)).2 q

theorem Graph.Ctx.notV (c : g.Ctx v S) : v ∉ S := by
  obtain ⟨-, -, hdf, hf, -⟩ := g.wf_facts c.wf
  intro hv
  rcases (g.plainIn_true (c.plain v hv)).1 with h | ⟨b, hb, -⟩
  · exact hdf v (.inr (.inl rfl)) (g.mem_defined h (by simp [Instr.defs]))
  · obtain ⟨bs, hbs, hm⟩ := g.binder_some hb
    exact hf v (.inl rfl) (g.mem_freeVars hbs hm)

end Txbypass.Bound
