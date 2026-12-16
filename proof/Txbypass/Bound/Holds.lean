import Txbypass.Bound.Sound

/-!
# Each step keeps `Graph.Inv`, and no step uses `obj`

`Graph.Ctx.step`: every instruction keeps `Graph.Inv`. `Graph.Ctx.no_use`:
at a point that keeps it, no instruction uses `obj`. `Graph.bound_sound`
puts them together for every run.
-/

namespace Txbypass.Bound

variable {g : Graph} {v : Nat} {S : List Nat}

theorem Graph.Ctx.defNotGlobal (c : g.Ctx v S) {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs) : y ∉ g.globals :=
  fun hg => (g.wf_facts c.wf).2.2.1 y (.inr (.inr hg)) (g.mem_defined hi hy)

theorem Graph.Ctx.freeNotGlobal (c : g.Ctx v S) {bs : List (Nat × Nat)} {p : Nat × Nat} (hi : Instr.close bs ∈ g.instrs)
    (hp : p ∈ bs) : p.2 ∉ g.globals :=
  fun hg => (g.wf_facts c.wf).2.2.2.1 p.2 (.inr hg) (g.mem_freeVars hi hp)

theorem Graph.Ctx.notS (c : g.Ctx v S) {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs) (hne : ∀ a, ins ≠ .alloc a) :
    y ∉ S := fun hS => hne y (c.defAlloc hS hi hy)

theorem Graph.Ctx.close_step (c : g.Ctx v S) {bs : List (Nat × Nat)} (hi : Instr.close bs ∈ g.instrs) :
    ∀ bs' : List (Nat × Nat), (∀ p ∈ bs', p ∈ bs) → ∀ m : Mach, g.Inv S m →
      g.Inv S (bs'.foldl (fun m p => m.set p.2 (m.reg p.1)) m)
  | [], _, _, hI => hI
  | p :: bs', hsub, m, hI => by
    rw [List.foldl_cons]
    have hp := hsub p List.mem_cons_self
    have ho : p.1 ∈ (Instr.close bs).ops := List.mem_map.2 ⟨p, hp, rfl⟩
    refine Graph.Ctx.close_step c hi bs' (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) _ ?_
    apply hI.set (c.freeNotGlobal hi hp)
    · intro h; exact absurd (hI.refObj h hi ho) (by simp [refOKv])
    · intro a h ha
      have := c.refCell hI h ha hi ho
      exact this p.2 (freeOf_of_mem ((g.wf_facts c.wf).2.1 bs hi).1 hp)
    · intro hS; exact hI.named p.1 (c.binderIn hS hi hp)
    · intro l h hl
      obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi ho
      cases e

/-- Every instruction keeps `Graph.Inv`. -/
theorem Graph.Ctx.step (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {ins : Instr} (hi : ins ∈ g.instrs) (k : Nat) :
    g.Inv S (m.exec1 ins k) := by
  cases ins with
  | debug _ => exact hI
  | call _ _ => exact hI
  | field x f i =>
    show g.Inv S (m.set f (fieldOf (m.reg x) i))
    apply hI.set (c.defNotGlobal hi (by simp [Instr.defs]))
    · intro h; cases hrx : m.reg x <;> simp [fieldOf, hrx] at h
    · intro a h; cases hrx : m.reg x <;> simp [fieldOf, hrx] at h
    · intro hS; exact absurd hS (c.notS hi (by simp [Instr.defs]) (by simp))
    · intro l h hl
      cases hrx : m.reg x with
      | obj => exact hI.refObj hrx hi (by simp [Instr.ops])
      | ptr l₀ =>
        simp only [fieldOf, hrx, Val.ptr.injEq] at h
        subst h
        obtain ⟨_, _, e, _⟩ := hI.refIn hrx (by simpa [Loc.inObj] using hl) hi (by simp [Instr.ops])
        cases e
      | junk => simp [fieldOf, hrx] at h
  | store a x =>
    show g.Inv S (match m.reg a with
      | .ptr l => m.put l (m.reg x)
      | _ => m)
    cases hra : m.reg a with
    | ptr l =>
      apply hI.put
      · intro hx
        have h := hI.refObj hx hi (by simp [Instr.ops])
        simp only [refOKv] at h
        rcases hI.named a h.2 with hj | ⟨a', ha', he⟩
        · rw [hra] at hj; cases hj
        · rw [hra] at he; cases he; exact ⟨a', ha', rfl⟩
      · intro a' hx ha'
        exact c.notStored (hI.ptrIn x a' hx ha') hi
      · intro l' hx hl'
        obtain ⟨a₀, x₀, e, ea⟩ := hI.refIn hx hl' hi (by simp [Instr.ops])
        simp only [Instr.store.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        subst ea
        rw [hra] at hx; cases hx; exact hl'
    | obj => exact hI
    | junk => exact hI
  | load a x =>
    show g.Inv S (m.set x (match m.reg a with
      | .ptr l => m.mem l
      | _ => .junk))
    apply hI.set (c.defNotGlobal hi (by simp [Instr.defs]))
    · intro h
      cases hra : m.reg a with
      | ptr l =>
        rw [hra] at h
        obtain ⟨a', ha', rfl⟩ := hI.memObj l h
        exact c.refCell hI hra ha' hi (by simp [Instr.ops])
      | _ => rw [hra] at h; cases h
    · intro a' h ha'
      cases hra : m.reg a with
      | ptr l => rw [hra] at h; exact (hI.memPtr l a' h ha').elim
      | _ => rw [hra] at h; cases h
    · intro hS; exact absurd hS (c.notS hi (by simp [Instr.defs]) (by simp))
    · intro l' h hl'
      cases hra : m.reg a with
      | ptr l =>
        rw [hra] at h
        obtain ⟨_, _, e, _⟩ := hI.refIn hra (hI.memIn l l' h hl') hi (by simp [Instr.ops])
        cases e
      | _ => rw [hra] at h; cases h
  | alloc a =>
    show g.Inv S (m.set a (.ptr (.cell a)))
    apply hI.set (c.defNotGlobal hi (by simp [Instr.defs]))
    · intro h; cases h
    · intro a' h ha'; cases h; exact ha'
    · intro hS; exact .inr ⟨a, hS, rfl⟩
    · intro l h hl; cases h; simp [Loc.inObj] at hl
  | close bs => exact c.close_step hi bs (fun _ h => h) m hI
  | other d ops =>
    show g.Inv S (m.set d (match ops[k]? with
      | some y => m.reg y
      | none => .junk))
    apply hI.set (c.defNotGlobal hi (by simp [Instr.defs]))
    · intro h
      cases hk : ops[k]? with
      | some y =>
        rw [hk] at h
        exact absurd (hI.refObj h hi (List.mem_of_getElem? hk)) (by simp [refOKv])
      | none => rw [hk] at h; cases h
    · intro a h ha
      cases hk : ops[k]? with
      | some y =>
        rw [hk] at h
        exact absurd (c.refCell hI h ha hi (List.mem_of_getElem? hk)) (by simp [refOKa])
      | none => rw [hk] at h; cases h
    · intro hS; exact absurd hS (c.notS hi (by simp [Instr.defs]) (by simp))
    · intro l h hl
      cases hk : ops[k]? with
      | some y =>
        rw [hk] at h
        obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi (List.mem_of_getElem? hk)
        cases e
      | none => rw [hk] at h; cases h

/-- The run starts in `Graph.Inv`. -/
theorem Graph.Ctx.init (c : g.Ctx v S) : g.Inv S (g.init v) := by
  obtain ⟨-, -, -, -, hvg⟩ := g.wf_facts c.wf
  have hvS := c.notV
  have r : ∀ x, (g.init v).reg x = if x = v then .obj else if x ∈ g.globals then .ptr (.cell x) else .junk :=
    fun _ => rfl
  refine ⟨fun x hx => ?_, fun l hl => ?_, fun y hy => ?_, fun y a hy ha => ?_, fun l a hl => ?_,
    fun y l hy hl => ?_, fun l l' hl => ?_, fun x hx => ?_⟩
  · rw [r] at hx
    split at hx
    · subst x; exact c.val
    · split at hx <;> cases hx
  · simp [Graph.init] at hl
  · rw [r]
    have hne : y ≠ v := fun e => hvS (e ▸ hy)
    simp [hne, c.notGlobal hy]
  · rw [r] at hy
    split at hy
    · cases hy
    · split at hy
      · cases hy; exact ha
      · cases hy
  · simp [Graph.init] at hl
  · rw [r] at hy
    split at hy
    · cases hy
    · split at hy
      · cases hy; simp [Loc.inObj] at hl
      · cases hy
  · simp [Graph.init] at hl
  · rw [r]
    have hne : x ≠ v := fun e => hvg (e ▸ hx)
    simp [hne, hx]

/-- Every run keeps `Graph.Inv`. -/
theorem Graph.Ctx.run (c : g.Ctx v S) : ∀ (t : List (Nat × Nat)) (m : Mach), g.Inv S m →
    g.Inv S (t.foldl (fun m s => m.exec1 (g.instrs.getD s.1 default) s.2) m)
  | [], _, hI => hI
  | s :: t, m, hI => by
    rw [List.foldl_cons]
    apply Graph.Ctx.run c t
    rw [List.getD_eq_getElem?_getD]
    cases h : g.instrs[s.1]? with
    | some ins => exact c.step hI (List.mem_of_getElem? h) s.2
    | none => exact hI

/-- A value that leads to `obj` holds it, points into it, or points to a
variable in `S`. -/
theorem Graph.Inv.reaches {m : Mach} (hI : g.Inv S m) {w : Val} (h : m.Reaches w) :
    w = .obj ∨ (∃ l, w = .ptr l ∧ l.inObj = true) ∨ ∃ a ∈ S, w = .ptr (.cell a) := by
  induction h with
  | obj => exact .inl rfl
  | inObj hl => exact .inr (.inl ⟨_, rfl, hl⟩)
  | @deref l _ ih =>
    rcases ih with h | ⟨l', h, hl⟩ | ⟨a, ha, h⟩
    · obtain ⟨a, ha, rfl⟩ := hI.memObj l h
      exact .inr (.inr ⟨a, ha, rfl⟩)
    · exact .inr (.inl ⟨l, rfl, hI.memIn l l' h hl⟩)
    · exact absurd ha (hI.memPtr l a h)

/-- At a point that keeps `Graph.Inv`, no instruction uses `obj`. -/
theorem Graph.Ctx.no_use (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {ins : Instr} (hi : ins ∈ g.instrs) : ¬ g.Uses m ins := by
  cases ins with
  | load a x =>
    rintro (h | ⟨l, h, hl⟩)
    · exact absurd (hI.refObj h hi (by simp [Instr.ops])) (by simp [refOKv])
    · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi (by simp [Instr.ops])
      cases e
  | call fn args =>
    rintro ⟨⟨y, hy, hr⟩, hn⟩
    rcases hI.reaches hr with h | ⟨l, h, hl⟩ | ⟨a, ha, h⟩
    · have hg := hI.refObj h hi hy
      simp only [refOKv, givenTx, Bool.and_eq_true, beq_iff_eq] at hg
      apply hn
      refine ⟨?_, hg.2⟩
      rw [hg.1]; simp [h]
    · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi hy
      cases e
    · exact absurd (c.refCell hI h ha hi hy) (by simp [refOKa])
  | _ => exact id

/-- When `scopeValueBound` says `v` is bound, and the variables the walk
read are plain, no instruction uses `obj` at any point of any run: each use
is a call given the transaction with `obj` its receiver (#209). -/
theorem Graph.bound_sound {g : Graph} {v : Nat} (hwf : g.wf v = true) (hp : g.plain v = true)
    (hb : g.valueBound .real v = some true) (t : List (Nat × Nat)) (ins : Instr) (hi : ins ∈ g.instrs) :
    ¬ g.Uses (g.exec v t) ins := by
  unfold valueBound at hb
  match hw : g.walk .real v, hb with
  | some (b, o, S), hb =>
    simp only [Option.map_some, reduceCtorEq, ite_false, Option.some.injEq, Bool.and_eq_true] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨hv, ha⟩ := walk_closed hw
    unfold plain at hp
    rw [hw] at hp
    have c : g.Ctx v S := ⟨hwf, hv, ha, List.all_eq_true.1 hp⟩
    exact c.no_use (c.run t _ c.init) hi

end Txbypass.Bound
