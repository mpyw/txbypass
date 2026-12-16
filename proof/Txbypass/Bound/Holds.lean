import Txbypass.Bound.Sound

/-!
# Each step keeps `Graph.Inv`, and no step uses `obj`

`Graph.Ctx.step`: every instruction keeps `Graph.Inv`. `Graph.Ctx.no_use`:
at a point that keeps it, no instruction uses `obj`. `Graph.bound_sound`
puts them together for every run.
-/

namespace Txbypass.Bound

variable {g : Graph} {v : Nat} {S : List Place}

theorem Graph.Ctx.defNotGlobal (c : g.Ctx v S) {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs) : y ∉ g.globals :=
  fun hg => (g.wf_facts c.wf).2.2.1 y (.inr (.inr hg)) (g.mem_defined hi hy)

theorem Graph.Ctx.freeNotGlobal (c : g.Ctx v S) {bs : List (Nat × Nat)} {p : Nat × Nat} (hi : Instr.close bs ∈ g.instrs)
    (hp : p ∈ bs) : p.2 ∉ g.globals :=
  fun hg => (g.wf_facts c.wf).2.2.2.1 p.2 (.inr hg) (g.mem_freeVars hi hp)

theorem Graph.Ctx.notS (c : g.Ctx v S) {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs) (hne : ∀ a, ins ≠ .alloc a) :
    Place.var y ∉ S := fun hS => hne y (c.defAlloc hS hi hy)

/-- One instruction defines a value. -/
theorem Graph.Ctx.defUnique (c : g.Ctx v S) {ins ins' : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hi' : ins' ∈ g.instrs)
    (hy : y ∈ ins.defs) (hy' : y ∈ ins'.defs) : ins = ins' :=
  nodup_flatMap_unique (g.wf_facts c.wf).1 hi hi' hy hy'

theorem Graph.Ctx.noAlloc (c : g.Ctx v S) {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs)
    (hne : ∀ a, ins ≠ .alloc a) : Instr.alloc y ∉ g.instrs :=
  fun h => hne y (c.defUnique hi h hy (by simp [Instr.defs]))

theorem Graph.Ctx.noField (c : g.Ctx v S) {ins : Instr} {y : Nat} (hi : ins ∈ g.instrs) (hy : y ∈ ins.defs)
    (hne : ∀ s a i, ins ≠ .field s a i) : ∀ s i, Instr.field s y i ∉ g.instrs :=
  fun s i h => hne s y i (c.defUnique hi h hy (by simp [Instr.defs]))

theorem Graph.Ctx.freeNotDefined (c : g.Ctx v S) {bs : List (Nat × Nat)} {p : Nat × Nat} (hi : Instr.close bs ∈ g.instrs)
    (hp : p ∈ bs) {ins : Instr} (hi' : ins ∈ g.instrs) : p.2 ∉ ins.defs :=
  fun hd => (g.wf_facts c.wf).2.2.1 p.2 (.inl (g.mem_freeVars hi hp)) (g.mem_defined hi' hd)

/-- `Graph.SetOK` for a value that is not bad, or holds `obj` and passes. -/
theorem Graph.setOK_plain {y : Nat} {w : Val} (hg : y ∉ g.globals)
    (hw : ¬ g.Bad S w ∨ (w = .obj ∧ g.valOK S y))
    (hagg : ∀ fs, w = .agg fs → ∀ i, (fs i).isAgg = false)
    (hN : Place.var y ∈ S → w = .junk ∨ ∃ a, Place.var a ∈ S ∧ w = .ptr (.cell a))
    (hA : Instr.alloc y ∈ g.instrs → w = .junk ∨ w = .ptr (.cell y))
    (hF : ∀ s i, Instr.field s y i ∈ g.instrs → Instr.alloc s ∈ g.instrs →
      w = .junk ∨ w = .ptr (.fld (.cell s) i)) : g.SetOK S y w := by
  have bad : g.Bad S w → w = .obj ∧ g.valOK S y := fun hb => hw.elim (fun h => absurd hb h) id
  refine ⟨hg, fun h => (bad (by rw [h]; trivial)).2, fun a h ha => ?_, hN, fun l h hl => ?_,
    fun s i h hs => ?_, fun s i h hs => ?_, fun fs h i => ?_, hA, hF⟩
  · have := (bad (by rw [h]; exact .inr (.inl ⟨a, ha, rfl⟩))).1; rw [h] at this; cases this
  · have := (bad (by rw [h]; exact .inl hl)).1; rw [h] at this; cases this
  · have := (bad (by rw [h]; exact .inr (.inr ⟨s, i, hs, .inl rfl⟩))).1; rw [h] at this; cases this
  · have := (bad (by rw [h]; exact .inr (.inr ⟨s, i, hs, .inr rfl⟩))).1; rw [h] at this; cases this
  · have hn : ∀ j, ¬ g.Bad S (fs j) := fun j hb => by
      have := (bad (by rw [h]; exact ⟨j, hb⟩)).1; rw [h] at this; cases this
    exact ⟨fun e => absurd (by rw [e]; trivial) (hn i), .inr (hn i), hagg fs h i⟩

/-- `Graph.PutOK` for a value that is not bad and no struct. -/
theorem Graph.putOK_plain {l : Loc} {w : Val} (hw : ¬ g.Bad S w) (hagg : w.isAgg = false) : g.PutOK S l w := by
  refine ⟨fun h => absurd (by rw [h]; trivial) hw, fun a h ha => hw (by rw [h]; exact .inr (.inl ⟨a, ha, rfl⟩)),
    fun l' h hl => absurd (by rw [h]; exact .inl hl) hw, fun s i h hs => hw (by rw [h]; exact .inr (.inr ⟨s, i, hs, .inl rfl⟩)),
    fun s i h hs => hw (by rw [h]; exact .inr (.inr ⟨s, i, hs, .inr rfl⟩)), hagg⟩

/-- A value copied from `z`, which the walk refuses to copy when it is bad. -/
theorem Graph.Ctx.copied (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {z : Nat} {ins : Instr} (hi : ins ∈ g.instrs)
    (ho : z ∈ ins.ops) (hrv : ¬ g.refOKv S z ins) (hra : ¬ g.refOKa S z ins) (hrs : ∀ s i, ¬ g.refOKs S s i ins)
    (hrn : ¬ g.refOKn S z ins) (hrc : ∀ i, ¬ g.refOKc S z i ins) (hst : ∀ a x, ins ≠ .store a x) :
    ¬ g.Bad S (m.reg z) ∧ ∀ fs, m.reg z = .agg fs → ∀ i, (fs i).isAgg = false := by
  refine ⟨fun hb => ?_, fun fs h i => (hI.agg z fs h i).2.2⟩
  rcases hI.badReg hb with h | ⟨l, h, hl⟩ | ⟨a, ha, h⟩ | ⟨s, i, hs, h⟩ | ⟨s, i, hs, h⟩ | ⟨fs, i, h, hf⟩
  · exact hrv (hI.refObj h hi ho)
  · obtain ⟨a, x, e, -⟩ := hI.refIn h hl hi ho; exact hst a x e
  · exact hra (c.refCell hI h ha hi ho)
  · exact hrs s i (c.refSt hI h hs hi ho)
  · exact hrn (c.refName hI h hs hi ho)
  · exact hrc i (hI.refAgg h hf hi ho)

theorem Graph.Ctx.close_step (c : g.Ctx v S) {bs : List (Nat × Nat)} (hi : Instr.close bs ∈ g.instrs) :
    ∀ bs' : List (Nat × Nat), (∀ p ∈ bs', p ∈ bs) → ∀ m : Mach, g.Inv S m →
      g.Inv S (bs'.foldl (fun m p => m.set p.2 (m.reg p.1)) m)
  | [], _, _, hI => hI
  | p :: bs', hsub, m, hI => by
    rw [List.foldl_cons]
    have hp := hsub p List.mem_cons_self
    have ho : p.1 ∈ (Instr.close bs).ops := List.mem_map.2 ⟨p, hp, rfl⟩
    refine Graph.Ctx.close_step c hi bs' (fun q hq => hsub q (List.mem_cons_of_mem _ hq)) _ ?_
    apply hI.set
    have hA : Instr.alloc p.2 ∉ g.instrs := fun h => c.freeNotDefined hi hp h (by simp [Instr.defs])
    have hF : ∀ s i, Instr.field s p.2 i ∉ g.instrs := fun s i h => c.freeNotDefined hi hp h (by simp [Instr.defs])
    have hN : Place.var p.2 ∈ S → m.reg p.1 = .junk ∨ ∃ a, Place.var a ∈ S ∧ m.reg p.1 = .ptr (.cell a) :=
      fun hS => hI.named p.1 (c.binderIn hS hi hp)
    by_cases hb : g.Bad S (m.reg p.1)
    · rcases hI.badReg hb with h | ⟨l, h, hl⟩ | ⟨a, ha, h⟩ | ⟨s, i, hs, h⟩ | ⟨s, i, hs, h⟩ | ⟨fs, i, h, hf⟩
      · exact absurd (hI.refObj h hi ho) (by simp [refOKv])
      · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi ho; cases e
      · have hfv : Place.var p.2 ∈ S :=
          c.refCell hI h ha hi ho p.2 (freeOf_of_mem ((g.wf_facts c.wf).2.1 bs hi).1 hp)
        refine ⟨c.freeNotGlobal hi hp, ?_, fun _ _ _ => hfv, hN, ?_, ?_, ?_, ?_, fun h' => absurd h' hA,
          fun s i h' => absurd h' (hF s i)⟩
        · intro e; rw [h] at e; cases e
        · intro l e hl; rw [h] at e; cases e; simp [Loc.inObj] at hl
        · intro s i e hs; rw [h] at e; cases e; exact absurd (c.refSt hI h hs hi ho) (by simp [refOKs])
        · intro s i e _; rw [h] at e; cases e
        · intro fs e; rw [h] at e; cases e
      · exact absurd (c.refSt hI h hs hi ho) (by simp [refOKs])
      · exact absurd (c.refName hI h hs hi ho) (by simp [refOKn])
      · exact absurd (hI.refAgg h hf hi ho) (by simp [refOKc])
    · exact g.setOK_plain (c.freeNotGlobal hi hp) (.inl hb) (fun fs h i => (hI.agg _ fs h i).2.2) hN
        (fun h' => absurd h' hA) (fun s i h' => absurd h' (hF s i))

/-- A field address of a value: the field of what it points to, a field
address of a variable in `S` or of a struct value being refused. -/
theorem Graph.Ctx.field_step (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {x f i : Nat}
    (hi : Instr.field x f i ∈ g.instrs) : g.SetOK S f (fieldOf (m.reg x) i) := by
  have ho : x ∈ (Instr.field x f i).ops := by simp [Instr.ops]
  have hd : f ∈ (Instr.field x f i).defs := by simp [Instr.defs]
  have hg := c.defNotGlobal hi hd
  have hS := c.notS hi hd (by simp)
  have hA := c.noAlloc hi hd (by simp)
    -- a field instruction that defines `f` is this one
  have same : ∀ s j, Instr.field s f j ∈ g.instrs → s = x ∧ j = i := fun s j h => by
    have := c.defUnique h hi (by simp [Instr.defs]) hd
    simp only [Instr.field.injEq] at this
    exact ⟨this.1, this.2.2⟩
  by_cases hb : g.Bad S (m.reg x)
  · rcases hI.badReg hb with h | ⟨l, h, hl⟩ | ⟨a, ha, h⟩ | ⟨s, j, hs, h⟩ | ⟨s, j, hs, h⟩ | ⟨fs, j, h, hf⟩
    · rw [h]
      have hso : g.storesOnly f = true := hI.refObj h hi ho
      refine ⟨hg, fun e => (by cases e), fun a e => (by cases e), fun h => absurd h hS, fun l e _ => hso, fun s j e => (by cases e),
        fun s j e => (by cases e), fun fs e => (by cases e), fun h' => absurd h' hA, fun s j h' ha => ?_⟩
      obtain ⟨rfl, rfl⟩ := same s j h'
      rcases hI.allocReg s ha with e | e <;> rw [h] at e <;> cases e
    · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi ho; cases e
    · exact absurd (c.refCell hI h ha hi ho) (by simp [refOKa])
    · have e := hI.stPtr x s j h hs
      subst e
      rw [h]
      refine ⟨hg, fun e => (by cases e), fun a e => (by cases e), fun h => absurd h hS, ?_, fun s j e => (by cases e), ?_,
        fun fs e => (by cases e), fun h' => absurd h' hA, ?_⟩
      · intro l e hl; cases e; simp [Loc.inObj] at hl
      · intro s' j' e _; simp only [fieldOf, Val.ptr.injEq, Loc.fld.injEq, Loc.cell.injEq] at e
        obtain ⟨rfl, rfl⟩ := e; exact hi
      · intro s' j' h' _
        obtain ⟨rfl, rfl⟩ := same s' j' h'
        exact .inr rfl
    · exact absurd (c.refName hI h hs hi ho) (by simp [refOKn])
    · rw [h]
      exact g.setOK_plain hg (.inl (by simp [fieldOf, Graph.Bad])) (fun _ e => (by cases e)) (fun h => absurd h hS)
        (fun h' => absurd h' hA) (fun _ _ _ _ => .inl rfl)
  · cases hrx : m.reg x with
    | ptr l =>
      rw [hrx] at hb
      refine g.setOK_plain hg (.inl ?_) (fun _ e => by cases e) (fun h => absurd h hS) (fun h' => absurd h' hA) ?_
      · intro hb'
        apply hb
        rcases hb' with h | ⟨a, _, e⟩ | ⟨s, j, hs, e | e⟩
        · exact .inl (by simpa [Loc.inObj] using h)
        · cases e
        · cases e
        · simp only [Loc.fld.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact .inr (.inr ⟨_, _, hs, .inl rfl⟩)
      · intro s j h' ha
        obtain ⟨rfl, rfl⟩ := same s j h'
        rcases hI.allocReg s ha with e | e <;> rw [hrx] at e <;> cases e
        exact .inr rfl
    | obj => exact absurd (by rw [hrx]; trivial) hb
    | agg fs =>
      exact g.setOK_plain hg (.inl (by simp [fieldOf, Graph.Bad])) (fun _ e => (by cases e)) (fun h => absurd h hS)
        (fun h' => absurd h' hA) (fun _ _ _ _ => .inl rfl)
    | junk =>
      exact g.setOK_plain hg (.inl (by simp [fieldOf, Graph.Bad])) (fun _ e => (by cases e)) (fun h => absurd h hS)
        (fun h' => absurd h' hA) (fun _ _ _ _ => .inl rfl)

/-- A store keeps `Graph.Inv`. -/
theorem Graph.Ctx.store_step (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {a x : Nat}
    (hi : Instr.store a x ∈ g.instrs) : g.Inv S (m.exec1 (.store a x) 0) := by
  have hox : x ∈ (Instr.store a x).ops := by simp [Instr.ops]
  show g.Inv S (match m.reg a with
    | .ptr l => m.write l (m.reg x)
    | _ => m)
  cases hra : m.reg a with
  | ptr l =>
    show g.Inv S (m.write l (m.reg x))
    cases hrx : m.reg x with
    | agg fs =>
      apply hI.putFields
      intro j
      rcases (hI.agg x fs hrx j).2.1 with e | hn
      · have hc := hI.refAgg hrx e hi hox
        simp only [refOKc, true_and] at hc
        obtain ⟨hal, hS⟩ := hc
        have hl : l = .cell a := by
          rcases hI.allocReg a hal with e' | e' <;> rw [hra] at e' <;> cases e'; rfl
        subst hl
        rw [e]
        exact ⟨fun _ => .inr ⟨a, j, hS, rfl⟩, fun _ e => (by cases e), fun _ e => (by cases e),
          fun _ _ e => (by cases e), fun _ _ e => (by cases e), rfl⟩
      · exact g.putOK_plain hn (hI.agg x fs hrx j).2.2
    | obj =>
      apply hI.put
      have h := hI.refObj hrx hi hox
      simp only [refOKv, true_and] at h
      refine ⟨fun _ => ?_, fun _ e => (by cases e), fun _ e => (by cases e), fun _ _ e => (by cases e),
        fun _ _ e => (by cases e), rfl⟩
      rcases h with ⟨r, hr, hrS⟩ | ⟨-, s, i, hfa, hS⟩
      · rcases hI.named a (c.rootIn hr hrS) with hj | ⟨a', ha', he⟩
        · rw [hra] at hj; cases hj
        · rw [hra] at he; cases he; exact .inl ⟨a', ha', rfl⟩
      · obtain ⟨hf, hal⟩ := g.fieldAt_some hfa
        rcases hI.fieldReg s a i hf hal with e | e <;> rw [hra] at e <;> cases e
        exact .inr ⟨s, i, hS, rfl⟩
    | ptr l' =>
      apply hI.put
      by_cases hb : g.Bad S (m.reg x)
      · rcases hI.badReg hb with h | ⟨l₀, h, hl⟩ | ⟨a', ha', h⟩ | ⟨s, j, hs, h⟩ | ⟨s, j, hs, h⟩ | ⟨fs, j, h, hf⟩ <;>
          rw [hrx] at h <;> cases h
        · obtain ⟨a₀, x₀, e, ea⟩ := hI.refIn hrx hl hi hox
          simp only [Instr.store.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          subst ea
          rw [hra] at hrx; cases hrx
          refine ⟨fun e => (by cases e), fun a e => ?_, fun _ e _ => ?_, fun s i e => ?_, fun s i e => ?_, rfl⟩
          · cases e; simp [Loc.inObj] at hl
          · cases e; exact hl
          · cases e; simp [Loc.inObj] at hl
          · cases e; simp [Loc.inObj] at hl
        · exact absurd hi (c.notStored (hI.ptrIn x a' hrx ha'))
        · have e := hI.stPtr x s j hrx hs
          subst e
          exact absurd (c.refSt hI hrx hs hi hox) (by simp [refOKs])
        · exact absurd (c.refName hI hrx hs hi hox) (by simp [refOKn])
      · exact g.putOK_plain (by rw [← hrx]; exact hb) rfl
    | junk => exact hI.put (g.putOK_plain (by simp [Graph.Bad]) rfl)
  | obj => exact hI
  | agg _ => exact hI
  | junk => exact hI

/-- Every instruction keeps `Graph.Inv`. -/
theorem Graph.Ctx.step (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {ins : Instr} (hi : ins ∈ g.instrs) (k : Nat) :
    g.Inv S (m.exec1 ins k) := by
  cases ins with
  | debug _ => exact hI
  | call _ _ => exact hI
  | field x f i => exact hI.set (c.field_step hI hi)
  | store a x => exact c.store_step hI hi
  | load a x =>
    show g.Inv S (m.set x (match m.reg a with
      | .ptr l => m.mem l
      | _ => .junk))
    have ho : a ∈ (Instr.load a x).ops := by simp [Instr.ops]
    have hd : x ∈ (Instr.load a x).defs := by simp [Instr.defs]
    have hg := c.defNotGlobal hi hd
    have hS := c.notS hi hd (by simp)
    have hA := c.noAlloc hi hd (by simp)
    have hF := c.noField hi hd (by simp)
    apply hI.set
    cases hra : m.reg a with
    | ptr l =>
      dsimp only
      by_cases hb : g.Bad S (m.mem l)
      · rcases hI.badMem hb with e | ⟨l', _, _, hl⟩
        · have hv : g.valOK S x := by
            rcases hI.memObj l e with ⟨a', ha', rfl⟩ | ⟨s, i, hs, rfl⟩
            · exact c.refCell hI hra ha' hi ho
            · exact c.refName hI hra hs hi ho
          rw [e]
          exact g.setOK_plain hg (.inr ⟨rfl, hv⟩) (fun _ e => by cases e) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
        · obtain ⟨_, _, e, _⟩ := hI.refIn hra hl hi ho; cases e
      · exact g.setOK_plain hg (.inl hb) (fun fs e => by have := hI.memAgg l; rw [e] at this; cases this) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
    | _ => exact g.setOK_plain hg (.inl (by simp [Graph.Bad])) (fun _ e => by cases e) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
  | alloc a =>
    show g.Inv S (m.set a (.ptr (.cell a)))
    have hd : a ∈ (Instr.alloc a).defs := by simp [Instr.defs]
    apply hI.set
    refine ⟨c.defNotGlobal hi hd, fun e => (by cases e), fun a' e ha' => (by cases e; exact ha'),
      fun hS => .inr ⟨a, hS, rfl⟩, fun l e hl => (by cases e; simp [Loc.inObj] at hl),
      fun s i e _ => (by cases e; rfl), fun s i e => (by cases e), fun fs e => (by cases e),
      fun _ => .inr rfl, fun s i h _ => ?_⟩
    have := c.defUnique h hi (by simp [Instr.defs]) hd
    cases this
  | close bs => exact c.close_step hi bs (fun _ h => h) m hI
  | copy a x =>
    show g.Inv S (m.set x (match m.reg a with
      | .ptr l => .agg fun i => m.mem (.fld l i)
      | _ => .junk))
    have ho : a ∈ (Instr.copy a x).ops := by simp [Instr.ops]
    have hd : x ∈ (Instr.copy a x).defs := by simp [Instr.defs]
    have hg := c.defNotGlobal hi hd
    have hS := c.notS hi hd (by simp)
    have hA := c.noAlloc hi hd (by simp)
    have hF := c.noField hi hd (by simp)
    apply hI.set
    cases hra : m.reg a with
    | ptr l =>
      dsimp only
      -- each field is `obj`, for a field the walk read, or not bad
      have comp : ∀ j, m.mem (.fld l j) = .obj ∨ ¬ g.Bad S (m.mem (.fld l j)) := fun j => by
        by_cases hb : g.Bad S (m.mem (.fld l j))
        · rcases hI.badMem hb with e | ⟨l', _, _, hl⟩
          · exact .inl e
          · obtain ⟨_, _, e, _⟩ := hI.refIn hra (by simpa [Loc.inObj] using hl) hi ho; cases e
        · exact .inr hb
      by_cases hb : g.Bad S (.ptr l)
      · rcases hb with hl | ⟨a', ha', rfl⟩ | ⟨s, i, hs, rfl | rfl⟩
        · obtain ⟨_, _, e, _⟩ := hI.refIn hra hl hi ho; cases e
        · exact absurd (c.refCell hI hra ha' hi ho) (by simp [refOKa])
        · refine ⟨hg, fun e => (by cases e), fun a e => (by cases e), fun h => absurd h hS, fun l e => (by cases e),
            fun s i e => (by cases e), fun s i e => (by cases e), fun fs e j => ?_, fun h => absurd h hA, fun s i h _ => absurd h (hF s i)⟩
          cases e
          refine ⟨fun e => ?_, comp j, by have := hI.memAgg (.fld (.cell s) j); exact this⟩
          rcases hI.memObj _ e with ⟨_, _, e'⟩ | ⟨s', j', hs', e'⟩
          · cases e'
          · simp only [Loc.fld.injEq, Loc.cell.injEq] at e'
            obtain ⟨rfl, rfl⟩ := e'
            exact c.refSt hI hra hs' hi ho
        · exact absurd (c.refName hI hra hs hi ho) (by simp [refOKn])
      · have hn : ∀ j, ¬ g.Bad S (m.mem (.fld l j)) := fun j hb' => by
          rcases comp j with e | h
          · rcases hI.memObj _ e with ⟨_, _, e'⟩ | ⟨s', j', hs', e'⟩
            · cases e'
            · simp only [Loc.fld.injEq] at e'
              obtain ⟨rfl, rfl⟩ := e'
              exact hb (.inr (.inr ⟨_, _, hs', .inl rfl⟩))
          · exact h hb'
        exact g.setOK_plain hg (.inl fun ⟨j, h⟩ => hn j h)
          (fun fs e j => by cases e; exact hI.memAgg _) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
    | _ => exact g.setOK_plain hg (.inl (by simp [Graph.Bad])) (fun _ e => by cases e) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
  | ext x f i =>
    show g.Inv S (m.set f (match m.reg x with
      | .agg fs => fs i
      | _ => .junk))
    have ho : x ∈ (Instr.ext x f i).ops := by simp [Instr.ops]
    have hd : f ∈ (Instr.ext x f i).defs := by simp [Instr.defs]
    have hg := c.defNotGlobal hi hd
    have hS := c.notS hi hd (by simp)
    have hA := c.noAlloc hi hd (by simp)
    have hF := c.noField hi hd (by simp)
    apply hI.set
    cases hrx : m.reg x with
    | agg fs =>
      dsimp only
      have hagg : ∀ fs', fs i = .agg fs' → ∀ j, (fs' j).isAgg = false := fun fs' e => by
        have := (hI.agg x fs hrx i).2.2; rw [e] at this; cases this
      rcases (hI.agg x fs hrx i).2.1 with e | hn
      · have hv : g.valOK S f := (hI.refAgg hrx e hi ho) rfl
        exact g.setOK_plain hg (.inr ⟨e, hv⟩) hagg (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
      · exact g.setOK_plain hg (.inl hn) hagg (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
    | _ => exact g.setOK_plain hg (.inl (by simp [Graph.Bad])) (fun _ e => by cases e) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
  | other d ops =>
    show g.Inv S (m.set d (match ops[k]? with
      | some y => m.reg y
      | none => .junk))
    have hd : d ∈ (Instr.other d ops).defs := by simp [Instr.defs]
    have hg := c.defNotGlobal hi hd
    have hS := c.notS hi hd (by simp)
    have hA := c.noAlloc hi hd (by simp)
    have hF := c.noField hi hd (by simp)
    apply hI.set
    cases hk : ops[k]? with
    | some y =>
      dsimp only
      have ho : y ∈ (Instr.other d ops).ops := List.mem_of_getElem? hk
      obtain ⟨hb, hagg⟩ := c.copied hI hi ho (by simp [refOKv]) (by simp [refOKa]) (by simp [refOKs])
        (by simp [refOKn]) (by simp [refOKc]) (by simp)
      exact g.setOK_plain hg (.inl hb) hagg (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))
    | none => exact g.setOK_plain hg (.inl (by simp [Graph.Bad])) (fun _ e => by cases e) (fun h => absurd h hS) (fun h => absurd h hA) (fun s i h _ => absurd h (hF s i))

/-- The run starts in `Graph.Inv`. -/
theorem Graph.Ctx.init (c : g.Ctx v S) : g.Inv S (g.init v) := by
  obtain ⟨-, -, hdf, -, hvg⟩ := g.wf_facts c.wf
  have hvS := c.notV
  have r : ∀ x, (g.init v).reg x = if x = v then .obj else if x ∈ g.globals then .ptr (.cell x) else .junk :=
    fun _ => rfl
  -- a value an instruction defines starts with nothing
  have defJunk : ∀ ins y, ins ∈ g.instrs → y ∈ ins.defs → (g.init v).reg y = .junk := fun ins y hi hy => by
    have hd := g.mem_defined hi hy
    rw [r]
    have hne : y ≠ v := fun e => hdf v (.inr (.inl rfl)) (e ▸ hd)
    have hng : y ∉ g.globals := fun hg => hdf y (.inr (.inr hg)) hd
    simp [hne, hng]
  refine ⟨fun x hx => ?_, fun l hl => ?_, fun y hy => ?_, fun y a hy ha => ?_, fun l a hl => ?_,
    fun y l hy hl => ?_, fun l l' hl => ?_, fun x hx => ?_, fun y s i hy _ => ?_, fun l s i hl => ?_,
    fun y s i hy _ => ?_, fun l s i hl => ?_, fun y fs hy => ?_, fun l => rfl,
    fun s hs => .inl (defJunk _ _ hs (by simp [Instr.defs])),
    fun s a i hf _ => .inl (defJunk _ _ hf (by simp [Instr.defs]))⟩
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
  · rw [r] at hy
    split at hy
    · cases hy
    · split at hy
      · cases hy; rfl
      · cases hy
  · simp [Graph.init] at hl
  · rw [r] at hy
    split at hy
    · cases hy
    · split at hy <;> cases hy
  · simp [Graph.init] at hl
  · rw [r] at hy
    split at hy
    · cases hy
    · split at hy <;> cases hy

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

/-- A value that leads to `obj` is bad. -/
theorem Graph.Inv.bad {m : Mach} (hI : g.Inv S m) {w : Val} (h : m.Reaches w) : g.Bad S w := by
  induction h with
  | obj => trivial
  | inObj hl => exact .inl hl
  | @deref l _ ih =>
    rcases hI.badMem ih with e | ⟨_, _, _, hl⟩
    · rcases hI.memObj l e with ⟨a, ha, rfl⟩ | ⟨s, i, hs, rfl⟩
      · exact .inr (.inl ⟨a, ha, rfl⟩)
      · exact .inr (.inr ⟨s, i, hs, .inr rfl⟩)
    · exact .inl hl
  | @fld l i _ ih =>
    rcases hI.badMem ih with e | ⟨_, _, _, hl⟩
    · rcases hI.memObj _ e with ⟨a, ha, e'⟩ | ⟨s, j, hs, e'⟩
      · cases e'
      · simp only [Loc.fld.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        exact .inr (.inr ⟨_, _, hs, .inl rfl⟩)
    · exact .inl (by simpa [Loc.inObj] using hl)
  | agg _ ih => exact ⟨_, ih⟩

/-- A struct variable that leads to `obj`, and is no variable the walk
read, has a field that holds it. -/
theorem Graph.Inv.holdsSt {m : Mach} (hI : g.Inv S m) {s : Nat} (hs : Place.var s ∉ S)
    (h : m.Reaches (.ptr (.cell s))) : ∃ i, m.mem (.fld (.cell s) i) = .obj := by
  cases h with
  | inObj hl => simp [Loc.inObj] at hl
  | deref h =>
    rcases hI.badMem (hI.bad h) with e | ⟨_, _, _, hl⟩
    · rcases hI.memObj _ e with ⟨a, ha, e'⟩ | ⟨_, _, _, e'⟩
      · cases e'; exact absurd ha hs
      · cases e'
    · simp [Loc.inObj] at hl
  | fld h =>
    rcases hI.badMem (hI.bad h) with e | ⟨_, _, _, hl⟩
    · exact ⟨_, e⟩
    · simp [Loc.inObj] at hl

theorem Graph.givenTx_head {x : Nat} {args : List Nat} (h : g.givenTx x args = true) :
    args.head? = some x ∧ args.tail.any (fun y => decide (y ∈ g.txs)) = true := by
  simp only [givenTx, Bool.and_eq_true, beq_iff_eq] at h
  exact h

/-- At a point that keeps `Graph.Inv`, no instruction uses `obj`. -/
theorem Graph.Ctx.no_use (c : g.Ctx v S) {m : Mach} (hI : g.Inv S m) {ins : Instr} (hi : ins ∈ g.instrs) : ¬ g.Uses m ins := by
  cases ins with
  | load a x =>
    rintro (h | ⟨l, h, hl⟩)
    · exact absurd (hI.refObj h hi (by simp [Instr.ops])) (by simp [refOKv])
    · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi (by simp [Instr.ops])
      cases e
  | copy a x =>
    rintro (h | ⟨l, h, hl⟩)
    · exact absurd (hI.refObj h hi (by simp [Instr.ops])) (by simp [refOKv])
    · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi (by simp [Instr.ops])
      cases e
  | call fn args =>
    rintro ⟨⟨y, hy, hr⟩, hn⟩
    apply hn
    rcases hI.badReg (hI.bad hr) with h | ⟨l, h, hl⟩ | ⟨a, ha, h⟩ | ⟨s, i, hs, h⟩ | ⟨s, i, hs, h⟩ | ⟨fs, i, h, hf⟩
    · obtain ⟨e, ht⟩ := g.givenTx_head (hI.refObj h hi hy)
      exact ⟨⟨y, e, .inl h⟩, ht⟩
    · obtain ⟨_, _, e, _⟩ := hI.refIn h hl hi hy
      cases e
    · exact absurd (c.refCell hI h ha hi hy) (by simp [refOKa])
    · by_cases hvs : Place.var s ∈ S
      · exact absurd (c.refCell hI h hvs hi hy) (by simp [refOKa])
      · have e := hI.stPtr y s i h hs
        subst e
        obtain ⟨e, ht⟩ := g.givenTx_head (c.refSt hI h hs hi hy)
        obtain ⟨j, hj⟩ := hI.holdsSt hvs (h ▸ hr)
        exact ⟨⟨y, e, .inr (.inl ⟨_, j, h, hj⟩)⟩, ht⟩
    · exact absurd (c.refName hI h hs hi hy) (by simp [refOKn])
    · obtain ⟨e, ht⟩ := g.givenTx_head (hI.refAgg h hf hi hy)
      exact ⟨⟨y, e, .inr (.inr ⟨fs, i, h, hf⟩)⟩, ht⟩
  | _ => exact id

/-- When `scopeValueBound` says `v` is bound, no instruction uses `obj` at
any point of any run: each use is a call given the transaction with `obj`,
or a struct with a field that holds it, its receiver (#209, #258). -/
theorem Graph.bound_sound {g : Graph} {v : Nat} (hwf : g.wf v = true)
    (hb : g.valueBound .real v = some true) (t : List (Nat × Nat)) (ins : Instr) (hi : ins ∈ g.instrs) :
    ¬ g.Uses (g.exec v t) ins := by
  unfold valueBound at hb
  match hw : g.walk .real v, hb with
  | some (b, o, S), hb =>
    simp only [Option.map_some, reduceCtorEq, ite_false, Option.some.injEq, Bool.and_eq_true] at hb
    obtain ⟨-, rfl⟩ := hb
    obtain ⟨hv, ha⟩ := walk_closed hw
    have c : g.Ctx v S := ⟨hwf, hv, fun a h => (ha (.var a) h).1, walk_plain hwf hw, fun s i h => ha (.fld s i) h⟩
    exact c.no_use (c.run t _ c.init) hi

end Txbypass.Bound
