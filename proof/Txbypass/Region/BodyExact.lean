import Txbypass.Region.Body

/-!
# Each way out of the body, against the runs of the loop
-/

namespace Txbypass.Region


/-- No event of `t` is the begin or a failed edge. -/
def Body.NoBegin (t : List Ev) : Prop := ∀ e ∈ t, e ≠ .ins .begin ∧ e ≠ .edge true

theorem Body.NoBegin.append {t u : List Ev} (ht : NoBegin t) (hu : NoBegin u) : NoBegin (t ++ u) :=
  fun e he => (List.mem_append.1 he).elim (ht e) (hu e)

theorem Body.lt_of_instr {g : Graph} {b : Nat} {i : Instr} (h : i ∈ (g.blk b).instrs) : b < g.n := by
  rcases Nat.lt_or_ge b g.n with hb | hb
  · exact hb
  · rw [Graph.blk_of_ge hb] at h
    simp [Graph.default_block] at h

theorem Body.noBegin_instrs {bd : Body} (hwf : bd.wf = true) (b : Nat) :
    NoBegin ((bd.g.blk b).instrs.map .ins) := by
  intro e he
  simp only [List.mem_map] at he
  obtain ⟨i, hi, rfl⟩ := he
  refine ⟨fun h => ?_, fun h => by cases h⟩
  cases h
  exact (wf_block hwf (lt_of_instr hi)).1 hi

theorem Body.failedEdge_false {bd : Body} (hwf : bd.wf = true) (p q : Nat) : bd.g.failedEdge p q = false := by
  unfold Graph.failedEdge
  rcases Nat.lt_or_ge p bd.g.n with hp | hp
  · rw [(wf_block hwf hp).2.1]
  · rw [Graph.blk_of_ge hp]; rfl

theorem Body.noBegin_walk {bd : Body} (hwf : bd.wf = true) {b : Nat} {t : List Ev}
    (hw : Walk bd.g b t) : NoBegin t := by
  induction hw with
  | entry => intro e he; simp at he
  | @next p q t _ _ _ ih =>
    refine (ih.append (noBegin_instrs hwf p)).append ?_
    intro e he
    simp only [List.mem_singleton] at he
    subst he
    rw [failedEdge_false hwf]
    constructor <;> intro h <;> cases h

theorem Body.noBegin_iters {bd : Body} (hwf : bd.wf = true) {t : List Ev} (h : Iters bd t) : NoBegin t := by
  induction h with
  | nil => intro e he; simp at he
  | next _ hw _ ih => exact (ih.append (noBegin_walk hwf hw)).append (noBegin_instrs hwf _)

/-- With no begin and no failed edge, a run where `err` does not hold the
begin's error goes on through `t`, and `err` still does not hold it. The
transaction is open after `t` exactly when it was before and nothing in `t`
ends it. -/
theorem Body.after_noBegin {t : List Ev} (h : NoBegin t) {r : Run} (hr : r.holds = false) :
    r.after t = some ⟨r.isOpen && !decide (Ev.ins .ends ∈ t), false⟩ := by
  induction t generalizing r with
  | nil => rcases r with ⟨_ | _, _⟩ <;> simp_all [Run.after]
  | cons e t ih =>
    have ht : NoBegin t := fun x hx => h x (by simp [hx])
    have he := h e (by simp)
    rcases r with ⟨o, hd⟩
    simp only at hr
    subst hr
    rcases e with ⟨_ | _ | _ | _ | _ | _⟩ | ⟨_ | _⟩
    · exact absurd rfl he.1
    · simp only [Run.after, Ev.run, ite_false, Bool.false_eq_true]
      rw [ih ht (r := ⟨_, false⟩) rfl]
      by_cases hm : Ev.ins .ends ∈ t <;> simp [hm]
    · simp only [Run.after, Ev.run, ite_false, Bool.false_eq_true]
      rw [ih ht (r := ⟨_, false⟩) rfl]
      by_cases hm : Ev.ins .ends ∈ t <;> simp [hm]
    · simp only [Run.after, Ev.run, ite_false, Bool.false_eq_true]
      rw [ih ht (r := ⟨_, false⟩) rfl]
      by_cases hm : Ev.ins .ends ∈ t <;> simp [hm]
    · simp only [Run.after, Ev.run, ite_false, Bool.false_eq_true]
      rw [ih ht (r := ⟨_, false⟩) rfl]
      by_cases hm : Ev.ins .ends ∈ t <;> simp [hm]
    · simp only [Run.after, Ev.run, ite_false, Bool.false_eq_true]
      rw [ih ht (r := ⟨_, false⟩) rfl]
      by_cases hm : Ev.ins .ends ∈ t <;> simp [hm]
    · simp only [Run.after, Ev.run, ite_false, Bool.false_eq_true]
      rw [ih ht (r := ⟨_, false⟩) rfl]
      by_cases hm : Ev.ins .ends ∈ t <;> simp [hm]
    · exact absurd rfl he.2

/-- With no begin and no failed edge, every path takes part, and the
transaction open at the start of `t` is closed after it exactly when
something in `t` ends it. -/
theorem Body.notOpens_iff {t : List Ev} (h : NoBegin t) : ¬ Opens .inside t ↔ Ev.ins .ends ∈ t := by
  have := after_noBegin h (r := ⟨true, false⟩) rfl
  simp only [Opens, Run.inside, this]
  by_cases he : Ev.ins .ends ∈ t <;> simp [he]

theorem Body.takes_noBegin {t : List Ev} (h : NoBegin t) (r₀ : Run) (hr : r₀.holds = false) :
    Takes r₀ t := by
  simp [Takes, after_noBegin h hr]

/-- The last instruction of a block that returns is its `Return`, which the
rule does not read. -/
theorem Body.eval_exit {bd : Body} (hwf : bd.wf = true) {r : Nat} (hr : bd.exitOf r ≠ .none)
    (s : State) (u : List Ev) :
    0 < (bd.g.blk r).instrs.length ∧
    evalT s (u ++ (bd.g.blk r).instrs.map .ins) =
      evalT s (u ++ ((bd.g.blk r).instrs.take ((bd.g.blk r).instrs.length - 1)).map .ins) := by
  have hl := ((wf_block hwf (lt_of_exit hwf hr)).2.2.2.1 hr).2
  have hne : (bd.g.blk r).instrs ≠ [] := by intro h; rw [h] at hl; simp at hl
  have hsplit := List.dropLast_concat_getLast hne
  rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
  refine ⟨List.length_pos_iff.2 hne, ?_⟩
  rw [← List.dropLast_eq_take]
  conv => lhs; rw [← hsplit]
  rw [hl, List.map_append, ← List.append_assoc, evalT_append (t := u ++ _)]
  cases evalT s (u ++ List.map Ev.ins (bd.g.blk r).instrs.dropLast) <;> rfl

/-- The state of a run of the loop: open where nothing in it ends the
transaction, closed otherwise. -/
theorem Body.iters_eval {bd : Body} (hwf : bd.wf = true) {t : List Ev} (h : Iters bd t) :
    evalT (.opened false) t = if Ev.ins .ends ∈ t then .closed false false else .opened false := by
  have := evalT_of .inside t
  rw [after_noBegin (noBegin_iters hwf h) rfl] at this
  rw [show State.opened false = State.of (some .inside) from rfl, this]
  by_cases he : Ev.ins .ends ∈ t <;> simp [he, State.of, Run.inside]

/-- With no iteration that returns true closed, every run of the loop leaves
the transaction open. -/
theorem Body.iters_open {bd : Body} (hwf : bd.wf = true) (he : bd.endsIteration = false) {t : List Ev}
    (h : Iters bd t) : Ev.ins .ends ∉ t := by
  induction h with
  | nil => simp
  | @next t u r hit hw hx ih =>
    have hxn : bd.exitOf r ≠ .none := by rw [hx]; decide
    obtain ⟨hpos, _⟩ := eval_exit hwf hxn (.opened false) u
    intro hm
    have hl := ((wf_block hwf (lt_of_exit hwf hxn)).2.2.2.1 hxn).2
    have hm' : Ev.ins .ends ∈ u ++ ((bd.g.blk r).instrs.take ((bd.g.blk r).instrs.length - 1)).map .ins := by
      rcases List.mem_append.1 hm with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact absurd hm ih
        · exact List.mem_append_left _ hm
      · simp only [List.mem_map] at hm
        obtain ⟨i, hi, hie⟩ := hm
        cases hie
        refine List.mem_append.2 (.inr (List.mem_map.2 ⟨.ends, ?_, rfl⟩))
        have hne : (bd.g.blk r).instrs ≠ [] := by intro h; rw [h] at hl; simp at hl
        rw [← List.dropLast_eq_take]
        rw [← List.dropLast_concat_getLast hne, List.mem_append] at hi
        rcases hi with hi | hi
        · simpa using hi
        · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq] at hl
          simp [hl] at hi
    have hnb := (noBegin_walk hwf hw).append (noBegin_instrs hwf r)
    have hc : (bd.g.stateAt .real (.opened false) r ((bd.g.blk r).instrs.length - 1)).status = .closed :=
      (Graph.closed_iff (wf_g hwf) .inside (by omega)).2
        ⟨_, ⟨by omega, u, hw, rfl⟩, takes_noBegin (by
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact noBegin_walk hwf hw x hx
            · exact noBegin_instrs hwf r x (by
                simp only [List.mem_map] at hx ⊢
                obtain ⟨i, hi, rfl⟩ := hx
                exact ⟨i, List.mem_of_mem_take hi, rfl⟩)) _ rfl,
          (notOpens_iff (by
            intro x hx
            rcases List.mem_append.1 hx with hx | hx
            · exact noBegin_walk hwf hw x hx
            · exact noBegin_instrs hwf r x (by
                simp only [List.mem_map] at hx ⊢
                obtain ⟨i, hi, rfl⟩ := hx
                exact ⟨i, List.mem_of_mem_take hi, rfl⟩))).2 hm'⟩
    have : bd.endsIteration = true := by
      simp only [endsIteration, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      exact ⟨r, lt_of_exit hwf hxn, ⟨hx, hpos⟩, hc⟩
    rw [this] at he
    cases he

/-- An iteration that returns true closed is a run of the loop that ends
closed. -/
theorem Body.iters_closed {bd : Body} (hwf : bd.wf = true) (he : bd.endsIteration = true) :
    ∃ t, Iters bd t ∧ Ev.ins .ends ∈ t := by
  simp only [endsIteration, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at he
  obtain ⟨r, _, ⟨hx, hpos⟩, hc⟩ := he
  obtain ⟨t, ⟨_, u, hw, rfl⟩, _, hn⟩ :=
    (Graph.closed_iff (wf_g hwf) .inside (by omega)).1 hc
  have hnb : NoBegin (u ++ ((bd.g.blk r).instrs.take ((bd.g.blk r).instrs.length - 1)).map .ins) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact noBegin_walk hwf hw x hx
    · exact noBegin_instrs hwf r x (by
        simp only [List.mem_map] at hx ⊢
        obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨i, List.mem_of_mem_take hi, rfl⟩)
  refine ⟨[] ++ u ++ (bd.g.blk r).instrs.map .ins, Iters.next .nil hw hx, ?_⟩
  have hm := (notOpens_iff hnb).1 hn
  simp only [List.nil_append, List.mem_append, List.mem_map] at hm ⊢
  rcases hm with hm | ⟨i, hi, hie⟩
  · exact .inl hm
  · exact .inr ⟨i, List.mem_of_mem_take hi, hie⟩

/-- `InsideBody` is exact: open before an instruction of the body exactly when
some run of the loop reaches it, and on every such run the transaction is
open. -/
theorem Body.inside_iff {bd : Body} (hwf : bd.wf = true) {b i : Nat} (hi : i < (bd.g.blk b).instrs.length) :
    (bd.insideAt .real b i).status = .opened ↔
      (∃ t, bd.LoopReaches b i t) ∧ ∀ t, bd.LoopReaches b i t → Opens .inside t := by
  have hreach : ∀ {t}, bd.g.Reaches b i t → NoBegin t := by
    rintro t ⟨_, t₀, hw, rfl⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact noBegin_walk hwf hw x hx
    · exact noBegin_instrs hwf b x (by
        simp only [List.mem_map] at hx ⊢
        obtain ⟨i, hi, rfl⟩ := hx
        exact ⟨i, List.mem_of_mem_take hi, rfl⟩)
  have opens_iff : ∀ {t}, NoBegin t → (Opens .inside t ↔ Ev.ins .ends ∉ t) := fun h =>
    ⟨fun ho hm => (notOpens_iff h).2 hm ho, fun hm => Classical.byContradiction fun hn => hm ((notOpens_iff h).1 hn)⟩
  unfold insideAt start
  cases he : bd.endsIteration
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, Bool.false_eq_true, and_false, ite_false]
    rw [show State.opened false = State.of (some .inside) from rfl,
      Graph.inside_iff (wf_g hwf) .inside hi]
    constructor
    · rintro ⟨⟨t₂, hr, _⟩, hall⟩
      refine ⟨⟨t₂, [], t₂, .nil, hr, rfl⟩, ?_⟩
      rintro _ ⟨t₁, t₂, hit, hr, rfl⟩
      refine (opens_iff ((noBegin_iters hwf hit).append (hreach hr))).2 fun hm => ?_
      rcases List.mem_append.1 hm with hm | hm
      · exact iters_open hwf he hit hm
      · exact (opens_iff (hreach hr)).1 (hall t₂ hr (takes_noBegin (hreach hr) _ rfl)) hm
    · rintro ⟨⟨_, t₁, t₂, _, hr, _⟩, hall⟩
      exact ⟨⟨t₂, hr, takes_noBegin (hreach hr) _ rfl⟩,
        fun t₂ hr _ => by simpa using hall _ ⟨[], t₂, .nil, hr, rfl⟩⟩
  · simp only [ne_eq, reduceCtorEq, not_false_eq_true, and_self, ite_true]
    rw [show State.closed false false = State.of (some .outside) from rfl,
      Graph.inside_iff (wf_g hwf) .outside hi]
    constructor
    · rintro ⟨⟨t₂, hr, _⟩, hall⟩
      refine ⟨⟨t₂, [], t₂, .nil, hr, rfl⟩, ?_⟩
      rintro _ ⟨t₁, t₂, hit, hr, rfl⟩
      have hc := hall t₂ hr (takes_noBegin (hreach hr) _ rfl)
      obtain ⟨x, hx, ho⟩ := hc
      have := after_noBegin (hreach hr) (r := .outside) rfl
      rw [this] at hx
      simp [Run.outside] at hx
      rw [← hx] at ho
      cases ho
    · rintro ⟨⟨_, t₁, t₂, _, hr, _⟩, hall⟩
      refine ⟨⟨t₂, hr, takes_noBegin (hreach hr) _ rfl⟩, fun t₂ hr _ => ?_⟩
      obtain ⟨tc, hitc, hc⟩ := iters_closed hwf he
      have := hall _ ⟨tc, t₂, hitc, hr, rfl⟩
      exact absurd (List.mem_append_left _ hc) ((opens_iff ((noBegin_iters hwf hitc).append (hreach hr))).1 this)

/-! ### The ways out by `break`, `goto` and the iterator stopping -/

/-- What the search adds keeps a property its start has, when every edge it
takes keeps it. -/
theorem Body.reachIter_prop (g : Graph) (P : Nat → Prop)
    (hstep : ∀ p q, P p → q ∈ (g.blk p).succs → Instr.exit ∉ (g.blk p).instrs → P q) :
    ∀ k (r : List Nat), (∀ c ∈ r, P c) → ∀ q ∈ g.reachIter k r, P q
  | 0, _, hr => hr
  | k + 1, r, hr => by
    have h1 : ∀ q ∈ g.reachStep r, P q := by
      intro q hq
      simp only [Graph.reachStep, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
        List.mem_flatMap] at hq
      rcases hq.2 with hq | ⟨p, hp, hs⟩
      · exact hr q hq
      · split at hs
        · simp at hs
        · exact hstep p q (hr p hp) hs (by assumption)
    simp only [Graph.reachIter]
    split
    · exact h1
    · exact reachIter_prop g P hstep k _ h1

/-- A run of the body through an end, to a block reached from it. -/
theorem Body.walk_through {bd : Body} {b : Nat} {t₀ : List Ev} (hw : Walk bd.g b t₀) {q : Nat}
    (hq : q ∈ bd.g.reachIter bd.g.n [b]) (hb : Instr.ends ∈ (bd.g.blk b).instrs) :
    ∃ v, Walk bd.g q (t₀ ++ v) ∧ Ev.ins .ends ∈ v ++ (bd.g.blk q).instrs.map .ins := by
  refine reachIter_prop bd.g
    (fun q => ∃ v, Walk bd.g q (t₀ ++ v) ∧ Ev.ins .ends ∈ v ++ (bd.g.blk q).instrs.map .ins)
    ?_ bd.g.n [b] ?_ q hq
  · rintro p q ⟨v, hv, hm⟩ hs hx
    refine ⟨v ++ (bd.g.blk p).instrs.map .ins ++ [.edge (bd.g.failedEdge p q)], ?_, ?_⟩
    · simpa [List.append_assoc] using Walk.next hv hs hx
    · simp only [List.mem_append] at hm ⊢
      exact .inl (.inl hm)
  · intro c hc
    simp only [List.mem_singleton] at hc
    subst hc
    exact ⟨[], by simpa using hw, by simp [hb]⟩

/-- A walk that ran an end reaches its last block from a block that holds one. -/
theorem Body.from_end {bd : Body} (hwf : bd.wf = true) {q : Nat} {u : List Ev} (hw : Walk bd.g q u)
    (he : Ev.ins .ends ∈ u ++ (bd.g.blk q).instrs.map .ins) :
    ∃ b, b < bd.g.n ∧ Instr.ends ∈ (bd.g.blk b).instrs ∧ q ∈ bd.g.reachIter bd.g.n [b] := by
  have self : ∀ c, Instr.ends ∈ (bd.g.blk c).instrs →
      ∃ b, b < bd.g.n ∧ Instr.ends ∈ (bd.g.blk b).instrs ∧ c ∈ bd.g.reachIter bd.g.n [b] := by
    intro c hc
    have hcn := lt_of_instr hc
    have := (wf_block hwf hcn).2.2.2.2
    simp only [closedFrom, Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨c, hcn, hc, this.1⟩
  induction hw with
  | entry => simpa using self 0 (by simpa using he)
  | @next p q t _ hs hx ih =>
    simp only [List.mem_append, List.mem_singleton, List.mem_map] at he
    rcases he with ((h | ⟨i, hi, hie⟩) | h) | ⟨i, hi, hie⟩
    · obtain ⟨b, hb, hbe, hp⟩ := ih (List.mem_append_left _ h)
      have hcl := (wf_block hwf hb).2.2.2.2
      simp only [closedFrom, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hcl
      refine ⟨b, hb, hbe, ?_⟩
      rcases hcl.2 p hp with h' | h'
      · exact absurd h' hx
      · simpa using h' q hs
    · cases hie
      obtain ⟨b, hb, hbe, hp⟩ := self p hi
      have hcl := (wf_block hwf hb).2.2.2.2
      simp only [closedFrom, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hcl
      refine ⟨b, hb, hbe, ?_⟩
      rcases hcl.2 p hp with h' | h'
      · exact absurd h' hx
      · simpa using h' q hs
    · cases h
    · cases hie
      exact self q hi

theorem Body.yieldEnds_of {bd : Body} (hwf : bd.wf = true) {r : Nat} {u : List Ev} (hw : Walk bd.g r u)
    (hx : goesOnExit .real (bd.exitOf r) = true) (he : Ev.ins .ends ∈ u ++ (bd.g.blk r).instrs.map .ins) :
    bd.yieldEnds .real = true := by
  obtain ⟨b, hb, hbe, hr⟩ := from_end hwf hw he
  simp only [yieldEnds, goesOn, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨b, hb, hbe, r, hr, hx⟩

theorem Body.yieldEnds_of_iters {bd : Body} (hwf : bd.wf = true) {t : List Ev} (h : Iters bd t)
    (he : Ev.ins .ends ∈ t) : bd.yieldEnds .real = true := by
  induction h with
  | nil => simp at he
  | @next t u r _ hw hx ih =>
    rcases List.mem_append.1 (List.append_assoc t u _ ▸ he) with h | h
    · exact ih h
    · exact yieldEnds_of hwf hw (by rw [hx]; rfl) h

/-- `yieldEnds` is exact: the body ends the transaction for the function
that holds the loop exactly when some run of the loop after which that
function goes on, by the iterator stopping, a `break` or a `goto`, may have
ended it. -/
theorem Body.yieldEnds_iff {bd : Body} (hwf : bd.wf = true) :
    bd.yieldEnds .real = true ↔ ∃ l, bd.GoesOnRun l ∧ ¬ Opens .inside l := by
  constructor
  · intro h
    simp only [yieldEnds, goesOn, List.any_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at h
    obtain ⟨b, hb, hbe, r, hr, hx⟩ := h
    obtain ⟨t₀, hw⟩ := Graph.reached_walk (wf_block hwf hb).2.2.1
    obtain ⟨v, hv, hm⟩ := walk_through hw hr hbe
    have hnb : NoBegin ([] ++ (t₀ ++ v) ++ (bd.g.blk r).instrs.map .ins) :=
      by simpa using (noBegin_walk hwf hv).append (noBegin_instrs hwf r)
    have hin : Ev.ins .ends ∈ [] ++ (t₀ ++ v) ++ (bd.g.blk r).instrs.map .ins := by
      simp only [List.mem_append] at hm ⊢
      rcases hm with h | h
      · exact .inl (.inr (.inr h))
      · exact .inr h
    refine ⟨_, ?_, (notOpens_iff hnb).2 hin⟩
    cases hxr : bd.exitOf r with
    | next => exact .inl (Iters.next .nil hv hxr)
    | jump => exact .inr ⟨[], t₀ ++ v, r, .nil, hv, hxr, rfl⟩
    | ret => rw [hxr] at hx; cases hx
    | none => rw [hxr] at hx; cases hx
  · rintro ⟨l, hl, hn⟩
    rcases hl with hit | ⟨t, u, r, hit, hw, hx, rfl⟩
    · exact yieldEnds_of_iters hwf hit ((notOpens_iff (noBegin_iters hwf hit)).1 hn)
    · have hnb := ((noBegin_iters hwf hit).append (noBegin_walk hwf hw)).append (noBegin_instrs hwf r)
      have he := (notOpens_iff hnb).1 hn
      rw [List.append_assoc] at he
      rcases List.mem_append.1 he with h | h
      · exact yieldEnds_of_iters hwf hit h
      · exact yieldEnds_of hwf hw (by rw [hx]; rfl) h


end Txbypass.Region
