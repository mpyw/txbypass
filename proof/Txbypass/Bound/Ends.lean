import Txbypass.Bound.Walk
import Txbypass.Memory.Ends

/-!
# The walk ends on every graph

Each call of `varBound` that reads a variable's referrers puts the variable
in `seen` first, and each call of `fldBound` the field it reads, and `seen`
loses no member. A variable or a struct with a referrer is a value some
instruction reads (`Graph.nodes`), and a field is one a `field` instruction
names (`Graph.idx`). So the calls nest at most about three times as deep as
there are such places (`Graph.places`), and `Graph.fuel` is more than that:
the port never runs out, and makes the calls Go makes. This needs no
well-formedness: `Graph.bound_ends` holds on every graph, the one of #208
included. Without `seen` (`Variant.noSeen`) it does not end on that graph
(`Counter.lean`).
-/

namespace Txbypass.Bound

/-- The step of `onlyBound`'s fold over the referrers of `x`. -/
def Graph.valStep (g : Graph) (var : Variant) (f x : Nat) : Answer → Instr → Answer := fun acc r =>
  match acc with
  | some (b, true, seen) => match r with
    | .debug _ => some (b, true, seen)
    | .call _ args => if g.givenTx x args then some (true, true, seen) else var.fail b seen
    | .field _ f' _ =>
      if var = .fieldAny || g.storesOnly f' then some (b, true, seen) else var.fail b seen
    | .store a y => if y = x then
        match if var = .asOf210 then some a else g.var a with
        | some r => join b (g.varBound var f seen r)
        | none => match g.fieldFor var a with
          | some (s, i) => join b (g.fldBound var f seen s i)
          | none => var.fail b seen
      else var.fail b seen
    | _ => var.fail b seen
  | acc => acc

/-- The step of `varBound`'s fold over the referrers of `a`. -/
def Graph.varStep (g : Graph) (var : Variant) (f a : Nat) : Answer → Instr → Answer := fun acc r =>
  match acc with
  | some (b, true, seen) => match r with
    | .load _ y => join b (g.onlyBound var f seen y)
    | .close bs => match freeOf bs a with
      | some fv => join b (g.varBound var f seen fv)
      | none => some (b, true, seen)
    | .store _ y => if var = .asOf210 ∨ y ≠ a then some (b, true, seen) else var.fail b seen
    | .debug _ => some (b, true, seen)
    | _ => var.fail b seen
  | acc => acc

/-- The step of `fldBound`'s fold over the referrers of `s`. -/
def Graph.fldStep (g : Graph) (var : Variant) (f s i : Nat) : Answer → Instr → Answer := fun acc r =>
  match acc with
  | some (b, true, seen) => match r with
    | .field _ a j => if j = i then join b (g.nameBound var f seen a) else some (b, true, seen)
    | .copy _ y => join b (g.copyBound var f seen y i)
    | .call _ args => if g.givenTx s args then some (true, true, seen)
      else if var = .structAny then some (b, true, seen) else var.fail b seen
    | .store a y => if a = s ∧ y ≠ s then some (b, true, seen) else var.fail b seen
    | .debug _ => some (b, true, seen)
    | _ => var.fail b seen
  | acc => acc

/-- The step of `nameBound`'s fold over the referrers of `a`. -/
def Graph.nameStep (g : Graph) (var : Variant) (f a : Nat) : Answer → Instr → Answer := fun acc r =>
  match acc with
  | some (b, true, seen) => match r with
    | .load _ y => join b (g.onlyBound var f seen y)
    | .store _ y => if y ≠ a then some (b, true, seen) else var.fail b seen
    | .debug _ => some (b, true, seen)
    | _ => var.fail b seen
  | acc => acc

/-- The step of `copyBound`'s fold over the referrers of `x`. -/
def Graph.copyStep (g : Graph) (var : Variant) (f x i : Nat) : Answer → Instr → Answer := fun acc r =>
  match acc with
  | some (b, true, seen) => match r with
    | .ext _ f' j => if j = i then join b (g.onlyBound var f seen f') else some (b, true, seen)
    | .call _ args => if g.givenTx x args then some (true, true, seen) else var.fail b seen
    | .store a y => if y = x ∧ Instr.alloc a ∈ g.instrs then join b (g.fldBound var f seen a i)
      else var.fail b seen
    | .debug _ => some (b, true, seen)
    | _ => var.fail b seen
  | acc => acc

theorem Graph.onlyBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Place) (x : Nat) :
    g.onlyBound var (f + 1) seen x = (g.refs x).foldl (g.valStep var f x) (some (false, true, seen)) := by
  rw [Graph.onlyBound]; rfl

theorem Graph.varBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Place) (a : Nat) :
    g.varBound var (f + 1) seen a =
      if var ≠ .noSeen ∧ Place.var a ∈ seen then some (false, decide (var ≠ .metFails), seen) else
      (g.refs a).foldl (g.varStep var f a)
        (some (false, true, if var = .noSeen then seen else .var a :: seen)) := by
  rw [Graph.varBound]; rfl

theorem Graph.fldBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Place) (s i : Nat) :
    g.fldBound var (f + 1) seen s i =
      if Place.fld s i ∈ seen then some (false, true, seen) else
      (g.refs s).foldl (g.fldStep var f s i) (some (false, true, .fld s i :: seen)) := by
  rw [Graph.fldBound]; rfl

theorem Graph.nameBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Place) (a : Nat) :
    g.nameBound var (f + 1) seen a = (g.refs a).foldl (g.nameStep var f a) (some (false, true, seen)) := by
  rw [Graph.nameBound]; rfl

theorem Graph.copyBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Place) (x i : Nat) :
    g.copyBound var (f + 1) seen x i = (g.refs x).foldl (g.copyStep var f x i) (some (false, true, seen)) := by
  rw [Graph.copyBound]; rfl

/-- A fold whose every step answers, and keeps what was seen, answers, and
keeps it. -/
theorem fold_some {step : Answer → Instr → Answer} {base : List Place} :
    ∀ rs : List Instr, (∀ r ∈ rs, ∀ b o s, base ⊆ s →
      ∃ b' o' s', step (some (b, o, s)) r = some (b', o', s') ∧ s ⊆ s') →
    ∀ b o s, base ⊆ s → ∃ b' o' s', rs.foldl step (some (b, o, s)) = some (b', o', s') ∧ s ⊆ s'
  | [], _, b, o, s, _ => ⟨b, o, s, rfl, fun _ h => h⟩
  | r :: rs, h, b, o, s, hs => by
    obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := h r List.mem_cons_self b o s hs
    rw [List.foldl_cons, h₁]
    obtain ⟨b', o', s', h', hs'⟩ :=
      fold_some rs (fun r hr => h r (List.mem_cons_of_mem _ hr)) b₁ o₁ s₁ (fun _ h => hs₁ (hs h))
    exact ⟨b', o', s', h', fun _ h => hs' (hs₁ h)⟩

theorem join_some {b : Bool} {r : Answer} {s : List Place}
    (h : ∃ r', r = some r' ∧ s ⊆ r'.2.2) : ∃ b' o' s', join b r = some (b', o', s') ∧ s ⊆ s' := by
  obtain ⟨⟨b₁, o₁, s₁⟩, rfl, hs⟩ := h
  cases o₁ <;> exact ⟨_, _, _, rfl, hs⟩

theorem fail_some (var : Variant) (b : Bool) (s : List Place) :
    ∃ b' o' s', var.fail b s = some (b', o', s') ∧ s ⊆ s' := by
  unfold Variant.fail; split <;> exact ⟨_, _, _, rfl, fun _ h => h⟩

theorem keep_some (b o : Bool) (s : List Place) : ∃ b' o' s', some (b, o, s) = some (b', o', s') ∧ s ⊆ s' :=
  ⟨_, _, _, rfl, fun _ h => h⟩

/-- The places in `g.places` that are not in `seen`, counted with repeats. -/
def Graph.unseen (g : Graph) (seen : List Place) : Nat := g.places.countP fun x => !decide (x ∈ seen)

theorem Graph.unseen_mono (g : Graph) {s s' : List Place} (h : s ⊆ s') : g.unseen s' ≤ g.unseen s := by
  apply Memory.countP_le
  intro x _ hq
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hq ⊢
  exact fun hx => hq (h hx)

theorem Graph.unseen_lt (g : Graph) {s : List Place} {p : Place} (hp : p ∈ g.places) (hs : p ∉ s) :
    g.unseen (p :: s) < g.unseen s := by
  apply Memory.countP_lt
  · intro x _ hq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, not_or] at hq ⊢
    exact hq.2
  · exact ⟨p, hp, by simp [hs], by simp⟩

theorem Graph.unseen_le (g : Graph) (s : List Place) : g.unseen s ≤ g.places.length :=
  List.countP_le_length

/-- A value with a referrer is in `g.nodes`. -/
theorem Graph.mem_nodes_of_refs {g : Graph} {x : Nat} {r : Instr} (h : r ∈ g.refs x) : x ∈ g.nodes := by
  unfold refs at h
  split at h
  · simp at h
  · obtain ⟨hr, hx⟩ := List.mem_filter.1 h
    exact List.mem_flatMap.2 ⟨r, hr, of_decide_eq_true hx⟩

theorem Graph.mem_places_var {g : Graph} {a : Nat} (h : a ∈ g.nodes) : Place.var a ∈ g.places :=
  List.mem_append_left _ (List.mem_map.2 ⟨a, h, rfl⟩)

theorem Graph.mem_places_fld {g : Graph} {s i : Nat} (hs : s ∈ g.nodes) (hi : i ∈ g.idx) :
    Place.fld s i ∈ g.places :=
  List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨i, hi, rfl⟩⟩)

theorem Graph.idx_of_field {g : Graph} {s a i : Nat} (h : Instr.field s a i ∈ g.instrs) : i ∈ g.idx :=
  List.mem_flatMap.2 ⟨_, h, by simp⟩

/-- The field a store is followed into is one an instruction names. -/
theorem Graph.fieldFor_idx {g : Graph} {var : Variant} {a s i : Nat} (h : g.fieldFor var a = some (s, i)) :
    i ∈ g.idx := by
  unfold fieldFor fieldOfAny fieldAt at h
  split at h <;>
  · obtain ⟨ins, hi, hf⟩ := List.exists_of_findSome?_eq_some h
    cases ins with
    | field s' f' j =>
      simp only at hf
      split at hf
      · cases hf; exact g.idx_of_field hi
      · cases hf
    | _ => simp at hf

theorem Graph.ends (g : Graph) (var : Variant) (hv : var ≠ .noSeen) : ∀ f : Nat,
    (∀ seen x, 3 * g.unseen seen + 3 ≤ f → ∃ b o s, g.onlyBound var f seen x = some (b, o, s) ∧ seen ⊆ s) ∧
    (∀ seen a, 3 * g.unseen seen + 2 ≤ f → ∃ b o s, g.varBound var f seen a = some (b, o, s) ∧ seen ⊆ s) ∧
    (∀ seen s i, i ∈ g.idx → 3 * g.unseen seen + 2 ≤ f →
      ∃ b o s', g.fldBound var f seen s i = some (b, o, s') ∧ seen ⊆ s') ∧
    (∀ seen a, 3 * g.unseen seen + 4 ≤ f → ∃ b o s, g.nameBound var f seen a = some (b, o, s) ∧ seen ⊆ s) ∧
    (∀ seen x i, i ∈ g.idx → 3 * g.unseen seen + 4 ≤ f →
      ∃ b o s, g.copyBound var f seen x i = some (b, o, s) ∧ seen ⊆ s)
  | 0 => ⟨fun _ _ h => by omega, fun _ _ h => by omega, fun _ _ _ _ h => by omega,
      fun _ _ h => by omega, fun _ _ _ _ h => by omega⟩
  | f + 1 => by
    obtain ⟨ihO, ihV, ihF, ihN, ihC⟩ := g.ends var hv f
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro seen x hf
      rw [g.onlyBound_succ]
      refine fold_some (base := seen) _ ?_ false true seen (fun _ h => h)
      intro r _ b o s hs
      have hle := g.unseen_mono hs
      cases o with
      | false => exact ⟨b, false, s, by cases r <;> rfl, fun _ h => h⟩
      | true =>
        cases r with
        | debug _ => exact keep_some _ _ _
        | call _ args =>
          show ∃ b' o' s', (if g.givenTx x args then some (true, true, s) else var.fail b s) = _ ∧ _
          split
          · exact keep_some _ _ _
          · exact fail_some var b s
        | field _ f' _ =>
          show ∃ b' o' s', (if var = .fieldAny || g.storesOnly f' then some (b, true, s)
            else var.fail b s) = _ ∧ _
          split
          · exact keep_some _ _ _
          · exact fail_some var b s
        | store a y =>
          show ∃ b' o' s', (if y = x then
              match if var = .asOf210 then some a else g.var a with
              | some r => join b (g.varBound var f s r)
              | none => match g.fieldFor var a with
                | some (s', i) => join b (g.fldBound var f s s' i)
                | none => var.fail b s
            else var.fail b s) = _ ∧ _
          split
          · split
            · obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihV s _ (by omega)
              exact join_some ⟨_, h₁, hs₁⟩
            · split
              · rename_i hfa
                obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihF s _ _ (g.fieldFor_idx hfa) (by omega)
                exact join_some ⟨_, h₁, hs₁⟩
              · exact fail_some var b s
          · exact fail_some var b s
        | _ => exact fail_some var b s
    · intro seen a hf
      rw [g.varBound_succ]
      have hns : (var = .noSeen) = False := eq_false hv
      simp only [hns, ite_false]
      by_cases ha : Place.var a ∈ seen
      · simp only [ne_eq, hv, not_false_eq_true, ha, and_self, ite_true]
        exact keep_some _ _ _
      simp only [ha, and_false, ite_false]
      by_cases hr : g.refs a = []
      · rw [hr]; exact ⟨_, _, _, rfl, fun _ h => List.mem_cons_of_mem _ h⟩
      have hn : Place.var a ∈ g.places := by
        obtain ⟨r, hr'⟩ := List.exists_mem_of_ne_nil _ hr
        exact g.mem_places_var (g.mem_nodes_of_refs hr')
      have hlt := g.unseen_lt hn ha
      obtain ⟨b', o', s', h', hs'⟩ := fold_some (base := .var a :: seen) (step := g.varStep var f a) (g.refs a)
        (by
          intro r _ b o s hs
          have hle := g.unseen_mono hs
          cases o with
          | false => exact ⟨b, false, s, by cases r <;> rfl, fun _ h => h⟩
          | true =>
            cases r with
            | load _ y =>
              obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihO s y (by omega)
              exact join_some ⟨_, h₁, hs₁⟩
            | close bs =>
              show ∃ b' o' s', (match freeOf bs a with
                | some fv => join b (g.varBound var f s fv)
                | none => some (b, true, s)) = _ ∧ _
              split
              · obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihV s _ (by omega)
                exact join_some ⟨_, h₁, hs₁⟩
              · exact keep_some _ _ _
            | store _ y =>
              show ∃ b' o' s', (if var = .asOf210 ∨ y ≠ a then some (b, true, s) else var.fail b s) = _ ∧ _
              split
              · exact keep_some _ _ _
              · exact fail_some var b s
            | debug _ => exact keep_some _ _ _
            | _ => exact fail_some var b s)
        false true (.var a :: seen) (fun _ h => h)
      exact ⟨b', o', s', h', fun _ h => hs' (List.mem_cons_of_mem _ h)⟩
    · intro seen s i hi hf
      rw [g.fldBound_succ]
      by_cases hsn : Place.fld s i ∈ seen
      · simp only [hsn, ite_true]; exact keep_some _ _ _
      simp only [hsn, ite_false]
      by_cases hr : g.refs s = []
      · rw [hr]; exact ⟨_, _, _, rfl, fun _ h => List.mem_cons_of_mem _ h⟩
      have hn : Place.fld s i ∈ g.places := by
        obtain ⟨r, hr'⟩ := List.exists_mem_of_ne_nil _ hr
        exact g.mem_places_fld (g.mem_nodes_of_refs hr') hi
      have hlt := g.unseen_lt hn hsn
      obtain ⟨b', o', s', h', hs'⟩ := fold_some (base := .fld s i :: seen) (step := g.fldStep var f s i) (g.refs s)
        (by
          intro r _ b o s₀ hs
          have hle := g.unseen_mono hs
          cases o with
          | false => exact ⟨b, false, s₀, by cases r <;> rfl, fun _ h => h⟩
          | true =>
            cases r with
            | field _ a j =>
              show ∃ b' o' s', (if j = i then join b (g.nameBound var f s₀ a) else some (b, true, s₀)) = _ ∧ _
              split
              · obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihN s₀ a (by omega)
                exact join_some ⟨_, h₁, hs₁⟩
              · exact keep_some _ _ _
            | copy _ y =>
              obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihC s₀ y i hi (by omega)
              exact join_some ⟨_, h₁, hs₁⟩
            | call _ args =>
              show ∃ b' o' s', (if g.givenTx s args then some (true, true, s₀)
                else if var = .structAny then some (b, true, s₀) else var.fail b s₀) = _ ∧ _
              split
              · exact keep_some _ _ _
              · split
                · exact keep_some _ _ _
                · exact fail_some var b s₀
            | store a y =>
              show ∃ b' o' s', (if a = s ∧ y ≠ s then some (b, true, s₀) else var.fail b s₀) = _ ∧ _
              split
              · exact keep_some _ _ _
              · exact fail_some var b s₀
            | debug _ => exact keep_some _ _ _
            | _ => exact fail_some var b s₀)
        false true (.fld s i :: seen) (fun _ h => h)
      exact ⟨b', o', s', h', fun _ h => hs' (List.mem_cons_of_mem _ h)⟩
    · intro seen a hf
      rw [g.nameBound_succ]
      refine fold_some (base := seen) _ ?_ false true seen (fun _ h => h)
      intro r _ b o s hs
      have hle := g.unseen_mono hs
      cases o with
      | false => exact ⟨b, false, s, by cases r <;> rfl, fun _ h => h⟩
      | true =>
        cases r with
        | load _ y =>
          obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihO s y (by omega)
          exact join_some ⟨_, h₁, hs₁⟩
        | store _ y =>
          show ∃ b' o' s', (if y ≠ a then some (b, true, s) else var.fail b s) = _ ∧ _
          split
          · exact keep_some _ _ _
          · exact fail_some var b s
        | debug _ => exact keep_some _ _ _
        | _ => exact fail_some var b s
    · intro seen x i hi hf
      rw [g.copyBound_succ]
      refine fold_some (base := seen) _ ?_ false true seen (fun _ h => h)
      intro r _ b o s hs
      have hle := g.unseen_mono hs
      cases o with
      | false => exact ⟨b, false, s, by cases r <;> rfl, fun _ h => h⟩
      | true =>
        cases r with
        | ext _ f' j =>
          show ∃ b' o' s', (if j = i then join b (g.onlyBound var f s f') else some (b, true, s)) = _ ∧ _
          split
          · obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihO s f' (by omega)
            exact join_some ⟨_, h₁, hs₁⟩
          · exact keep_some _ _ _
        | call _ args =>
          show ∃ b' o' s', (if g.givenTx x args then some (true, true, s) else var.fail b s) = _ ∧ _
          split
          · exact keep_some _ _ _
          · exact fail_some var b s
        | store a y =>
          show ∃ b' o' s', (if y = x ∧ Instr.alloc a ∈ g.instrs then join b (g.fldBound var f s a i)
            else var.fail b s) = _ ∧ _
          split
          · obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihF s a i hi (by omega)
            exact join_some ⟨_, h₁, hs₁⟩
          · exact fail_some var b s
        | debug _ => exact keep_some _ _ _
        | _ => exact fail_some var b s

/-- The walk answers on every graph, for the rule at `main` and each variant
that keeps `seen`. -/
theorem Graph.bound_ends (g : Graph) (var : Variant) (hv : var ≠ .noSeen) (v : Nat) :
    ∃ r, g.walk var v = some r := by
  obtain ⟨b, o, s, h, _⟩ := (g.ends var hv g.fuel).1 [] v (by
    have := g.unseen_le []
    unfold fuel; omega)
  exact ⟨_, h⟩

end Txbypass.Bound
