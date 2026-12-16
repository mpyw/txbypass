import Txbypass.Bound.Walk
import Txbypass.Memory.Ends

/-!
# The walk ends on every graph

Each call of `varBound` that reads a variable's referrers puts the variable
in `seen` first, and `seen` loses no member. A variable with a referrer is a
value some instruction reads (`Graph.nodes`). So the calls nest at most about
twice as deep as there are such values, and `Graph.fuel` is more than that:
the port never runs out, and makes the calls Go makes. This needs no
well-formedness: `Graph.bound_ends` holds on every graph, the one of #208
included. Without `seen` (`Variant.noSeen`) it does not end on that graph
(`Counter.lean`).
-/

namespace Txbypass.Bound

/-- The step of `onlyBound`'s fold over the referrers of `x`. -/
def Graph.valStep (g : Graph) (var : Variant) (f x : Nat) :
    Option (Bool × Bool × List Nat) → Instr → Option (Bool × Bool × List Nat) := fun acc r =>
  match acc with
  | some (b, true, seen) => match r with
    | .debug _ => some (b, true, seen)
    | .call _ args => if g.givenTx x args then some (true, true, seen) else var.fail b seen
    | .field _ f' _ =>
      if var = .fieldAny || g.storesOnly f' then some (b, true, seen) else var.fail b seen
    | .store a y => if y = x then
        match if var = .asOf210 then some a else g.var a with
        | some r => join b (g.varBound var f seen r)
        | none => var.fail b seen
      else var.fail b seen
    | _ => var.fail b seen
  | acc => acc

/-- The step of `varBound`'s fold over the referrers of `a`. -/
def Graph.varStep (g : Graph) (var : Variant) (f a : Nat) :
    Option (Bool × Bool × List Nat) → Instr → Option (Bool × Bool × List Nat) := fun acc r =>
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

theorem Graph.onlyBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Nat) (x : Nat) :
    g.onlyBound var (f + 1) seen x = (g.refs x).foldl (g.valStep var f x) (some (false, true, seen)) := by
  rw [Graph.onlyBound]; rfl

theorem Graph.varBound_succ (g : Graph) (var : Variant) (f : Nat) (seen : List Nat) (a : Nat) :
    g.varBound var (f + 1) seen a =
      if var ≠ .noSeen ∧ a ∈ seen then some (false, decide (var ≠ .metFails), seen) else
      (g.refs a).foldl (g.varStep var f a)
        (some (false, true, if var = .noSeen then seen else a :: seen)) := by
  rw [Graph.varBound]; rfl

/-- A fold whose every step answers, and keeps what was seen, answers, and
keeps it. -/
theorem fold_some {step : Option (Bool × Bool × List Nat) → Instr → Option (Bool × Bool × List Nat)}
    {base : List Nat} :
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

theorem join_some {b : Bool} {r : Option (Bool × Bool × List Nat)} {s : List Nat}
    (h : ∃ r', r = some r' ∧ s ⊆ r'.2.2) : ∃ b' o' s', join b r = some (b', o', s') ∧ s ⊆ s' := by
  obtain ⟨⟨b₁, o₁, s₁⟩, rfl, hs⟩ := h
  cases o₁ <;> exact ⟨_, _, _, rfl, hs⟩

theorem fail_some (var : Variant) (b : Bool) (s : List Nat) :
    ∃ b' o' s', var.fail b s = some (b', o', s') ∧ s ⊆ s' := by
  unfold Variant.fail; split <;> exact ⟨_, _, _, rfl, fun _ h => h⟩

/-- The values in `g.nodes` that are not in `seen`, counted with repeats. -/
def Graph.unseen (g : Graph) (seen : List Nat) : Nat := g.nodes.countP fun x => !decide (x ∈ seen)

theorem Graph.unseen_mono (g : Graph) {s s' : List Nat} (h : s ⊆ s') : g.unseen s' ≤ g.unseen s := by
  apply Memory.countP_le
  intro x _ hq
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hq ⊢
  exact fun hx => hq (h hx)

theorem Graph.unseen_lt (g : Graph) {s : List Nat} {a : Nat} (ha : a ∈ g.nodes) (hs : a ∉ s) :
    g.unseen (a :: s) < g.unseen s := by
  apply Memory.countP_lt
  · intro x _ hq
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.mem_cons, not_or] at hq ⊢
    exact hq.2
  · exact ⟨a, ha, by simp [hs], by simp⟩

theorem Graph.unseen_le (g : Graph) (s : List Nat) : g.unseen s ≤ g.nodes.length :=
  List.countP_le_length

/-- A value with a referrer is in `g.nodes`. -/
theorem Graph.mem_nodes_of_refs {g : Graph} {x : Nat} {r : Instr} (h : r ∈ g.refs x) : x ∈ g.nodes := by
  unfold refs at h
  split at h
  · simp at h
  · obtain ⟨hr, hx⟩ := List.mem_filter.1 h
    exact List.mem_flatMap.2 ⟨r, hr, of_decide_eq_true hx⟩

theorem Graph.ends (g : Graph) (var : Variant) (hv : var ≠ .noSeen) : ∀ f : Nat,
    (∀ seen x, 2 * g.unseen seen + 2 ≤ f → ∃ b o s, g.onlyBound var f seen x = some (b, o, s) ∧ seen ⊆ s) ∧
    (∀ seen a, 2 * g.unseen seen + 1 ≤ f → ∃ b o s, g.varBound var f seen a = some (b, o, s) ∧ seen ⊆ s)
  | 0 => ⟨fun _ _ h => by omega, fun _ _ h => by omega⟩
  | f + 1 => by
    obtain ⟨ihO, ihV⟩ := g.ends var hv f
    constructor
    · intro seen x hf
      rw [g.onlyBound_succ]
      refine fold_some (base := seen) _ ?_ false true seen (fun _ h => h)
      intro r _ b o s hs
      have hle := g.unseen_mono hs
      cases o with
      | false => exact ⟨b, false, s, by cases r <;> rfl, fun _ h => h⟩
      | true =>
        cases r with
        | debug _ => exact ⟨_, _, _, rfl, fun _ h => h⟩
        | call _ args =>
          show ∃ b' o' s', (if g.givenTx x args then some (true, true, s) else var.fail b s) = _ ∧ _
          split
          · exact ⟨_, _, _, rfl, fun _ h => h⟩
          · exact fail_some var b s
        | field _ f' _ =>
          show ∃ b' o' s', (if var = .fieldAny || g.storesOnly f' then some (b, true, s)
            else var.fail b s) = _ ∧ _
          split
          · exact ⟨_, _, _, rfl, fun _ h => h⟩
          · exact fail_some var b s
        | store a y =>
          show ∃ b' o' s', (if y = x then
              match if var = .asOf210 then some a else g.var a with
              | some r => join b (g.varBound var f s r)
              | none => var.fail b s
            else var.fail b s) = _ ∧ _
          split
          · split
            · obtain ⟨b₁, o₁, s₁, h₁, hs₁⟩ := ihV s _ (by omega)
              exact join_some ⟨_, h₁, hs₁⟩
            · exact fail_some var b s
          · exact fail_some var b s
        | load _ _ => exact fail_some var b s
        | alloc _ => exact fail_some var b s
        | close _ => exact fail_some var b s
        | other _ _ => exact fail_some var b s
    · intro seen a hf
      rw [g.varBound_succ]
      have hns : (var = .noSeen) = False := eq_false hv
      simp only [hns, ite_false]
      by_cases ha : a ∈ seen
      · simp only [ne_eq, hv, not_false_eq_true, ha, and_self, ite_true]
        exact ⟨_, _, _, rfl, fun _ h => h⟩
      simp only [ha, and_false, ite_false]
      by_cases hr : g.refs a = []
      · rw [hr]; exact ⟨_, _, _, rfl, fun _ h => List.mem_cons_of_mem _ h⟩
      have hn : a ∈ g.nodes := by
        obtain ⟨r, hr'⟩ := List.exists_mem_of_ne_nil _ hr
        exact g.mem_nodes_of_refs hr'
      have hlt := g.unseen_lt hn ha
      obtain ⟨b', o', s', h', hs'⟩ := fold_some (base := a :: seen) (step := g.varStep var f a) (g.refs a)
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
              · exact ⟨_, _, _, rfl, fun _ h => h⟩
            | store _ y =>
              show ∃ b' o' s', (if var = .asOf210 ∨ y ≠ a then some (b, true, s) else var.fail b s) = _ ∧ _
              split
              · exact ⟨_, _, _, rfl, fun _ h => h⟩
              · exact fail_some var b s
            | debug _ => exact ⟨_, _, _, rfl, fun _ h => h⟩
            | call _ _ => exact fail_some var b s
            | field _ _ _ => exact fail_some var b s
            | alloc _ => exact fail_some var b s
            | other _ _ => exact fail_some var b s)
        false true (a :: seen) (fun _ h => h)
      exact ⟨b', o', s', h', fun _ h => hs' (List.mem_cons_of_mem _ h)⟩

/-- The walk answers on every graph, for the rule at `main` and each variant
that keeps `seen`. -/
theorem Graph.bound_ends (g : Graph) (var : Variant) (hv : var ≠ .noSeen) (v : Nat) :
    ∃ r, g.walk var v = some r := by
  obtain ⟨b, o, s, h, _⟩ := (g.ends var hv g.fuel).1 [] v (by
    have := g.unseen_le []
    unfold fuel; omega)
  exact ⟨_, h⟩

end Txbypass.Bound
