import Txbypass.Closer.Solve

/-!
# What one read of a key does to the state

A read asks keys, and a key asked for the first time is added as `false`. So
a read only adds keys (`St.Adds`): it changes no answer that was known, and
turns no key true. When it answers yes, one of the items ends the root by
what was known when it began. When it answers no, every item is closed by
what is known when it ends (`St.ClosedItem`): a call ends nothing by itself,
and every key it asks is known not to end, so far.
-/

namespace Txbypass.Closer

/-- The state is a state the Go code can be in: `known` holds the keys of
`order`, each once, and each names a key of the program. -/
structure St.Ok (p : Prog) (s : St) : Prop where
  mem : ∀ k, (s.known k).isSome = true ↔ k ∈ s.order
  nodup : s.order.Nodup
  range : ∀ k ∈ s.order, k < p.n

/-- `s'` is `s` with keys added as `false`. -/
structure St.Adds (s s' : St) : Prop where
  keep : ∀ k b, s.known k = some b → s'.known k = some b
  noTrue : ∀ k, s'.known k = some true → s.known k = some true
  pre : s.order <+: s'.order
  settled : s'.settled = s.settled

theorem St.Adds.refl (s : St) : Adds s s := ⟨fun _ _ h => h, fun _ h => h, List.prefix_refl _, rfl⟩

theorem St.Adds.trans {s1 s2 s3 : St} (a : Adds s1 s2) (b : Adds s2 s3) : Adds s1 s3 :=
  ⟨fun k v h => b.keep k v (a.keep k v h), fun k h => a.noTrue k (b.noTrue k h),
    a.pre.trans b.pre, b.settled.trans a.settled⟩

/-- An item that ends nothing by what `s` knows: a call that does not end the
root by itself, whose keys are known not to end, or a literal that is not
given away or whose keys are known not to end. -/
def St.ClosedItem (s : St) : Item → Prop
  | .call d ks => d = false ∧ ∀ c ∈ ks, s.known c = some false
  | .closure ks away => away = true → ∀ c ∈ ks, s.known c = some false

theorem St.ClosedItem.adds {s s' : St} (a : Adds s s') :
    ∀ {it : Item}, ClosedItem s it → ClosedItem s' it
  | .call _ _, ⟨hd, h⟩ => ⟨hd, fun c hc => a.keep _ _ (h c hc)⟩
  | .closure _ _, h => fun ha c hc => a.keep _ _ (h ha c hc)

theorem St.Ok.add {p : Prog} {s : St} {k : Nat} (h : Ok p s) (hk : k < p.n)
    (hn : s.known k = none) : Ok p (s.add k) := by
  have hnm : k ∉ s.order := fun hm => by simp [← h.mem k, hn] at hm
  refine ⟨fun c => ?_, ?_, ?_⟩
  · by_cases e : c = k
    · subst e; simp [St.add]
    · simp [St.add, e, h.mem c]
  · simp only [St.add, List.nodup_append, List.nodup_cons, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_self, List.mem_singleton, true_and]
    refine ⟨h.nodup, ?_⟩
    intro a ha b hb e
    subst hb; subst e
    exact hnm ha
  · intro c hc
    simp only [St.add, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact h.range c hc
    · exact hk

theorem St.adds_add {s : St} {k : Nat} (hn : s.known k = none) : Adds s (s.add k) := by
  refine ⟨fun c b hc => ?_, fun c hc => ?_, ⟨[k], rfl⟩, rfl⟩
  · have : c ≠ k := by rintro rfl; simp [hn] at hc
    simp [St.add, this, hc]
  · by_cases e : c = k
    · subst e; simp [St.add] at hc
    · simpa [St.add, e] using hc

theorem St.peek_spec {p : Prog} {s : St} {k : Nat} (h : Ok p s) (hk : k < p.n) :
    Ok p (s.peek k).2 ∧ Adds s (s.peek k).2 ∧
      ((s.peek k).1 = true → s.known k = some true) ∧
      ((s.peek k).1 = false → (s.peek k).2.known k = some false) := by
  unfold St.peek
  cases hn : s.known k with
  | none =>
    refine ⟨h.add hk hn, adds_add hn, by simp, fun _ => by simp [St.add]⟩
  | some b =>
    refine ⟨h, Adds.refl s, fun hb => by simp_all, fun hb => by simp_all⟩

theorem St.anyKey_spec {p : Prog} : ∀ {ks : List Nat} {s : St}, Ok p s → (∀ c ∈ ks, c < p.n) →
    Ok p (s.anyKey ks).2 ∧ Adds s (s.anyKey ks).2 ∧
      ((s.anyKey ks).1 = true → ∃ c ∈ ks, s.known c = some true) ∧
      ((s.anyKey ks).1 = false → ∀ c ∈ ks, (s.anyKey ks).2.known c = some false)
  | [], s, h, _ => ⟨h, Adds.refl s, by simp [St.anyKey], by simp [St.anyKey]⟩
  | k :: ks, s, h, hks => by
    obtain ⟨hok, ha, ht, hf⟩ := peek_spec h (hks k (by simp))
    unfold St.anyKey
    cases hb : (s.peek k).1 with
    | true =>
      have e : s.peek k = (true, (s.peek k).2) := by rw [← hb]
      rw [e]
      exact ⟨hok, ha, fun _ => ⟨k, by simp, ht hb⟩, by simp⟩
    | false =>
      have e : s.peek k = (false, (s.peek k).2) := by rw [← hb]
      rw [e]
      simp only
      obtain ⟨hok', ha', ht', hf'⟩ :=
        anyKey_spec (ks := ks) hok (fun c hc => hks c (by simp [hc]))
      refine ⟨hok', ha.trans ha', fun hr => ?_, fun hr => ?_⟩
      · obtain ⟨c, hc, hct⟩ := ht' hr
        exact ⟨c, by simp [hc], ha.noTrue c hct⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ha'.keep _ _ (hf hb)
        · exact hf' hr c hc

theorem St.item_spec {p : Prog} {s : St} {it : Item} (h : Ok p s) (hks : ∀ c ∈ it.keys, c < p.n) :
    Ok p (s.item it).2 ∧ Adds s (s.item it).2 ∧
      ((s.item it).1 = true → Prog.ItemEnds (fun c => s.known c = some true) it) ∧
      ((s.item it).1 = false → ClosedItem (s.item it).2 it) := by
  cases it with
  | call d ks =>
    cases d with
    | true => exact ⟨h, Adds.refl s, fun _ => .inl rfl, by simp [St.item]⟩
    | false =>
      obtain ⟨hok, ha, ht, hf⟩ := anyKey_spec (s := s) h hks
      simp only [St.item, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hok, ha, fun hr => .inr (ht hr), fun hr => ⟨rfl, hf hr⟩⟩
  | closure ks away =>
    obtain ⟨hok, ha, ht, hf⟩ := anyKey_spec (s := s) h hks
    simp only [St.item]
    refine ⟨hok, ha, fun hr => ?_, fun hr => ?_⟩
    · simp only [Bool.and_eq_true] at hr
      exact ⟨hr.2, ht hr.1⟩
    · intro ha'
      subst ha'
      simp only [Bool.and_true] at hr
      exact hf hr

theorem St.body_spec {p : Prog} : ∀ {its : List Item} {s : St}, Ok p s →
    (∀ it ∈ its, ∀ c ∈ it.keys, c < p.n) →
    Ok p (s.body its).2 ∧ Adds s (s.body its).2 ∧
      ((s.body its).1 = true → ∃ it ∈ its, Prog.ItemEnds (fun c => s.known c = some true) it) ∧
      ((s.body its).1 = false → ∀ it ∈ its, ClosedItem (s.body its).2 it)
  | [], s, h, _ => ⟨h, Adds.refl s, by simp [St.body], by simp [St.body]⟩
  | it :: its, s, h, hks => by
    obtain ⟨hok, ha, ht, hf⟩ := item_spec (s := s) (it := it) h (hks it (by simp))
    unfold St.body
    cases hb : (s.item it).1 with
    | true =>
      have e : s.item it = (true, (s.item it).2) := by rw [← hb]
      rw [e]
      exact ⟨hok, ha, fun _ => ⟨it, by simp, ht hb⟩, by simp⟩
    | false =>
      have e : s.item it = (false, (s.item it).2) := by rw [← hb]
      rw [e]
      simp only
      obtain ⟨hok', ha', ht', hf'⟩ :=
        body_spec (its := its) hok (fun i hi => hks i (by simp [hi]))
      refine ⟨hok', ha.trans ha', fun hr => ?_, fun hr => ?_⟩
      · obtain ⟨i, hi, hie⟩ := ht' hr
        refine ⟨i, by simp [hi], ?_⟩
        cases i with
        | call d ks =>
          rcases hie with hd | ⟨c, hc, hct⟩
          · exact .inl hd
          · exact .inr ⟨c, hc, ha.noTrue c hct⟩
        | closure ks away =>
          obtain ⟨haw, c, hc, hct⟩ := hie
          exact ⟨haw, c, hc, ha.noTrue c hct⟩
      · intro i hi
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ClosedItem.adds ha' (hf hb)
        · exact hf' hr i hi

/-- A read leaves the count of reads as it found it: only `visit` counts. -/
theorem St.body_reads : ∀ {its : List Item} {s : St}, (s.body its).2.reads = s.reads ∧
    (s.body its).2.settled = s.settled := by
  intro its
  induction its with
  | nil => intro s; simp [St.body]
  | cons it its ih =>
    intro s
    have hi : (s.item it).2.reads = s.reads ∧ (s.item it).2.settled = s.settled := by
      have hk : ∀ (ks : List Nat) (s : St), (s.anyKey ks).2.reads = s.reads ∧
          (s.anyKey ks).2.settled = s.settled := by
        intro ks
        induction ks with
        | nil => intro s; simp [St.anyKey]
        | cons k ks ihk =>
          intro s
          unfold St.anyKey St.peek
          cases hn : s.known k with
          | none =>
            simp only
            have := ihk (s.add k)
            simp_all [St.add]
          | some b =>
            cases b with
            | true => simp
            | false => simp only; exact ihk s
      cases it with
      | call d ks => cases d <;> simp [St.item, hk]
      | closure ks away => simp [St.item, hk]
    unfold St.body
    cases hb : (s.item it).1 with
    | true =>
      have e : s.item it = (true, (s.item it).2) := by rw [← hb]
      rw [e]; exact hi
    | false =>
      have e : s.item it = (false, (s.item it).2) := by rw [← hb]
      rw [e]
      simp only
      have := ih (s := (s.item it).2)
      exact ⟨this.1.trans hi.1, this.2.trans hi.2⟩

end Txbypass.Closer
