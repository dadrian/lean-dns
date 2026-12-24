import DNS.RFC.Rfc1034.Algorithms

/-!
# Requests in which no counter ran out

The resolver marks a state when the counter of a request runs out (`State.ranOut`). A request that ends without the
mark did not depend on its counter: with a larger counter it does the same. This is what lets the resolver remember a
failure (RFC 9520, 3.2): a request that failed without the mark fails with every larger counter too.
-/
namespace DNS
open RFC Rfc1034 Resolver

variable (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)

private theorem ite_pos' {α : Sort _} {c : Prop} [Decidable c] (h : c) {a b : α} : (if c then a else b) = a := by
  simp [h]

private theorem ite_neg' {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) {a b : α} : (if c then a else b) = b := by
  simp [h]

/-- The mark stays. -/
theorem ranOut_mono (counter : Nat) :
    (∀ SNAME STYPE state, state.ranOut = true →
      (request SBELT send ids choice counter SNAME STYPE state).2.ranOut = true) ∧
    (∀ SNAME STYPE SLIST state, state.ranOut = true →
      (ask SBELT send ids choice counter SNAME STYPE SLIST state).2.ranOut = true) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state _
      rw [request.eq_1]
    · intro SNAME STYPE SLIST state _
      rw [ask.eq_1]
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state marked
      rw [request.eq_2]
      dsimp only
      split
      · exact marked
      · split
        · exact ih_request _ _ _ marked
        · split
          · exact marked
          · exact ih_ask _ _ _ _ marked
    · intro SNAME STYPE SLIST state marked
      rw [ask.eq_2]
      dsimp only
      split
      · exact marked
      · split
        · exact ih_ask _ _ _ _ marked
        · split <;> exact ih_ask _ _ _ _ (by simp [marked])
      · split
        · exact ih_ask _ _ _ _ marked
        · next response _ =>
          generalize analyze _ _ SLIST.count _ response = analysis
          cases analysis with
          | answer result answers =>
            dsimp only
            split
            · exact ih_ask _ _ _ _ marked
            · exact marked
          | delegation rrs => exact ih_ask _ _ _ _ marked
          | «alias» target answers =>
            dsimp only
            split
            · exact ih_ask _ _ _ _ marked
            · exact ih_request _ _ _ marked
          | bizarre => exact ih_ask _ _ _ _ marked

/-- A request that ends without the mark began without it. -/
theorem unmarked_of_request {counter : Nat} {SNAME : Name} {STYPE : TYPE} {state : State}
    (h : (request SBELT send ids choice counter SNAME STYPE state).2.ranOut = false) : state.ranOut = false := by
  cases marked : state.ranOut with
  | false => rfl
  | true => rw [(ranOut_mono SBELT send ids choice counter).1 _ _ _ marked] at h; cases h

theorem unmarked_of_ask {counter : Nat} {SNAME : Name} {STYPE : TYPE} {SLIST : SLIST} {state : State}
    (h : (ask SBELT send ids choice counter SNAME STYPE SLIST state).2.ranOut = false) : state.ranOut = false := by
  cases marked : state.ranOut with
  | false => rfl
  | true => rw [(ranOut_mono SBELT send ids choice counter).2 _ _ _ _ marked] at h; cases h

/-- A request that ends without the mark does the same with one more on its counter. -/
theorem untainted_step (counter : Nat) :
    (∀ SNAME STYPE state, (request SBELT send ids choice counter SNAME STYPE state).2.ranOut = false →
      request SBELT send ids choice (counter + 1) SNAME STYPE state =
        request SBELT send ids choice counter SNAME STYPE state) ∧
    (∀ SNAME STYPE SLIST state, (ask SBELT send ids choice counter SNAME STYPE SLIST state).2.ranOut = false →
      ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
        ask SBELT send ids choice counter SNAME STYPE SLIST state) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state h
      rw [request.eq_1] at h
      cases h
    · intro SNAME STYPE SLIST state h
      rw [ask.eq_1] at h
      cases h
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state h
      rw [request.eq_2] at h
      conv => lhs; rw [request.eq_2]
      conv => rhs; rw [request.eq_2]
      dsimp only at h ⊢
      split at h
      · next c => rw [ite_pos' c, ite_pos' c]
      · next c =>
        rw [ite_neg' c, ite_neg' c]
        split at h
        · next target found =>
          exact ih_request _ _ _ h
        · next none =>
          split at h
          · next dead => rw [ite_pos' dead, ite_pos' dead]
          · next alive =>
            rw [ite_neg' alive, ite_neg' alive]
            exact ih_ask _ _ _ _ h
    · intro SNAME STYPE SLIST state h
      rw [ask.eq_2] at h
      conv => lhs; rw [ask.eq_2]
      conv => rhs; rw [ask.eq_2]
      dsimp only at h ⊢
      split at h
      · rfl
      · next host at_index =>
        split at h
        · next known =>
          rw [ite_pos' known, ite_pos' known]
          exact ih_ask _ _ _ _ h
        · next unknown =>
          rw [ite_neg' unknown, ite_neg' unknown]
          have key : (request SBELT send ids choice counter host .AAAA
              (request SBELT send ids choice counter host .A
                { state with choices := state.choices + 1, ranOut := false }).2).2.ranOut = false := by
            generalize request SBELT send ids choice counter host .A _ = first at h ⊢
            generalize request SBELT send ids choice counter host .AAAA first.2 = second at h ⊢
            obtain ⟨A, s1⟩ := first
            obtain ⟨AAAA, found⟩ := second
            dsimp only at h ⊢
            cases A <;> cases AAAA <;>
              (have unmarked := unmarked_of_ask SBELT send ids choice h
               simp only [Bool.or_eq_false_iff] at unmarked
               exact unmarked.2)
          rw [ih_request host .A _ (unmarked_of_request SBELT send ids choice key), ih_request host .AAAA _ key]
          generalize request SBELT send ids choice counter host .A _ = first at h ⊢
          generalize request SBELT send ids choice counter host .AAAA first.2 = second at h ⊢
          obtain ⟨A, s1⟩ := first
          obtain ⟨AAAA, found⟩ := second
          dsimp only at h ⊢
          cases A <;> cases AAAA <;> exact ih_ask _ _ _ _ h
      · next address at_index =>
        split at h
        · next silent =>
          exact ih_ask _ _ _ _ h
        · next response sent =>
          generalize analyze _ _ SLIST.count _ response = analysis at h ⊢
          cases analysis with
          | answer result answers =>
            dsimp only at h ⊢
            split at h
            · next longer =>
              rw [ite_pos' longer, ite_pos' longer]
              exact ih_ask _ _ _ _ h
            · next whole => rw [ite_neg' whole, ite_neg' whole]
          | delegation rrs => exact ih_ask _ _ _ _ h
          | «alias» target answers =>
            dsimp only at h ⊢
            split at h
            · next longer =>
              rw [ite_pos' longer, ite_pos' longer]
              exact ih_ask _ _ _ _ h
            · next whole =>
              rw [ite_neg' whole, ite_neg' whole]
              exact ih_request _ _ _ h
          | bizarre => exact ih_ask _ _ _ _ h

/-- A request that ends without the mark does the same with any larger counter. -/
theorem untainted_request {counter : Nat} {SNAME : Name} {STYPE : TYPE} {state : State}
    (h : (request SBELT send ids choice counter SNAME STYPE state).2.ranOut = false) (more : Nat) :
    request SBELT send ids choice (counter + more) SNAME STYPE state =
      request SBELT send ids choice counter SNAME STYPE state := by
  induction more with
  | zero => rfl
  | succ more ih =>
    rw [← Nat.add_assoc, (untainted_step SBELT send ids choice (counter + more)).1 SNAME STYPE state (by rw [ih]; exact h),
      ih]

end DNS
