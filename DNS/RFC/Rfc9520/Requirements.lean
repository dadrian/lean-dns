import DNS.RFC.Rfc1034.Algorithms
import DNS.RFC.Rfc9520

/-!
# RFC 9520: what it requires of the resolver

This file is part of the module of RFC 9520, and its clauses are in the same table. The theorems are about the
resolver's algorithm (RFC 1034, 5.3.3) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc9520
open Rfc1034 Resolver

/-- What the resolver remembers of the addresses that gave no response is not forgotten during a request. -/
private theorem silent_kept (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (entry : Address × Name × TYPE) (counter : Nat) :
    (∀ SNAME STYPE state, entry ∈ state.silent → entry ∈ (request SBELT send ids choice counter SNAME STYPE state).2.silent) ∧
    (∀ SNAME STYPE SLIST state, entry ∈ state.silent →
      entry ∈ (ask SBELT send ids choice counter SNAME STYPE SLIST state).2.silent) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state mem
      rw [request.eq_1]
      exact mem
    · intro SNAME STYPE SLIST state mem
      rw [ask.eq_1]
      exact mem
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state mem
      rw [request.eq_2]
      dsimp only
      split
      · exact mem
      · split
        · exact ih_request _ _ _ mem
        · exact ih_ask _ _ _ _ mem
    · intro SNAME STYPE SLIST state mem
      rw [ask.eq_2]
      dsimp only
      split
      · exact mem
      · next host _ =>
        split
        · exact ih_ask _ _ _ _ mem
        have h1 := ih_request host .A { state with choices := state.choices + 1, ranOut := false } mem
        have h2 := ih_request host .AAAA _ h1
        split <;> exact ih_ask _ _ _ _ h2
      · split
        · exact ih_ask _ _ _ _ (List.mem_cons_of_mem _ mem)
        · next response _ =>
          generalize analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response = analysis
          cases analysis with
          | answer result answers => exact mem
          | delegation rrs => exact ih_ask _ _ _ _ mem
          | «alias» target answers => exact ih_request _ _ _ mem
          | bizarre => exact ih_ask _ _ _ _ mem

private theorem run_same (SBELT : List Address) {send other : Address → Message → Option Message}
    (ids : IDs) (choice : Choice) {address : Address} {name : Name} {type : TYPE}
    (same : ∀ a query, send a query = other a query ∨
      (a = address ∧ query.Question.QNAME ≈ name ∧ query.Question.QTYPE = type)) (counter : Nat) :
    (∀ SNAME STYPE state, (address, name, type) ∈ state.silent →
      request SBELT send ids choice counter SNAME STYPE state = request SBELT other ids choice counter SNAME STYPE state) ∧
    (∀ SNAME STYPE SLIST state, (address, name, type) ∈ state.silent →
      ask SBELT send ids choice counter SNAME STYPE SLIST state =
        ask SBELT other ids choice counter SNAME STYPE SLIST state) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state _
      rw [request.eq_1, request.eq_1]
    · intro SNAME STYPE SLIST state _
      rw [ask.eq_1, ask.eq_1]
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    have kept := silent_kept SBELT send ids choice (address, name, type) counter
    constructor
    · intro SNAME STYPE state mem
      rw [request.eq_2, request.eq_2]
      dsimp only
      split
      · rfl
      · split
        · exact ih_request _ _ _ mem
        · exact ih_ask _ _ _ _ mem
    · intro SNAME STYPE SLIST state mem
      rw [ask.eq_2, ask.eq_2]
      dsimp only
      split
      · rfl
      · next host _ =>
        split
        · exact ih_ask _ _ _ _ mem
        have mem1 : (address, name, type) ∈
            ({ state with choices := state.choices + 1, ranOut := false } : State).silent := mem
        have e1 := ih_request host .A _ mem1
        have k1 := kept.1 host .A _ mem1
        have e2 := ih_request host .AAAA _ k1
        have k2 := kept.1 host .AAAA _ k1
        rw [← e1, ← e2]
        generalize request SBELT send ids choice counter host .A _ = first at k1 k2 ⊢
        generalize request SBELT send ids choice counter host .AAAA first.2 = second at k2 ⊢
        obtain ⟨A, s1⟩ := first
        obtain ⟨AAAA, s2⟩ := second
        cases A <;> cases AAAA <;> exact ih_ask _ _ _ _ k2
      · next address' _ =>
        by_cases asked : (state.silent.any fun entry =>
            entry.1 = address' ∧ entry.2.1 ≈ SNAME ∧ entry.2.2 = STYPE) = true
        · simp only [asked, ↓reduceIte]
          exact ih_ask _ _ _ _ (List.mem_cons_of_mem _ mem)
        · have sent : send address' (query SNAME STYPE (ids state.choices)) =
              other address' (query SNAME STYPE (ids state.choices)) := by
            rcases same address' (query SNAME STYPE (ids state.choices)) with eq | ⟨rfl, at_name, rfl⟩
            · exact eq
            · exact absurd (List.any_eq_true.2 ⟨_, mem, decide_eq_true ⟨rfl, Setoid.symm at_name, rfl⟩⟩) asked
          rw [← sent]
          split
          · exact ih_ask _ _ _ _ (List.mem_cons_of_mem _ mem)
          · next response _ =>
            generalize analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response = analysis
            cases analysis with
            | answer result answers => rfl
            | delegation rrs => exact ih_ask _ _ _ _ mem
            | «alias» target answers => exact ih_request _ _ _ mem
            | bizarre => exact ih_ask _ _ _ _ mem

/--
3.1: a query is not sent again to an address that gave no response to it. Once the resolver has the address with the
name and type of the query among those that gave no response (`State.silent`), the rest of the request does not
depend on what the address would respond to a query for that name and type: `send` and `other` may differ there.
Step 3 of the resolver puts the address there when no response comes, so the query goes to it once, where the text
allows three times.
-/
theorem silent_notAsked (SBELT : List Address) {send other : Address → Message → Option Message}
    (ids : IDs) (choice : Choice) {address : Address} {name : Name} {type : TYPE}
    (same : ∀ a query, send a query = other a query ∨
      (a = address ∧ query.Question.QNAME ≈ name ∧ query.Question.QTYPE = type))
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (state : State) (silent : (address, name, type) ∈ state.silent) :
    request SBELT send ids choice counter SNAME STYPE state = request SBELT other ids choice counter SNAME STYPE state :=
  (run_same SBELT ids choice same counter).1 SNAME STYPE state silent

/-- 3.1: when no response comes from the address that step 3 chooses, the resolver remembers it for the query. -/
theorem silent_remembered (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {address : Address}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.address address))
    (none : send address (query SNAME STYPE (ids state.choices)) = none) :
    ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
      ask SBELT send ids choice counter SNAME STYPE
        { SLIST with entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
        { state with choices := state.choices + 1, silent := (address, SNAME, STYPE) :: state.silent } := by
  rw [ask.eq_2]
  simp [chosen, none]

/--
3.2: a failure to find the addresses of a name server is remembered. When step 3 chooses a name server and a
request for its addresses fails, and no counter ran out during the two requests, the resolver goes on with the name
among those that failed (`State.failed`). A failure after a counter ran out is not remembered: with more work the
request might not have failed.
-/
theorem failed_remembered (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {host : Name}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.server host))
    (new : host ∉ state.failed) {A AAAA : Result} {found1 found : State}
    (first : request SBELT send ids choice counter host .A { state with choices := state.choices + 1, ranOut := false } =
      (A, found1))
    (second : request SBELT send ids choice counter host .AAAA found1 = (AAAA, found))
    (failure : A = .failure ∨ AAAA = .failure) (unmarked : found.ranOut = false) :
    ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
      ask SBELT send ids choice counter SNAME STYPE
        { SLIST with entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
        { state with choices := found.choices, silent := found.silent, failed := host :: state.failed } := by
  rw [ask.eq_2]
  simp only [chosen, new, ↓reduceIte, first, second, unmarked, Bool.or_false, Bool.false_eq_true]
  rcases failure with rfl | rfl
  · rfl
  · cases A <;> rfl

/--
3.2: the addresses of a name server are not looked for again after the failure. When step 3 chooses a name server
that is among those that failed, the resolver drops it and goes on with the other servers: no request for its
addresses is made, so no query is sent for them. Steps 4a, 4b and 4c forget the failures, since the cache changes
there, and with other records in the cache a request for the addresses may not fail.
-/
theorem failed_notAsked (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {host : Name}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.server host))
    (known : host ∈ state.failed) :
    ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
      ask SBELT send ids choice counter SNAME STYPE
        { SLIST with entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
        { state with choices := state.choices + 1 } := by
  rw [ask.eq_2]
  simp only [chosen, known, ↓reduceIte]

end DNS.RFC.Rfc9520
