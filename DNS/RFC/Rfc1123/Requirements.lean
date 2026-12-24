import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup

/-!
# RFC 1123: what it requires of the resolver

This file is part of the module of RFC 1123, and its clauses are in the same table. The theorems are about the
resolver's algorithm (RFC 1034, 5.3.3) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc1123
open Rfc1034 Resolver

/-- Both parts of the resolver's algorithm depend only on the responses to the queries of `Resolver.query`. -/
private theorem run_congr {SBELT : List Address} {send send' : Address → Message → Option Message} {ids : IDs}
    {choice : Choice}
    (same : ∀ address SNAME STYPE n, send address (query SNAME STYPE n) = send' address (query SNAME STYPE n)) :
    ∀ counter,
      (∀ SNAME STYPE state, request SBELT send ids choice counter SNAME STYPE state =
        request SBELT send' ids choice counter SNAME STYPE state) ∧
      ∀ SNAME STYPE SLIST state, ask SBELT send ids choice counter SNAME STYPE SLIST state =
        ask SBELT send' ids choice counter SNAME STYPE SLIST state := by
  intro counter
  induction counter with
  | zero => simp [request, ask]
  | succ counter ih => simp only [request, ask, ih.1, ih.2, same, implies_true, and_self]

/--
6.1.2.2: the resolver, which is asked for Internet data, uses QCLASS=IN in every query: what a server would respond to
a query of another class makes no difference to it.
-/
theorem queries_use_IN {SBELT : List Address} {send send' : Address → Message → Option Message}
    (same : ∀ address query, query.Question.QCLASS = .IN → send address query = send' address query)
    (limit : Nat) (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) :
    result SBELT send limit ids choice SNAME STYPE = result SBELT send' limit ids choice SNAME STYPE := by
  unfold result
  rw [(run_congr (fun address SNAME STYPE n => same address (query SNAME STYPE n) rfl) limit).1]

private theorem run_bounded (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice) :
    ∀ counter,
      (∀ SNAME STYPE state, (request SBELT send ids choice counter SNAME STYPE state).2.choices + 1 ≤
        state.choices + 3 ^ counter) ∧
      ∀ SNAME STYPE SLIST state, (ask SBELT send ids choice counter SNAME STYPE SLIST state).2.choices + 1 ≤
        state.choices + 3 ^ counter := by
  intro counter
  induction counter with
  | zero => simp [request, ask]
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    have pos : 0 < 3 ^ counter := Nat.pow_pos (by decide)
    have step : 3 ^ (counter + 1) = 3 * 3 ^ counter := by rw [Nat.pow_succ, Nat.mul_comm]
    constructor
    · intro SNAME STYPE state
      simp only [request]
      split
      · simp only; omega
      · split
        · have := ih_request ‹_› STYPE state; omega
        · split
          · simp only; omega
          · have := ih_ask SNAME STYPE (bestServers SBELT state.CACHE SNAME)
              { state with cut := wholeZone state.CACHE SNAME }
            simp only at this
            omega
    · intro SNAME STYPE SLIST state
      simp only [ask]
      split
      · simp only; omega
      · rename_i host _
        split
        · refine Nat.le_trans (ih_ask _ _ _ _) ?_; simp only; omega
        have first := ih_request host .A { state with choices := state.choices + 1, ranOut := false }
        have second := ih_request host .AAAA
          (request SBELT send ids choice counter host .A { state with choices := state.choices + 1, ranOut := false }).2
        simp only at first
        split <;> refine Nat.le_trans (ih_ask _ _ _ _) ?_ <;> (try simp only) <;> omega
      · split
        · refine Nat.le_trans (ih_ask _ _ _ _) ?_; simp only; omega
        · split
          · split
            · refine Nat.le_trans (ih_ask _ _ _ _) ?_; simp only; omega
            · simp only; omega
          · refine Nat.le_trans (ih_ask _ _ _ _) ?_; simp only; omega
          · split
            · refine Nat.le_trans (ih_ask _ _ _ _) ?_; simp only; omega
            · refine Nat.le_trans (ih_request _ _ _) ?_; simp only; omega
          · refine Nat.le_trans (ih_ask _ _ _ _) ?_; simp only; omega

/--
6.1.3.3 (1): the resources that a request consumes have a finite bound, whatever the servers respond. The resolver
makes a choice for every query that it sends and for every name server whose addresses it looks for, and it makes fewer
than `3 ^ limit` of them.
-/
theorem work_bounded (SBELT : List Address) (send : Address → Message → Option Message) (limit : Nat)
    (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) :
    (request SBELT send ids choice limit SNAME STYPE {}).2.choices < 3 ^ limit := by
  have := (run_bounded SBELT send ids choice limit).1 SNAME STYPE {}
  simp only at this
  omega

/-- With addresses alone in SLIST and no response from any, the servers are used up and the request fails. -/
private theorem ask_silent (SBELT : List Address) (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) :
    ∀ counter SLIST state, (∀ entry ∈ SLIST.entries, ∃ address, entry = .address address) →
      (ask SBELT (fun _ _ => none) ids choice counter SNAME STYPE SLIST state).1 = .failure := by
  intro counter
  induction counter with
  | zero => simp [ask]
  | succ counter ih =>
    intro SLIST state addresses
    simp only [ask]
    split
    · rfl
    · rename_i host found
      obtain ⟨_, eq⟩ := addresses _ (List.mem_of_getElem? found)
      cases eq
    · split
      · exact ih _ _ fun entry mem => addresses entry (List.mem_of_mem_eraseIdx mem)
      · next sent =>
        split at sent
        · cases sent
        · simp [Option.filter] at sent

/--
6.1.3.3 (2): if no response comes to any query, the resolver gives up and returns a soft error, and not a name error
or an empty answer.
-/
theorem silence_fails (SBELT : List Address) (limit : Nat) (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) :
    result SBELT (fun _ _ => none) limit ids choice SNAME STYPE = .failure := by
  unfold result
  cases limit with
  | zero => simp [request]
  | succ counter =>
    have empty : bestServers SBELT {} SNAME = { count := -1, entries := SBELT.map .address } := by
      simp [bestServers, List.findSome?_eq_none_iff.2]
    simp only [request, List.filter_nil, List.isEmpty_nil, not_true_eq_false, ite_false, List.findSome?_nil]
    refine ask_silent SBELT ids choice SNAME STYPE counter _ _ ?_
    simp [empty]

/--
6.1.3.7: the resolver continues to provide service for the reachable part of the name space when root servers or
other servers are unavailable. If the zones are well formed and the resolver can reach a name server that works for
each zone that a lookup of the host needs (`Network.ServesFor`), the lookup finds exactly the addresses of the host,
with a limit that is large enough, whatever name servers of the other zones are down. This is the top-level
statement, `lookup_eq_addresses` in `DNS/Lookup.lean`.
-/
theorem serves_reachablePart (db : Database) (net : Network) (wf : db.WellFormed) (host : Name)
    (serves : net.ServesFor db host) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : IDs) (choice : Choice),
      ∃ found, lookup net limit ids choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a :=
  lookup_eq_addresses db net wf host serves

/--
6.1.3.7: for the rest of the name space the resolver gives a temporary failure. Whatever name servers are down, and
whatever the limit and the choices, a lookup fails or finds exactly the addresses of the host: it never gives a
wrong answer for a name that it cannot reach.
-/
theorem fails_or_right (db : Database) (net : Network) (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (limit : Nat) (ids : IDs) (choice : Choice) (host : Name) :
    lookup net limit ids choice host = none ∨
      ∃ found, lookup net limit ids choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a := by
  cases h : lookup net limit ids choice host with
  | none => exact .inl rfl
  | some found => exact .inr ⟨found, rfl, lookup_sound wf only limit ids choice host h⟩

end DNS.RFC.Rfc1123
