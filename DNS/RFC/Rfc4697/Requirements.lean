import DNS.RFC.Rfc1034.Algorithms

/-!
# RFC 4697: what it requires of the resolver

This file is part of the module of RFC 4697, and its clauses are in the same table. The theorem is about the
resolver's algorithm (RFC 1034, 5.3.3) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc4697
open Rfc1034 Resolver

private theorem run_congr {SBELT : List Address} {send send' : Address → Message → Option Message} {ids : IDs}
    {choice : Choice}
    (same : ∀ address query, query.Question.QTYPE ≠ .NS → send address query = send' address query) :
    ∀ counter STYPE, STYPE ≠ .NS →
      (∀ SNAME state, request SBELT send ids choice counter SNAME STYPE state =
        request SBELT send' ids choice counter SNAME STYPE state) ∧
      ∀ SNAME SLIST state, ask SBELT send ids choice counter SNAME STYPE SLIST state =
        ask SBELT send' ids choice counter SNAME STYPE SLIST state := by
  intro counter
  induction counter with
  | zero => simp [request, ask]
  | succ counter ih =>
    intro STYPE notNS
    -- The query asks for the type STYPE or, for a part of SNAME, for the type A (RFC 9156, 2.1).
    have sent address SNAME n labels added :
        send address (query (Rfc9156.question SNAME STYPE labels added).1
          (Rfc9156.question SNAME STYPE labels added).2 n) =
        send' address (query (Rfc9156.question SNAME STYPE labels added).1
          (Rfc9156.question SNAME STYPE labels added).2 n) := by
      refine same _ _ ?_
      show (Rfc9156.question SNAME STYPE labels added).2 ≠ .NS
      unfold Rfc9156.question
      split
      · nofun
      · exact notNS
    have A := (ih .A (by decide)).1
    have AAAA := (ih .AAAA (by decide)).1
    simp only [request, ask, (ih STYPE notNS).1, (ih STYPE notNS).2, A, AAAA, sent, implies_true, and_self]

/--
2.1.1: the resolver never sends a query for NS records of its own accord, to the servers of a parent zone or to
others: unless it was asked for NS records, what a server would respond to such a query makes no difference to it.
-/
theorem NS_notQueried {SBELT : List Address} {send send' : Address → Message → Option Message}
    (same : ∀ address query, query.Question.QTYPE ≠ .NS → send address query = send' address query)
    (limit : Nat) (ids : IDs) (choice : Choice) (SNAME : Name) {STYPE : TYPE} (notNS : STYPE ≠ .NS) :
    result SBELT send limit ids choice SNAME STYPE = result SBELT send' limit ids choice SNAME STYPE := by
  unfold result
  rw [(run_congr same limit STYPE notNS).1]

end DNS.RFC.Rfc4697
