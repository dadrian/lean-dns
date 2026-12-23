import DNS.RFC.Rfc1034.Algorithms

/-!
# RFC 1035: what it requires of the algorithms

This file is part of the module of RFC 1035, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

The file is apart from `DNS/RFC/Rfc1035.lean` because the algorithms are transcribed after that one.
-/
namespace DNS.RFC.Rfc1035
open Rfc1034 Resolver

/-- A truncated response is of no use to step 4 of the resolver. -/
private theorem analyze_truncated (SNAME : Name) (STYPE : TYPE) (count : Int) (query : Message) {response : Message}
    (truncated : response.Header.TC = true) : analyze SNAME STYPE count query response = .bizarre := by
  unfold analyze
  simp only [truncated, ↓reduceIte, ite_self]

/--
7.4: when a response is truncated, the resolver does not cache a possibly partial set of RRs: it caches nothing of
the response. If the address that the resolver chooses in step 3 sends a truncated response to its query, the
request goes on as from step 4d, with the cache as it was and with the other entries of SLIST.
-/
theorem truncated_notCached (SBELT : List Address) (send : Address → Message → Option Message) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {address : Address}
    {response : Message}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.address address))
    (received : send address (Resolver.query SNAME STYPE state.choices) = some response)
    (truncated : response.Header.TC = true) :
    ask SBELT send choice (counter + 1) SNAME STYPE SLIST state =
      ask SBELT send choice counter SNAME STYPE
        { SLIST with entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
        { state with choices := state.choices + 1 } := by
  rw [ask.eq_2]
  simp only [chosen, received, analyze_truncated _ _ _ _ truncated]

end DNS.RFC.Rfc1035
