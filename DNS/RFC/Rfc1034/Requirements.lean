import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.NameError

/-!
# RFC 1034: what it requires of the algorithms

This file is part of the module of RFC 1034, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

`nameError_of_noName` uses the proof in `DNS/Lookup/NameError.lean`, which is ours.
-/
namespace DNS.RFC.Rfc1034
open NameServer

/--
3.7.2: a name server must at least be able to understand an inverse query message and return a not-implemented
error response. The name server answers every query whose OPCODE is not QUERY with that error and no records.
-/
theorem notImplemented (zones : List Zone) (query : Message) (opcode : query.Header.OPCODE ≠ .QUERY) :
    let response := algorithm zones query
    response.Header.QR = true ∧ response.Header.RCODE = .NotImplemented ∧ response.Question = query.Question ∧
      response.Answer = [] ∧ response.Authority = [] ∧ response.Additional = [] := by
  unfold algorithm
  simp [opcode]

namespace Resolver

/--
5.2.2: a loop of aliases gives the client an error. `loop` is a set of names for each of which the cache has no
data of the type and has a CNAME record whose canonical name is in the set again. A request for a name of the set
follows the aliases until its counter runs out, and fails, whatever the limit on its work is and without a query.
The failure is not told from the other temporary failures.
-/
theorem aliasLoop_fails (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs)
    (choice : Choice) (STYPE : TYPE) (state : State) (loop : Name → Prop)
    (noData : ∀ name, loop name →
      ((state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).filter (·.TYPE = STYPE)) = [])
    (aliases : ∀ name, loop name → ∃ target, loop target ∧
      (state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).findSome? CNAME? = some target)
    (counter : Nat) (SNAME : Name) (inLoop : loop SNAME) :
    request SBELT send ids choice counter SNAME STYPE state = (.failure, { state with ranOut := true }) := by
  induction counter generalizing SNAME with
  | zero => rw [request.eq_1]
  | succ counter ih =>
    obtain ⟨target, target_in, found⟩ := aliases SNAME inLoop
    rw [request.eq_2]
    simp only [noData SNAME inLoop, found, Option.some_or, List.isEmpty_nil, not_true_eq_false, ↓reduceIte]
    exact ih target target_in

/--
5.2.2: an alias whose canonical name gives an error gives the client that error. When the cache has no data of
the type for SNAME and has a CNAME record for it, step 1 goes on with the canonical name, and what the request for
that name returns is returned for SNAME: a name error if the canonical name does not exist, a failure if it cannot
be resolved.
-/
theorem alias_cached (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (state : State) {target : Name}
    (noData : ((state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).filter (·.TYPE = STYPE)) = [])
    (cached : (state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).findSome? CNAME? = some target) :
    request SBELT send ids choice (counter + 1) SNAME STYPE state =
      request SBELT send ids choice counter target STYPE state := by
  rw [request.eq_2]
  simp only [noData, cached, Option.some_or, List.isEmpty_nil, not_true_eq_false, ↓reduceIte]

/--
5.2.2: the same when a response shows the alias (step 4c). The resolver caches the CNAME records and goes to step
1 with the canonical name, and what the request for that name returns is returned for SNAME. `received` is the
response that step 3 takes from the address that it chooses, and `whole` says that the query has the original
question: an alias at a part of SNAME, in the response to a query for that part alone (RFC 9156), is not followed.
-/
theorem alias_received (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {address : Address}
    {response : Message} {target : Name} {answers : List RR}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.address address))
    (whole : Rfc9156.question SNAME STYPE SLIST.count.toNat SLIST.added = (SNAME, STYPE))
    (received : (if (state.silent.any fun entry => entry.1 = address ∧ entry.2.1 ≈ SNAME ∧ entry.2.2 = STYPE) = true
      then none
      else (send address (query SNAME STYPE (ids state.choices))).filter fun response =>
        ¬ (response.Header.ID ≠ (query SNAME STYPE (ids state.choices)).Header.ID ∨ response.Header.QR = false ∨
          response.Question ≠ (query SNAME STYPE (ids state.choices)).Question)) = some response)
    (isAlias : analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response =
      .alias target answers) :
    ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
      request SBELT send ids choice counter target STYPE
        { state with choices := state.choices + 1, CACHE.answers := CACHE.add state.CACHE.answers answers,
                     failed := [] } := by
  rw [ask.eq_2]
  simp only [chosen, whole]
  rw [received]
  simp only [isAlias, ite_whole]

/--
5.2.2: a name error from an authoritative server is the result of the request (step 4a), and so is every other
answer. With `alias_cached` and `alias_received`, an alias to a name that does not exist gives the client the name
error. That the name server sends a name error for such an alias is `Rfc6604.rcode_finalCycle`. `whole` says that
the query has the original question: a name error for a part of SNAME, in the response to a query for that part
alone (RFC 9156), is not the result.
-/
theorem answer_received (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {address : Address}
    {response : Message} {result : Result} {answers : List RR}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.address address))
    (whole : Rfc9156.question SNAME STYPE SLIST.count.toNat SLIST.added = (SNAME, STYPE))
    (received : (if (state.silent.any fun entry => entry.1 = address ∧ entry.2.1 ≈ SNAME ∧ entry.2.2 = STYPE) = true
      then none
      else (send address (query SNAME STYPE (ids state.choices))).filter fun response =>
        ¬ (response.Header.ID ≠ (query SNAME STYPE (ids state.choices)).Header.ID ∨ response.Header.QR = false ∨
          response.Question ≠ (query SNAME STYPE (ids state.choices)).Question)) = some response)
    (isAnswer : analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response =
      .answer result answers) :
    (ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state).1 = result := by
  rw [ask.eq_2]
  simp only [chosen, whole]
  rw [received]
  simp only [isAnswer, ite_whole]

/--
5.2.2: step 4 takes an authoritative name error, in a response with no CNAME record for SNAME and no DNAME record
above it (RFC 6672, 3.4.1), as the answer that the name does not exist.
-/
theorem analyze_nameError (SNAME : Name) (STYPE : TYPE) (count : Int) (query response : Message)
    (same : ¬ (response.Header.ID ≠ query.Header.ID ∨ response.Header.QR = false ∨
      response.Question ≠ query.Question))
    (whole : response.Header.TC = false) (authoritative : response.Header.AA = true)
    (code : response.Header.RCODE = .NameError)
    (noAlias : ((response.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME? = none)
    (noDNAME : ((response.Answer.filter (·.CLASS = .IN)).filter fun rr =>
      rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME) = []) :
    analyze SNAME STYPE count query response = .answer .nameError [] := by
  unfold analyze
  simp only [same, whole, authoritative, code, noAlias, noDNAME, List.findSome?_nil, Option.or_none, ↓reduceIte,
    Bool.false_eq_true]

/--
5.2.2: an alias to a name that does not exist gives the client a name error, and so does a name that does not
exist itself. This is the statement on the zones: if they are well formed and the name servers serve them as far
as a lookup of the name needs (`Network.ServesFor`), the resolver's algorithm returns a name error for the
addresses of a name that does not exist (`Database.NoName`), whatever it chooses on the way, when the limit on its
work is large enough. An empty non-terminal exists, and is not such a name (RFC 4592, 2.2.2).
-/
theorem nameError_of_noName (db : Database) (net : Network) (wf : db.WellFormed) (host : Name)
    (serves : net.ServesFor db host) (absent : db.NoName host) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : IDs) (choice : Choice) (STYPE : TYPE), STYPE = .A ∨ STYPE = .AAAA →
      result net.SBELT net.send limit ids choice host STYPE = .nameError :=
  result_nameError db net wf host serves absent

end Resolver

end DNS.RFC.Rfc1034
