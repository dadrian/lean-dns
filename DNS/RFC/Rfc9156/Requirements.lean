import DNS.RFC.Rfc1123.Requirements
import DNS.Lookup

/-!
# RFC 9156: what it requires of the resolver

This file is part of the module of RFC 9156, and its clauses are in the same table. The theorems are about the
resolver's algorithm (RFC 1034, 5.3.3) in `DNS/RFC/Rfc1034/Algorithms.lean`, whose step 3 sends the question of
`Rfc9156.question`.
-/
namespace DNS.RFC.Rfc9156
open Rfc1034 Resolver

/--
2.3: the number of queries that a request sends is limited, and the limit does not depend on the number of labels
of the name. The resolver makes a choice for every query that it sends, and it makes fewer than `3 ^ limit` of
them, whatever the name is and whatever the servers respond (RFC 1123, 6.1.3.3): each query for a part of the name
takes one from the counter of the request (RFC 1035, 7.1), like every other query.
-/
theorem queries_limited (SBELT : List Address) (send : Address → Message → Option Message) (limit : Nat)
    (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) :
    (request SBELT send ids choice limit SNAME STYPE {}).2.choices < 3 ^ limit :=
  Rfc1123.work_bounded SBELT send limit ids choice SNAME STYPE

/--
3, steps 6c, 6d and 4: after an answer to a query for a part of SNAME, the name servers of the same zone are asked
for one label more. `asking` is the question that step 3 of the resolver sends, and it is not the original one.
`received` is the response that the resolver takes from the address that it chooses. If step 4 finds in it an
answer, which may be data, no data or a name error, or an alias, the request goes on with the same SLIST, with one
more label added, and with the cache as it was: nothing of the response is returned or cached, the alias is not
followed (6c), and the name error does not end the request (6d, for a resolver without RFC 8020).
-/
theorem part_answered (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {address : Address}
    {response : Message} {asking : Name × TYPE}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.address address))
    (sends : question SNAME STYPE SLIST.count.toNat SLIST.added = asking) (part : asking ≠ (SNAME, STYPE))
    (received : (if (state.silent.any fun entry =>
        entry.1 = address ∧ entry.2.1 ≈ asking.1 ∧ entry.2.2 = asking.2) = true
      then none
      else (send address (query asking.1 asking.2 (ids state.choices))).filter fun response =>
        ¬ (response.Header.ID ≠ (query asking.1 asking.2 (ids state.choices)).Header.ID ∨
          response.Header.QR = false ∨
          response.Question ≠ (query asking.1 asking.2 (ids state.choices)).Question)) = some response)
    (answered : (∃ result answers, analyze asking.1 asking.2 SLIST.count
        (query asking.1 asking.2 (ids state.choices)) response = .answer result answers) ∨
      ∃ target answers, analyze asking.1 asking.2 SLIST.count
        (query asking.1 asking.2 (ids state.choices)) response = .alias target answers) :
    ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
      ask SBELT send ids choice counter SNAME STYPE { SLIST with added := SLIST.added + 1 }
        { state with choices := state.choices + 1 } := by
  subst sends
  rw [ask.eq_2]
  simp only [chosen]
  rw [received]
  rcases answered with ⟨result, answers, eq⟩ | ⟨target, answers, eq⟩ <;>
    simp only [eq, part, ne_eq, not_false_eq_true, ↓reduceIte]

/--
3, step 6a: after a referral, the resolver caches the delegation and starts again from the closest delegation point
that it now knows. This is step 4b of RFC 1034, 5.3.3, and it is the same whether the query asked for a part of
SNAME or for the original question: step 2 gives the name servers anew, for SNAME.
-/
theorem referral_cached (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (SLIST : SLIST) (state : State) {address : Address}
    {response : Message} {asking : Name × TYPE} {rrs : List RR}
    (chosen : SLIST.entries[choice state.choices % SLIST.entries.length]? = some (.address address))
    (sends : question SNAME STYPE SLIST.count.toNat SLIST.added = asking)
    (received : (if (state.silent.any fun entry =>
        entry.1 = address ∧ entry.2.1 ≈ asking.1 ∧ entry.2.2 = asking.2) = true
      then none
      else (send address (query asking.1 asking.2 (ids state.choices))).filter fun response =>
        ¬ (response.Header.ID ≠ (query asking.1 asking.2 (ids state.choices)).Header.ID ∨
          response.Header.QR = false ∨
          response.Question ≠ (query asking.1 asking.2 (ids state.choices)).Question)) = some response)
    (referral : analyze asking.1 asking.2 SLIST.count (query asking.1 asking.2 (ids state.choices)) response =
      .delegation rrs) :
    ask SBELT send ids choice (counter + 1) SNAME STYPE SLIST state =
      ask SBELT send ids choice counter SNAME STYPE
        (bestServers SBELT { state.CACHE with delegations := CACHE.add state.CACHE.delegations rrs } SNAME)
        { state with
          choices := state.choices + 1
          CACHE.delegations := CACHE.add state.CACHE.delegations rrs
          failed := []
          cut := wholeZone { state.CACHE with delegations := CACHE.add state.CACHE.delegations rrs } SNAME } := by
  subst sends
  rw [ask.eq_2]
  simp only [chosen]
  rw [received]
  simp only [referral]

/--
3, steps 1 and 2: the name servers that step 2 of the resolver gives have not been asked yet, so CHILD starts one
label below the closest delegation point, also after a referral.
-/
theorem ancestor_fresh (SBELT : List Address) (cache : CACHE) (SNAME : Name) :
    (bestServers SBELT cache SNAME).added = 0 :=
  bestServers_added SBELT cache SNAME

/--
3: name resolution with QNAME minimisation gives the right answer. This is the top-level statement of
`DNS/Lookup.lean`, for the resolver that sends the questions of `Rfc9156.question`: if the zones are well formed and
the name servers serve them as far as a lookup of the host needs, the lookup finds exactly the addresses that the
zones give for the host, whatever it chooses on the way, when the limit on its work is large enough.
-/
theorem minimised_lookup (db : Database) (net : Network) (wf : db.WellFormed) (host : Name)
    (serves : net.ServesFor db host) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : IDs) (choice : Choice),
      ∃ found, lookup net limit ids choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a :=
  lookup_eq_addresses db net wf host serves

end DNS.RFC.Rfc9156
