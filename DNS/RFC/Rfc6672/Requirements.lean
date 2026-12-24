import DNS.RFC.Rfc6672
import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.NameServer

/-!
# RFC 6672: what it requires of the algorithms

This file is part of the module of RFC 6672, and its clauses are in the same table. Each theorem is a requirement of
the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`, which have the revised steps of
3.2 and 3.4.1.

It uses the lemmas on step 3b of the name server in `DNS/Lookup/NameServer.lean`, which is ours. That a lookup
through DNAME records gives the addresses of the name at their end is part of `lookup_eq_addresses`, in
`DNS/Host.lean`.
-/
namespace DNS.RFC.Rfc6672
open Rfc1034 NameServer Resolver

private theorem no_cut {zone : Zone} {QNAME : Name} (authority : Zone.IsAuthoritativeFor zone QNAME) :
    ((ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name) = none := by
  cases h : (ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name with
  | none => rfl
  | some cut =>
    obtain ⟨is_cut, below⟩ := cut_eq_some h
    exact absurd below ((Zone.isAuthoritativeFor_iff.1 authority).2 cut is_cut)

/--
3.1, 3.2: a server that performs a DNAME substitution includes the DNAME record in the answer section, and
synthesizes a CNAME record and includes it too. When the matching for QNAME ends at a label that does not exist,
and the last label matched has the DNAME record `dname` (`NameServer.redirection`), which leads from QNAME to
`target`, the answer section begins with the DNAME record and the CNAME record synthesized from it. What follows
is what the name server finds for the target, or its beginning.

`zone` is the zone of step 2, and it is authoritative for QNAME, so that the matching ends in part c.
-/
theorem dname_synthesized {zones : List Zone} (query : Message) (opcode : query.Header.OPCODE = .QUERY)
    {zone : Zone} (nearest : nearestZone zones query.Question.QCLASS query.Question.QNAME = some zone)
    (authority : Zone.IsAuthoritativeFor zone query.Question.QNAME) {dname : RR}
    (found : redirection zone query.Question.QNAME = some dname) {target : Name}
    (leads : redirected query.Question.QNAME dname = some target) :
    ∃ rest, (NameServer.algorithm zones query).Answer = dname :: synthesize dname query.Question.QNAME target :: rest := by
  have answer : (NameServer.algorithm zones query).Answer = (search zones query.Question.QTYPE query.Question.QCLASS
      (aliasLimit zones) query.Question.QNAME).Answer := by
    unfold NameServer.algorithm
    simp [opcode]
  rw [answer]
  cases aliasLimit zones with
  | zero =>
    rw [search]
    simp only [nearest, no_cut authority, found, leads]
    exact ⟨_, rfl⟩
  | succ n =>
    rw [search]
    simp only [nearest, no_cut authority, found, leads]
    split
    · exact ⟨_, rfl⟩
    · split <;> exact ⟨_, rfl⟩

/--
3.1: servers must be able to answer a query for a synthesized CNAME. For the QTYPE CNAME and a QNAME from which a
DNAME record leads to `target`, the answer section is the DNAME record and the CNAME record synthesized from it.
-/
theorem cname_synthesized {zones : List Zone} (query : Message) (opcode : query.Header.OPCODE = .QUERY)
    (type : query.Question.QTYPE = .CNAME)
    {zone : Zone} (nearest : nearestZone zones query.Question.QCLASS query.Question.QNAME = some zone)
    (authority : Zone.IsAuthoritativeFor zone query.Question.QNAME) {dname : RR}
    (found : redirection zone query.Question.QNAME = some dname) {target : Name}
    (leads : redirected query.Question.QNAME dname = some target) :
    (NameServer.algorithm zones query).Answer = [dname, synthesize dname query.Question.QNAME target] := by
  have answer : (NameServer.algorithm zones query).Answer = (search zones query.Question.QTYPE query.Question.QCLASS
      (aliasLimit zones) query.Question.QNAME).Answer := by
    unfold NameServer.algorithm
    simp [opcode]
  rw [answer]
  cases aliasLimit zones <;>
    (rw [search]
     simp only [nearest, no_cut authority, found, leads, type, ↓reduceIte])

/--
2.2, 3.2: if the substitution would make the name too long, the server returns the RCODE YXDOMAIN, with the DNAME
record in the answer section.
-/
theorem tooLong_yxdomain {zones : List Zone} (query : Message) (opcode : query.Header.OPCODE = .QUERY)
    {zone : Zone} (nearest : nearestZone zones query.Question.QCLASS query.Question.QNAME = some zone)
    (authority : Zone.IsAuthoritativeFor zone query.Question.QNAME) {dname : RR}
    (found : redirection zone query.Question.QNAME = some dname)
    (long : redirected query.Question.QNAME dname = none) :
    (NameServer.algorithm zones query).Header.RCODE = .YXDomain ∧ (NameServer.algorithm zones query).Answer = [dname] := by
  unfold NameServer.algorithm
  simp only [opcode, ne_eq, not_true_eq_false, ↓reduceIte]
  cases aliasLimit zones <;>
    (rw [search]
     simp [nearest, no_cut authority, found, long])

/--
3.4.1, step 1: the resolver sees if the answer can be synthesized from a cached DNAME. When the cache has no data
of the type for SNAME and no CNAME record for it, and has a DNAME record that leads from SNAME to `target`, step 1
goes on with that name, and what the request for it returns is returned for SNAME.
-/
theorem dname_cached (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice)
    (counter : Nat) (SNAME : Name) (STYPE : TYPE) (state : State) {target : Name}
    (noData : ((state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).filter (·.TYPE = STYPE)) = [])
    (noAlias : (state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).findSome? CNAME? = none)
    (cached : cachedRedirection state.CACHE SNAME = some target) :
    request SBELT send ids choice (counter + 1) SNAME STYPE state =
      request SBELT send ids choice counter target STYPE state := by
  rw [request.eq_2]
  simp only [noData, noAlias, cached, Option.none_or, List.isEmpty_nil, not_true_eq_false, ↓reduceIte]

/--
3.4.1, step 4d: if the response shows a DNAME and that is not the answer itself, the resolver caches the DNAME,
performs the substitution and goes to step 1. Of an authoritative response without error that has no data of the
type at SNAME, and has a DNAME record of the Internet class that leads from SNAME to `target`, step 4 makes an alias
to that name. The records to cache are the DNAME records above SNAME, and not the CNAME record that the server
synthesized (3.1), whatever its TTL.
-/
theorem dname_received (SNAME : Name) (STYPE : TYPE) (count : Int) (query response : Message)
    (same : ¬ (response.Header.ID ≠ query.Header.ID ∨ response.Header.QR = false ∨
      response.Question ≠ query.Question))
    (whole : response.Header.TC = false) (authoritative : response.Header.AA = true)
    (code : response.Header.RCODE = .NoError)
    (noData : ((response.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE) = [])
    {target : Name}
    (shown : (((response.Answer.filter (·.CLASS = .IN)).filter fun rr =>
      rr.TYPE = .DNAME ∧ IsBelow SNAME rr.NAME).findSome? (redirected SNAME)) = some target) :
    analyze SNAME STYPE count query response = .alias target
      ((response.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.TYPE = .DNAME ∧ IsBelow SNAME rr.NAME) := by
  have some : ((response.Answer.filter (·.CLASS = .IN)).filter fun rr =>
      rr.TYPE = .DNAME ∧ IsBelow SNAME rr.NAME).isEmpty = false := by
    cases h : (response.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.TYPE = .DNAME ∧ IsBelow SNAME rr.NAME with
    | nil =>
      rw [h] at shown
      cases shown
    | cons _ _ => rfl
  unfold analyze
  simp only [same, whole, authoritative, code, noData, shown, some, Option.some_or, List.isEmpty_nil,
    not_true_eq_false, ↓reduceIte, Bool.false_eq_true]

/--
2.2, 3.4.1, step 4d: if the substitution would overflow the legal size for a domain name, the resolver returns an
error. An authoritative response with the RCODE YXDOMAIN, in which no DNAME record leads from SNAME to a name and
no CNAME record is at SNAME, is taken as the answer that the name does not exist: the error is the name error.
-/
theorem tooLong_nameError (SNAME : Name) (STYPE : TYPE) (count : Int) (query response : Message)
    (same : ¬ (response.Header.ID ≠ query.Header.ID ∨ response.Header.QR = false ∨
      response.Question ≠ query.Question))
    (whole : response.Header.TC = false) (authoritative : response.Header.AA = true)
    (code : response.Header.RCODE = .YXDomain)
    (noAlias : ((response.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME? = none)
    (long : (((response.Answer.filter (·.CLASS = .IN)).filter fun rr =>
      rr.TYPE = .DNAME ∧ IsBelow SNAME rr.NAME).findSome? (redirected SNAME)) = none) :
    analyze SNAME STYPE count query response = .answer .nameError [] := by
  unfold analyze
  simp only [same, whole, authoritative, code, noAlias, long, Option.or_none, ↓reduceIte, Bool.false_eq_true]

end DNS.RFC.Rfc6672
