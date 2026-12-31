import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.Cached
import DNS.Lookup.Referral

/-!
# RFC 2181: what it requires of the algorithms

This file is part of the module of RFC 2181, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

It uses the lemmas on step 4 of the resolver in `DNS/Lookup/Cached.lean`, which is ours.
-/
namespace DNS.RFC.Rfc2181
open Rfc1034 Resolver

/--
5.4.1: when the name sought is an alias, only the record describing that alias is necessarily authoritative. Of an
authoritative response that shows SNAME to be an alias, step 4c of the resolver keeps only CNAME records of the
answer section whose owner is SNAME, or, when the alias is by a DNAME record (RFC 6672, 3.4.1, step 4d), only the
DNAME records whose owner is above SNAME. The other records, which may have come from the server's cache, are
neither cached nor returned: the resolver goes to step 1 with the canonical name and queries again.
-/
theorem alias_keepsOnlyCNAME {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {target : Name}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .alias target answers) :
    ∀ rr ∈ answers, rr ∈ response.Answer ∧
      ((rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME) ∨ (rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME)) :=
  fun rr mem => ⟨(analyze_alias h rr mem).1, (analyze_alias h rr mem).2.2⟩

/--
5.4.1: of an authoritative response that answers the request, step 4a of the resolver keeps and returns only records
of the answer section whose owner is SNAME and whose type is STYPE.
-/
theorem answer_keepsOnlySNAME {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message}
    {result : Result} {answers : List RR} (h : analyze SNAME STYPE count query response = .answer result answers) :
    (∀ rr ∈ answers, rr ∈ response.Answer ∧ rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE) ∧
      ∀ rrs, result = .data rrs → rrs = answers := by
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · cases h
          exact ⟨nofun, nofun⟩
      · split at h
        · cases h
        · cases h
          exact ⟨nofun, nofun⟩
      · split at h
        · cases h
          refine ⟨fun rr mem => ?_, fun rrs eq => by cases eq; rfl⟩
          simp only [List.mem_filter, decide_eq_true_eq] at mem
          exact ⟨mem.1.1, mem.2⟩
        · split at h
          · cases h
          · split at h
            · cases h
              exact ⟨nofun, fun rrs eq => by cases eq; rfl⟩
            · cases h
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

/-- Two address records with the same data have the same address. -/
private theorem address_eq_of_sameData {a b : RR} (ha : a.address?.isSome) (hb : b.address?.isSome)
    (same : SameData a.RDATA b.RDATA) : a.address? = b.address? := by
  obtain ⟨_, ca, _, da⟩ := a
  obtain ⟨_, cb, _, db⟩ := b
  cases ca <;> cases cb <;> cases da <;> cases db <;> simp_all [RR.address?, SameData]

/--
5.5: an RRSet is included only once in a reply. The addresses that the name server adds for a name server, in a
referral or to an answer with NS records (`NameServer.addresses`, of RFC 1034, 4.3.2), have no record twice, also
when the name server holds the same glue in two zones.

This is not the whole of the clause: that a whole response has no record twice (`SentOnce`) is not proved. It would
need zones without duplicate records, and an answer section in which no CNAME record is followed twice.
-/
theorem addresses_noDuplicates (zones : List Zone) (QCLASS : CLASS) (host : Name) :
    NoDuplicates (NameServer.addresses zones QCLASS host) := by
  have address : ∀ rr ∈ NameServer.addresses zones QCLASS host, rr.address?.isSome := fun rr mem =>
    let ⟨_, _, held⟩ := mem_addresses mem
    (mem_heldBy.1 held).2.2.2
  rw [addresses_eq] at address ⊢
  exact (once_pairwise _).imp_of_mem fun {a b} a_mem b_mem differ same =>
    differ ⟨same.1, address_eq_of_sameData (address a a_mem) (address b b_mem) same.2.2.2⟩

/--
5.5: an RRSet is included only once in a reply. In the answer section of the name server (`NameServer.algorithm`,
of RFC 1034, 4.3.2), no CNAME record is at the name of a CNAME record before it: the name server stops where a loop
of aliases comes back to a name, so each CNAME record of the loop is there once. A query for the type CNAME follows
no CNAME record, so it is left out.
-/
theorem answer_aliasOnce (zones : List Zone) (query : Message) (type : query.Question.QTYPE ≠ .CNAME) :
    (NameServer.algorithm zones query).Answer.Pairwise
      fun a b => a.TYPE = .CNAME → b.TYPE = .CNAME → ¬ b.NAME ≈ a.NAME := by
  unfold NameServer.algorithm
  dsimp only
  split
  · exact .nil
  · exact search_aliasOnce zones type _ _ _

/--
5.5, for the receiver: the resolver gives its client no record twice, whatever the servers send. A response may
repeat a record, though the clause forbids it to the sender, and two responses may give the same record. The
resolver's algorithm (`Resolver.algorithm`, of RFC 1034, 5.3.3) returns the records without the duplicates
(`distinct`), for every `send`: nothing is assumed of the servers or of the zones.
-/
theorem resolver_noDuplicates (SBELT : List Address) (send : Address → Message → Option Message) (limit : Nat)
    (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) {rrs : List RR}
    (h : Resolver.algorithm SBELT send limit ids choice SNAME STYPE = some rrs) : NoDuplicates rrs := by
  unfold Resolver.algorithm at h
  split at h
  · cases h
    exact distinct_noDuplicates _
  · cases h
    exact .nil
  · cases h

end DNS.RFC.Rfc2181
