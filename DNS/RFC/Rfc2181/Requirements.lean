import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.Cached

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
answer section whose owner is SNAME. The other records, which may have come from the server's cache, are neither
cached nor returned: the resolver goes to step 1 with the canonical name and queries again.
-/
theorem alias_keepsOnlyCNAME {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {target : Name}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .alias target answers) :
    ∀ rr ∈ answers, rr ∈ response.Answer ∧ rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME :=
  fun rr mem => ⟨((analyze_alias h).1 rr mem).1, ((analyze_alias h).1 rr mem).2.2⟩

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

end DNS.RFC.Rfc2181
