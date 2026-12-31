import DNS.RFC.Rfc1034.Algorithms
import DNS.RFC.Rfc8767

/-!
# RFC 8767: what it requires of the resolver

This file is part of the module of RFC 8767, and its clauses are in the same table. The theorem is about the
resolver's algorithm (RFC 1034, 5.3.3) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc8767
open Rfc1034 Resolver

/--
4: an answer with a response code other than NoError and NXDomain is a failure to refresh the data, and leaves the
cache as it was: the resolver takes nothing from it and goes on with the other servers. YXDOMAIN is the name error
of a name that a DNAME record would make too long (RFC 6672, 2.2), and the resolver takes it as one.
-/
theorem otherRCODE_keepsCache {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message}
    (other : response.Header.RCODE ≠ .NoError ∧ response.Header.RCODE ≠ .NameError ∧
      response.Header.RCODE ≠ .YXDomain) :
    analyze SNAME STYPE count query response = .bizarre := by
  unfold analyze
  dsimp only
  obtain ⟨noError, nameError, tooLong⟩ := other
  split
  · rfl
  split
  · rfl
  split
  · split
    · exact absurd ‹_› nameError
    · exact absurd ‹_› tooLong
    · exact absurd ‹_› noError
    · rfl
  · simp [noError]

end DNS.RFC.Rfc8767
