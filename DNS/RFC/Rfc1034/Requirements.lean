import DNS.RFC.Rfc1034.Algorithms

/-!
# RFC 1034: what it requires of the algorithms

This file is part of the module of RFC 1034, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.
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

end DNS.RFC.Rfc1034
