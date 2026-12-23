import DNS.RFC.Rfc1034.Algorithms

/-!
# RFC 3425: what it requires of the name server

This file is part of the module of RFC 3425, and its clauses are in the same table. The theorem is about the name
server's algorithm (RFC 1034, 4.3.2) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc3425
open Rfc1034

/--
3: the response to an inverse query is a "Not Implemented" error, and has no records. The question of the query, which
an inverse query leaves empty and a `Message` cannot, makes no difference.
-/
theorem iquery_notImplemented (zones : List Zone) (query : Message) (inverse : query.Header.OPCODE = .IQUERY) :
    let response := NameServer.algorithm zones query
    response.Header.QR = true ∧ response.Header.RCODE = .NotImplemented ∧
      response.Answer = [] ∧ response.Authority = [] ∧ response.Additional = [] := by
  simp [NameServer.algorithm, inverse]

end DNS.RFC.Rfc3425
