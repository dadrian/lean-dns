import DNS.Lookup.Transport

/-!
# RFC 7766: what it requires of the algorithms

This file is part of the module of RFC 7766, and its clauses are in the same table. The theorems are about the name
server's response over a transport (`NameServer.response`) and the resolver's exchange with an address
(`Resolver.exchange`), in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc7766
open Rfc1034

/--
5: the resolver supports TCP, and uses it to retry a truncated response. If the response over UDP has the TC flag
set, nothing of it is used: what the resolver receives is what comes back for the same query over TCP.
-/
theorem truncated_retried (payload : BitVec 16) (carry : Transport → Address → Message → Option Message)
    (address : Address) (query : Message) {response : Message}
    (udp : carry .UDP address { query with OPT := some (Rfc6891.opt payload) } = some response)
    (truncated : response.Header.TC = true) :
    Resolver.exchange payload carry address query =
      ((carry .TCP address { query with OPT := some (Rfc6891.opt payload) }).filter fun response =>
        response.OPT.all (·.EXTENDED_RCODE = 0)).map ({ · with OPT := none }) := by
  simp only [Resolver.exchange, udp, truncated, ↓reduceIte]

/-- 5: a response over UDP that is not truncated is taken, and the resolver does not ask over TCP. -/
theorem whole_taken (payload : BitVec 16) (carry : Transport → Address → Message → Option Message)
    (address : Address) (query : Message) {response : Message}
    (udp : carry .UDP address { query with OPT := some (Rfc6891.opt payload) } = some response)
    (whole : response.Header.TC = false) :
    Resolver.exchange payload carry address query =
      ((some response).filter fun response => response.OPT.all (·.EXTENDED_RCODE = 0)).map ({ · with OPT := none }) := by
  simp [Resolver.exchange, udp, whole]

/--
4, 5: what the name server sends over a transport is, by `IsSentOver`, a response that it may send in place of one
that has the TC flag clear: the whole of it over TCP, and over UDP the whole of it or a truncated one.
-/
theorem response_isSentOver (zones : List Zone) (transport : Transport) (query : Message) :
    ∃ whole, whole.Header.TC = false ∧
      IsSentOver transport query.OPT whole (NameServer.response zones transport query) := by
  unfold NameServer.response
  dsimp only
  refine ⟨_, ?_, sent_isSentOver transport query.OPT _⟩
  split
  · exact algorithm_TC zones query
  · split
    · exact algorithm_TC zones query
    · rfl

/-- 5: the name server supports TCP, and does not limit the size of a response there: none is truncated. -/
theorem response_TCP (zones : List Zone) (query : Message) :
    (NameServer.response zones .TCP query).Header.TC = false := by
  obtain ⟨whole, clear, sent⟩ := response_isSentOver zones .TCP query
  rw [sent]
  exact clear

/--
5: with both transports, the size of a response does not matter to a resolver. A name server that holds zones, and
with which nothing goes wrong over either transport, gives the resolver the answer of the algorithm of RFC 1034,
4.3.2, whatever the payload size of the resolver and however long the answer is.
-/
theorem size_free {net : Network} {address : Address} {zones : List Zone} (running : net.server address = some zones)
    (fault : ∀ transport query, net.fault transport address query = none) (query : Message) :
    net.send address query = some (NameServer.algorithm zones query) :=
  send_of_running running fault query

end DNS.RFC.Rfc7766
