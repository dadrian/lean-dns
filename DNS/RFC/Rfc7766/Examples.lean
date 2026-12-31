import DNS.Host
import DNS.Text

/-!
# RFC 7766: a response that does not fit in a UDP packet

This file is part of the module of RFC 7766, and its clauses are in the same table. The example is ours. A name has
40 address records, which are more than 512 octets and fewer than 1232. A resolver that takes 512 octets over UDP
gets a truncated response and finds the addresses over TCP, or not at all if the name server gives no response
there. A resolver that takes 1232 octets finds them over UDP.
-/
namespace DNS.RFC.Rfc7766.Examples
open Rfc1034

/-- 4: the 40 address records of `www.example.` -/
def records : List RR :=
  (List.range 40).map fun i => ⟨name "www.example.", .IN, 3600, .A (BitVec.ofNat 32 (0xC0000200 + i))⟩

/-- 4: the root zone, which holds them. -/
def zone : Zone := ⟨Name.root, .IN, ⟨Name.root, .IN, 3600, .NS (name "ns.")⟩ :: records⟩

/-- 4: the query of a resolver for the records, with an OPT record for the payload size. -/
def query (payload : BitVec 16) : Message :=
  { Resolver.query (name "www.example.") .A 0 with OPT := some (Rfc6891.opt payload) }

/--
4: the response has 1120 octets with its OPT record. To a resolver that takes 512 octets, the name server sends a
truncated response over UDP, with no record, and the whole response over TCP. To one that takes 1232, it sends the
whole response over UDP.
-/
theorem truncated_over_UDP :
    Rfc6891.Fits 1120 (NameServer.response [zone] .TCP (query 512)) ∧
      ¬ Rfc6891.Fits 1119 (NameServer.response [zone] .TCP (query 512)) ∧
      (NameServer.response [zone] .UDP (query 512)).Header.TC = true ∧
      (NameServer.response [zone] .UDP (query 512)).Answer = [] ∧
      (NameServer.response [zone] .TCP (query 512)).Header.TC = false ∧
      (NameServer.response [zone] .TCP (query 512)).Answer = records ∧
      NameServer.response [zone] .UDP (query 1232) = NameServer.response [zone] .TCP (query 1232) := by
  decide +kernel

/--
5: one name server, which holds the zone. The resolver takes `payload` octets over UDP. If `tcp` is false, the name
server gives no response over TCP.
-/
def net (payload : BitVec 16) (tcp : Bool) : Network where
  server address := if address = .IPv4 1 then some [zone] else none
  fault transport _ _ := if transport = .TCP ∧ tcp = false then some .silent else none
  SBELT := [.IPv4 1]
  payload := payload

/--
5: a resolver that takes 512 octets finds the 40 addresses, by asking again over TCP. It finds none if the name
server gives no response over TCP: the lookup fails. A resolver that takes 1232 octets does not need TCP.
-/
theorem retried_over_TCP :
    lookup (net 512 true) 10 (fun _ => 0) (fun _ => 0) (name "www.example.") = some (records.filterMap RR.address?) ∧
      lookup (net 512 false) 10 (fun _ => 0) (fun _ => 0) (name "www.example.") = none ∧
      lookup (net 1232 false) 10 (fun _ => 0) (fun _ => 0) (name "www.example.") =
        some (records.filterMap RR.address?) := by
  decide +kernel

end DNS.RFC.Rfc7766.Examples
