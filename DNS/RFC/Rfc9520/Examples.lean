import DNS.RFC.Rfc1034.Algorithms
import DNS.Text

/-!
# RFC 9520: a zone whose name servers give no response

This file is part of the module of RFC 9520, and its clauses are in the same table. The example is ours. It shows that
the resolver of RFC 1034, 5.3.3, sends a query once to an address that is in SLIST four times (3.1), and that it
then sends no query for another name in the zone (3.3).
-/
namespace DNS.RFC.Rfc9520.Examples
open Rfc1034

/-- 3.1: the address of a root server that works. -/
def rootServer : Address := .IPv4 0xC0000201

/-- 3.1: the one address of the four name servers of the zone `example.` -/
def unresponsive : BitVec 32 := 0xC0000202

/-- 3.1: the delegation of `example.` to four names, which all have the same address. -/
def delegation : List RR :=
  [name "ns1.example.", name "ns2.example.", name "ns3.example.", name "ns4.example."].flatMap fun host =>
    [⟨name "example.", .IN, 86400, .NS host⟩, ⟨host, .IN, 86400, .A unresponsive⟩]

/-- 3.1: the address record that the resolver looks for. -/
def www : RR := ⟨name "www.example.", .IN, 86400, .A 0xC0000250⟩

/--
3.1: the root server works, and the server of `example.` responds only to the queries whose ID is in `answered`. The
ID of a query is the number of the choice by which it was sent, so each ID is that of one query.
-/
def send (answered : List (BitVec 16)) (address : Address) (query : Message) : Option Message :=
  if address = rootServer then some (NameServer.algorithm [⟨Name.root, .IN, delegation⟩] query)
  else if address = .IPv4 unresponsive ∧ query.Header.ID ∈ answered then
    some (NameServer.algorithm [⟨name "example.", .IN, www :: delegation⟩] query)
  else none

/-- 3.1: what a request for the address of `www.example.` returns. -/
def request (answered : List (BitVec 16)) : Resolver.Result :=
  Resolver.result [rootServer] (send answered) 10 (BitVec.ofNat 16) (fun _ => 0) www.NAME .A

/--
3.1: the resolver sends the query to the address once, though the address is in SLIST four times. The request fails
if the query is not answered. It succeeds if the first query to the address is answered, and no later query is
sent: answering any of the next three, which a resolver that asked each entry of SLIST would send, changes nothing.
-/
theorem sent_once :
    request [] = .failure ∧ request [1] = .data [www] ∧ ∀ ID ∈ [2, 3, 4], request [ID] = .failure := by
  decide +kernel

/-- 3.3: the state after a request for the address of `www.example.`, to which the server of `example.` is silent. -/
def afterFailure : Resolver.State :=
  (Resolver.request [rootServer] (send []) (BitVec.ofNat 16) (fun _ => 0) 10 www.NAME .A {}).2

/--
3.3: the resolver remembers the zone `example.`, whose name servers all gave no response, and a request for another
name in the zone then fails with no query: no choice is made, so nothing is sent to the root server either.
-/
theorem dead_once :
    afterFailure.dead = [name "example."] ∧
      (Resolver.request [rootServer] (send []) (BitVec.ofNat 16) (fun _ => 0) 10 (name "mail.example.") .A
        afterFailure).1 = .failure ∧
      (Resolver.request [rootServer] (send []) (BitVec.ofNat 16) (fun _ => 0) 10 (name "mail.example.") .A
        afterFailure).2.choices = afterFailure.choices := by
  decide +kernel

end DNS.RFC.Rfc9520.Examples
