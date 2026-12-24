import DNS.RFC.Rfc1034.Algorithms
import DNS.Text

/-!
# RFC 9156: its examples of requests

This file is part of the module of RFC 9156, and its clauses are in the same table. It has the request of section
4 for a record of `a.b.example.org`, and shows that the resolver of RFC 1034, 5.3.3, sends the queries of the
tables 2 and 3 of the text, in their order, and not those of table 1.

The text asks for an MX record, which is a type outside the scope so far. The request here is for the AAAA record,
which like MX is not the type A that the resolver selects for the queries that hide the original type (2.1).
-/
namespace DNS.RFC.Rfc9156.Examples
open Rfc1034

/-- 4: the address of the root name server of the tables. The addresses are ours. -/
def rootServer : Address := .IPv4 0xC0000201

/-- 4: the address of the name server of `org.` -/
def orgServer : Address := .IPv4 0xC0000202

/-- 4: the address of the name server of `example.org.` -/
def exampleServer : Address := .IPv4 0xC0000203

/-- 4: the delegation of `org.` in the root zone. The names of the servers and the TTLs are ours. -/
def orgDelegation : List RR :=
  [⟨name "org.", .IN, 86400, .NS (name "ns.org.")⟩, ⟨name "ns.org.", .IN, 86400, .A 0xC0000202⟩]

/-- 4: the delegation of `example.org.` in the zone `org.` -/
def exampleDelegation : List RR :=
  [⟨name "example.org.", .IN, 86400, .NS (name "ns.example.org.")⟩,
   ⟨name "ns.example.org.", .IN, 86400, .A 0xC0000203⟩]

/-- 4: the record that the request is for. -/
def record : RR := ⟨name "a.b.example.org.", .IN, 86400, .AAAA 0x20010DB8000000000000000000000001⟩

/-- 4: the zones that the name server at an address holds. `a` is not delegated, and `b` has no record. -/
def held (address : Address) : List Zone :=
  if address = rootServer then [⟨Name.root, .IN, orgDelegation⟩]
  else if address = orgServer then [⟨name "org.", .IN, orgDelegation ++ exampleDelegation⟩]
  else if address = exampleServer then [⟨name "example.org.", .IN, record :: exampleDelegation⟩]
  else []

/--
4: a network that answers only the queries of a table. The ID of a query is the number of the choice by which it
was sent, so the query with the ID `n` is the `n`th that the resolver sends. It gets a response only if the row
`n` of the table has its target, QNAME and QTYPE.
-/
def send (table : List (Address × Name × TYPE)) (address : Address) (query : Message) : Option Message :=
  if table[query.Header.ID.toNat]? = some (address, query.Question.QNAME, query.Question.QTYPE) then
    some (NameServer.algorithm (held address) query)
  else none

/-- 4: what a request for the AAAA record of `a.b.example.org.` returns from a cache, with the queries of a table. -/
def request (table : List (Address × Name × TYPE)) (cache : Resolver.CACHE) : Resolver.Result :=
  (Resolver.request [rootServer] (send table) (BitVec.ofNat 16) (fun _ => 0) 10 record.NAME record.TYPE
    { CACHE := cache }).1

/-- 4, table 1: the queries of the traditional algorithm, without QNAME minimisation. -/
def table1 : List (Address × Name × TYPE) :=
  [(rootServer, name "a.b.example.org.", .AAAA),
   (orgServer, name "a.b.example.org.", .AAAA),
   (exampleServer, name "a.b.example.org.", .AAAA)]

/-- 4, table 2: the queries with QNAME minimisation, from a cold cache. -/
def table2 : List (Address × Name × TYPE) :=
  [(rootServer, name "org.", .A),
   (orgServer, name "example.org.", .A),
   (exampleServer, name "b.example.org.", .A),
   (exampleServer, name "a.b.example.org.", .A),
   (exampleServer, name "a.b.example.org.", .AAAA)]

/-- 4, table 3: the queries with QNAME minimisation, from a cache that has the name servers of `org.` -/
def table3 : List (Address × Name × TYPE) := table2.drop 1

/--
4: from a cold cache the resolver sends the five queries of table 2, in their order, and finds the record: it gets
a response to no other query. The queries of table 1 are not what it sends: answered those alone, the request
fails, since the root name server gets a query for `org.` and not for the whole name.
-/
theorem cold : request table2 {} = .data [record] ∧ request table1 {} = .failure := by
  decide +kernel

/--
4: with the name servers of `org.` in the cache, the resolver sends the four queries of table 3, and none to the
root name server.
-/
theorem warm : request table3 { delegations := orgDelegation } = .data [record] := by
  decide +kernel

end DNS.RFC.Rfc9156.Examples
