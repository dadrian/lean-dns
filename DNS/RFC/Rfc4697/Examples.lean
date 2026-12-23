import DNS.RFC.Rfc1034.Algorithms
import DNS.Text

/-!
# RFC 4697: its example of indirection

This file is part of the module of RFC 4697, and its clauses are in the same table. It has the delegations of 2.3,
where the resolver must follow two levels of indirection to find the address of `www.foo.example`.
-/
namespace DNS.RFC.Rfc4697.Examples
open Rfc1034

/-- 2.3: an NS record. The TTLs of the example are ours. -/
def ns (zone host : Name) : RR := ⟨zone, .IN, 86400, .NS host⟩

/-- 2.3: an address record. The addresses are ours, and only their last octet differs. -/
def v4 (host : Name) (last : BitVec 8) : RR := ⟨host, .IN, 86400, .A (0xC00002#24 ++ last)⟩

/-- 2.3: a zone with the records. The SOA records are ours. -/
def zone (origin : Name) (RRs : List RR) : Zone where
  origin
  CLASS := .IN
  RRs := ⟨origin, .IN, 86400, .SOA Name.root Name.root 1 2 3 4 5⟩ :: RRs

/-- 2.3: the root zone, with a name server for each of the three top level domains. It is ours. -/
def root : Zone := zone Name.root [
  ns Name.root (name "ns.root."), v4 (name "ns.root.") 1,
  ns (name "example.") (name "ns.example."), v4 (name "ns.example.") 2,
  ns (name "com.") (name "ns.com."), v4 (name "ns.com.") 3,
  ns (name "net.") (name "ns.net."), v4 (name "ns.net.") 4]

/-- 2.3: the delegation of `foo.example.` It has no glue, since the servers are in `example.com.` -/
def fooNS : List RR := [
  ns (name "foo.example.") (name "ns1.example.com."), ns (name "foo.example.") (name "ns2.example.com.")]

/-- 2.3: the delegation of `example.com.` It has no glue, since the servers are in `test.example.net.` -/
def comNS : List RR := [
  ns (name "example.com.") (name "ns1.test.example.net."), ns (name "example.com.") (name "ns2.test.example.net.")]

/-- 2.3: the delegation of `test.example.net.`, whose servers are in the zone itself, with their addresses. -/
def testNS : List RR := [
  ns (name "test.example.net.") (name "ns1.test.example.net."),
  ns (name "test.example.net.") (name "ns2.test.example.net."),
  v4 (name "ns1.test.example.net.") 5, v4 (name "ns2.test.example.net.") 6]

/-- 2.3: the zones that the name server at an address holds, by the last octet of the address. -/
def held (last : BitVec 8) : List Zone :=
  if last = 1 then [root]
  else if last = 2 then
    [zone (name "example.") ([ns (name "example.") (name "ns.example."), v4 (name "ns.example.") 2] ++ fooNS)]
  else if last = 3 then [zone (name "com.") ([ns (name "com.") (name "ns.com."), v4 (name "ns.com.") 3] ++ comNS)]
  else if last = 4 then [zone (name "net.") ([ns (name "net.") (name "ns.net."), v4 (name "ns.net.") 4] ++ testNS)]
  -- The servers ns1 and ns2 of `test.example.net.` hold that zone and `example.com.`
  else if last = 5 ∨ last = 6 then
    [zone (name "test.example.net.") testNS,
      zone (name "example.com.") (comNS ++ [v4 (name "ns1.example.com.") 7, v4 (name "ns2.example.com.") 8])]
  -- The servers ns1 and ns2 of `example.com.` hold `foo.example.`
  else if last = 7 ∨ last = 8 then [zone (name "foo.example.") (fooNS ++ [v4 (name "www.foo.example.") 80])]
  else []

/-- 2.3: the name servers, which all work. -/
def send : Address → Message → Option Message
  | .IPv4 address, query => some (NameServer.algorithm (held (address.setWidth 8)) query)
  | .IPv6 _, _ => none

/--
2.3, 2.3.1: the resolver finds the address of `www.foo.example.`, for three ways of choosing among the servers. For
this it looks for the address of a server in `example.com.`, and for that one it looks for the address of a server in
`test.example.net.`
-/
theorem indirection : ∀ choice ∈ [fun _ => 0, fun _ => 1, fun n => n],
    Resolver.algorithm [.IPv4 0xC0000201] send 20 (fun _ => 0) choice (name "www.foo.example.") .A =
      some [v4 (name "www.foo.example.") 80] := by
  decide +kernel

end DNS.RFC.Rfc4697.Examples
