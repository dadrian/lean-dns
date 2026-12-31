import DNS.RFC.Rfc6672
import DNS.RFC.Rfc1034.Algorithms
import DNS.Text

/-!
# RFC 6672: its examples

This file is part of the module of RFC 6672, and its clauses are in the same table. It has the table of
substitutions of 2.2, and a zone with a DNAME record, ours, with what the name server and the resolver of
`DNS/RFC/Rfc1034/Algorithms.lean` make of it.
-/
namespace DNS.RFC.Rfc6672.Examples
open Rfc1034

/--
2.2, table 1: the rows whose result is a name: the QNAME, the owner and the target of the DNAME record, and the
result of the substitution. In the rows with `cyc` and `shortloop` the records form loops.
-/
theorem substitutions :
    ∀ row ∈ [
      (name "a.example.com.", name "example.com.", name "example.net.", name "a.example.net."),
      (name "a.b.example.com.", name "example.com.", name "example.net.", name "a.b.example.net."),
      (name "foo.example.com.", name "example.com.", name "example.net.", name "foo.example.net."),
      (name "a.x.example.com.", name "x.example.com.", name "example.net.", name "a.example.net."),
      (name "a.example.com.", name "example.com.", name "y.example.net.", name "a.y.example.net."),
      (name "cyc.example.com.", name "example.com.", name "example.com.", name "cyc.example.com."),
      (name "cyc.example.com.", name "example.com.", name "c.example.com.", name "cyc.c.example.com."),
      (name "shortloop.x.x.", name "x.", name ".", name "shortloop.x."),
      (name "shortloop.x.", name "x.", name ".", name "shortloop.")],
      substitute row.1 row.2.1 row.2.2.1 = some row.2.2.2 := by
  decide +kernel

/--
2.2, table 1: the rows with "no match". The second is the owner itself, which the record does not redirect (2.3):
a query for the type DNAME there is answered with the record, as for any type that the name owns.
-/
theorem noMatch :
    ∀ row ∈ [
      (name "com.", name "example.com.", name "example.net."),
      (name "example.com.", name "example.com.", name "example.net."),
      (name "ab.example.com.", name "b.example.com.", name "example.net.")],
      substitute row.1 row.2.1 row.2.2 = none := by
  decide +kernel

/-- The DNAME record of the introduction: all queries under `example.com.` are directed to `example.net.` -/
def dname : RR := ⟨name "example.com.", .IN, 3600, .DNAME (name "example.net.")⟩

/-- The address record that the lookups below end at. The address and the TTLs are ours. -/
def record : RR := ⟨name "foo.example.net.", .IN, 300, .A 0xC0000205⟩

/-- A root zone, ours, that has the DNAME record and the names under its target. -/
def zone : Zone where
  origin := Name.root
  CLASS := .IN
  RRs := [
    ⟨Name.root, .IN, 3600, .SOA (name "ns.") (name "hostmaster.") 1 2 3 4 5⟩,
    ⟨Name.root, .IN, 3600, .NS (name "ns.")⟩,
    ⟨name "ns.", .IN, 3600, .A 0xC0000201⟩,
    dname,
    record]

/-- The response of a name server that holds the zone. -/
def response (QNAME : Name) (QTYPE : TYPE) : Message :=
  NameServer.algorithm [zone] (Resolver.query QNAME QTYPE 0)

/--
1, 3.1, 3.2: for `foo.example.com.` the name server copies the DNAME record, synthesizes a CNAME record at the
QNAME with the TTL of the DNAME record, and goes on with `foo.example.net.` A query for the CNAME record gets the
synthesized one.
-/
theorem redirects :
    (response (name "foo.example.com.") .A).Answer =
      [dname, ⟨name "foo.example.com.", .IN, 3600, .CNAME (name "foo.example.net.")⟩, record] ∧
    (response (name "foo.example.com.") .CNAME).Answer =
      [dname, ⟨name "foo.example.com.", .IN, 3600, .CNAME (name "foo.example.net.")⟩] ∧
    (response (name "foo.example.com.") .A).Header.RCODE = .NoError := by
  decide +kernel

/--
2.3, 3.1: the owner of the DNAME record is not redirected. A query for the type DNAME there is answered with the
record, and a query for another type finds that the name has no such data. The name error of the name at the end
is that of the response (RFC 6604, 3).
-/
theorem owner :
    (response (name "example.com.") .DNAME).Answer = [dname] ∧
    ((response (name "example.com.") .A).Answer = [] ∧ (response (name "example.com.") .A).Header.RCODE = .NoError) ∧
    (response (name "bar.example.com.") .A).Header.RCODE = .NameError := by
  decide +kernel

/-- 2.2: a label of 63 octets. -/
def long : String := String.ofList (List.replicate 63 'a')

/-- 2.2: a zone, ours, whose DNAME record has a target of 250 octets. -/
def longZone : Zone where
  origin := Name.root
  CLASS := .IN
  RRs := [
    ⟨Name.root, .IN, 3600, .SOA (name "ns.") (name "hostmaster.") 1 2 3 4 5⟩,
    ⟨name "x.", .IN, 3600, .DNAME (name (long ++ "." ++ long ++ "." ++ long ++ ".aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa."))⟩]

/--
2.2: the domain name can get too long during substitution. With a target of 250 octets, a QNAME whose first label
has 6 octets would give a name of more than 255 octets: the RCODE is YXDOMAIN, and the DNAME record is in the
answer. A first label of 4 octets fits.
-/
theorem tooLong :
    (NameServer.algorithm [longZone] (Resolver.query (name "abcdef.x.") .A 0)).Header.RCODE = .YXDomain ∧
    (NameServer.algorithm [longZone] (Resolver.query (name "abcdef.x.") .A 0)).Answer = longZone.RRs.drop 1 ∧
    (NameServer.algorithm [longZone] (Resolver.query (name "abcd.x.") .A 0)).Header.RCODE = .NameError := by
  decide +kernel

/-- 3.2: a zone, ours, in which one DNAME record is used twice on the way from `www.old.` -/
def cutZone : Zone where
  origin := Name.root
  CLASS := .IN
  RRs := [
    ⟨Name.root, .IN, 3600, .SOA (name "ns.") (name "hostmaster.") 1 2 3 4 5⟩,
    ⟨name "old.", .IN, 3600, .DNAME (name "new.")⟩,
    ⟨name "www.new.", .IN, 3600, .CNAME (name "web.old.")⟩]

/--
3.2: a chain that is longer than the number of aliases that the name server follows. The zone has two records to
follow, and the way from `www.old.` has three steps, since it uses the DNAME record twice: to `www.new.`, to
`web.old.` and to `web.new.`, which does not exist. The name server copies the DNAME record once, stops after the
third CNAME record, and answers with the RCODE 0, where its answer for `web.new.` is a name error. So the RCODE is
not that of the final query cycle (RFC 6604, 3; RFC 2308, 2.1): `Rfc6604.rcode_finalCycle_of_fits` is for answers
with no more CNAME records than the name server follows.
-/
theorem cut :
    NameServer.aliasLimit [cutZone] = 2 ∧
    (NameServer.algorithm [cutZone] (Resolver.query (name "www.old.") .A 0)).Answer =
      [⟨name "old.", .IN, 3600, .DNAME (name "new.")⟩,
       ⟨name "www.old.", .IN, 3600, .CNAME (name "www.new.")⟩,
       ⟨name "www.new.", .IN, 3600, .CNAME (name "web.old.")⟩,
       ⟨name "web.old.", .IN, 3600, .CNAME (name "web.new.")⟩] ∧
    (NameServer.algorithm [cutZone] (Resolver.query (name "www.old.") .A 0)).Header.RCODE = .NoError ∧
    (NameServer.algorithm [cutZone] (Resolver.query (name "web.new.") .A 0)).Header.RCODE = .NameError := by
  decide +kernel

/-- The address of the name server that holds `zone`. -/
def server : Address := .IPv4 0xC0000201

/--
A network that counts on its name server alone. The ID of a query is the number of the choice by which it was sent,
so `asked` is the names that the server may be asked for: a query for another name gets no response.
-/
def send (asked : List Name) (address : Address) (query : Message) : Option Message :=
  if address = server ∧ query.Question.QNAME ∈ asked then some (NameServer.algorithm [zone] query) else none

/-- What a request for the A records of a name returns, and the cache that it leaves. -/
def request (asked : List Name) (SNAME : Name) (cache : Resolver.CACHE) : Resolver.Result × Resolver.CACHE :=
  let out := Resolver.request [server] (send asked) (BitVec.ofNat 16) (fun _ => 0) 20 SNAME .A { CACHE := cache }
  (out.1, out.2.CACHE)

/--
3.4.1, steps 4d and 1: the resolver finds the address of `foo.example.com.` through the DNAME record, which it
caches, and not the CNAME record that came with it. From that cache, a request for `bar.example.com.` is answered
without a query for a name under `example.com.`: step 1 makes the substitution from the cached DNAME record, and
the queries are for `bar.example.net.`, which does not exist.
-/
theorem lookup :
    (request [name "com.", name "example.com.", name "foo.example.com.", name "net.", name "example.net.",
      name "foo.example.net."] (name "foo.example.com.") {}).1 = .data [record] ∧
    dname ∈ (request [name "com.", name "example.com.", name "foo.example.com.", name "net.", name "example.net.",
      name "foo.example.net."] (name "foo.example.com.") {}).2.answers ∧
    (request [name "net.", name "example.net.", name "bar.example.net."] (name "bar.example.com.")
      { answers := [dname] }).1 = .nameError := by
  decide +kernel

end DNS.RFC.Rfc6672.Examples
