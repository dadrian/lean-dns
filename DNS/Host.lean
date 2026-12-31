import DNS.RFC.Rfc1034.Algorithms
import DNS.RFC.Rfc1035
import DNS.RFC.Rfc4592

/-!
# Looking up the addresses of a host

This file is ours and transcribes no document. It states what the transcriptions under `DNS/RFC` are meant to add
up to: a resolver that follows RFC 1034, asking name servers that follow RFC 1034, finds exactly the addresses
that the zones hold for a host name, although some of the name servers are down, fail or do not hold the zone
that they are listed for.

The statement, `lookup_eq_addresses`, is in `DNS/Lookup.lean` with its proof. The two algorithms that it speaks of
are transcribed in `DNS/RFC/Rfc1034/Algorithms.lean`. The hypotheses were reasoned by hand from the texts, and the
proof shows that they are enough. `DNS/Example.lean` shows that they can be met, and runs one lookup. The hypothesis on the
zones holds of the whole database. The hypothesis on the name servers, `Network.ServesFor`, asks only for what a lookup
of the host needs.

## What the algorithms must do

The hypotheses are enough only if the transcriptions of RFC 1034, 4.3.2 and 5.3.3, do the following. They are
written to do each of these, and the clause table of RFC 1034 records where that departs from the text.

- The name server follows a CNAME record at a wildcard (RFC 4592, 3.2 and 3.3.3).
- The resolver limits its work by a counter (RFC 1035, 7.1), and ends with a failure when the counter runs out.
  The limit is a parameter, and the statement holds for every limit that is large enough.
- A request that the resolver starts for the addresses of a name server gets a lower counter (RFC 1035, 7.1).
  This is what ends the search when zones need each other's name servers in a circle: the requests on the circle
  run out and fail, and the request that started them goes on with the other name servers.
- If such a request fails, the resolver forgets what it cached. Otherwise it could keep the addresses of one type
  for a name server, and never learn the address of the other type at which the name server works.
- The resolver returns no records for a name that does not exist, also when an alias leads to it. This is
  provisional: RFC 1034, 5.2.2, would have it report an error.
- The resolver does not return glue as an answer (RFC 2181, 5.4.1), since glue may be incomplete.
- The resolver takes an answer only from an authoritative response. A name server that holds no zone above the
  name sends an empty response with no error, which must count as a failure of that server.
- The resolver ignores a delegation that is not closer to the answer (RFC 1034, 5.3.3).
- The resolver uses the addresses that it has for a name server, of both types, and looks up the addresses of a
  name server only if it has none.
- The resolver tries every address of every name server of a zone before it gives up. If it cannot find the
  addresses of a name server, it goes on with the others.
- The resolver, which asks a name server for a part of the name first (RFC 9156), keeps that name server in SLIST
  after an answer for the part, and asks for the whole name in the end. It takes a delegation from the response to
  any of these queries.
- The name server answers for a name below the owner of a DNAME record with that record, and the resolver follows
  it to the name that the substitution gives, from a response or from its cache (RFC 6672, 3.2 and 3.4.1). The
  name server may stop early on a long chain of aliases, and the resolver then asks for the name that it stopped at.
- The resolver asks again over TCP when a response over UDP is truncated (RFC 2181, 9; RFC 7766, 5), and a name
  server sends a response of any size whole over TCP. A name server that truncates a response sets the TC flag
  whenever it leaves a record out, so that a response without the flag is whole: otherwise a referral could come
  without a part of its glue, which the hypotheses on glue do not allow for. Both are choices of the model, which
  the clause table of RFC 7766 records.

A loop of aliases is still ruled out (`noLoop`). The counter ends a lookup that meets one, with a failure, which
cannot be told from a limit that is too small. Circles among the names of name servers are no longer ruled out.
-/
namespace DNS
open RFC Rfc1034 Rfc4592

/-! ## The name servers -/

/-- What goes wrong with a query at a name server that is running. -/
inductive Fault where
  /-- No response comes, as from a server that is overloaded. -/
  | silent
  /-- The server responds that it failed or refuses. -/
  | failure (code : Rfc1035.Failure)

/--
The name servers that a resolver can reach, at one moment. A name server is honest: a response that is not a
failure is the answer of RFC 1034, 4.3.2, from the zones that it holds.
-/
structure Network where
  /-- The zones that the name server at an address holds, if a name server is running at that address. -/
  server : Address → Option (List Zone)
  /-- What goes wrong with a query sent to an address over a transport, if anything does. -/
  fault : Rfc7766.Transport → Address → Message → Option Fault
  /-- The servers that the resolver knows before it has asked anything: `SBELT` in RFC 1034, 5.3.2. -/
  SBELT : List Address
  /--
  The number of octets of the largest UDP payload that can be delivered to the resolver, which it puts in the OPT
  record of its queries (RFC 6891, 6.2.3).
  -/
  payload : BitVec 16

/--
What comes back for a message sent to an address over a transport, if anything does. Where a name server is running
and nothing goes wrong, it answers from its zones by the algorithm of RFC 1034, 4.3.2, and the query and the
response are not lost. Over UDP the response is truncated if it does not fit (RFC 7766, 4). Over TCP it is whole,
whatever its size.
-/
def Network.carry (net : Network) (transport : Rfc7766.Transport) (to : Address) (query : Message) :
    Option Message :=
  (net.server to).bind fun zones =>
    match net.fault transport to query with
    | none => some (Rfc1034.NameServer.response zones transport query)
    | some .silent => none
    | some (.failure code) => some (code.response query)

/--
The response to a query that the resolver sends to an address, if one comes: the resolver asks over UDP, with an OPT
record, and again over TCP if the response is truncated (`Resolver.exchange`, of RFC 1034, 5.3.3).
-/
def Network.send (net : Network) (to : Address) (query : Message) : Option Message :=
  Rfc1034.Resolver.exchange net.payload net.carry to query

/--
The addresses that a resolver finds for a host: the "host name to host address translation" of RFC 1034, 5.2.1,
by the resolver's algorithm (5.3.3) for the A records and for the AAAA records. `choice` is what that algorithm
leaves to the resolver, and `limit` is the limit on the work of each of the two requests (RFC 1035, 7.1). The
value is `none` if a request fails, as it does when its work reaches the limit.
-/
def lookup (net : Network) (limit : Nat) (ids : Rfc1034.Resolver.IDs) (choice : Rfc1034.Resolver.Choice)
    (host : Name) :
    Option (List Address) := do
  let A ← Rfc1034.Resolver.algorithm net.SBELT net.send limit ids choice host .A
  let AAAA ← Rfc1034.Resolver.algorithm net.SBELT net.send limit ids choice host .AAAA
  return (A ++ AAAA).filterMap RR.address?

/-! ## What the zones give -/

/-- The zones of the domain name space, at one moment. -/
structure Database where
  zones : List Zone

/--
The zone holds `rr` to answer for `name`: the record is at the name (RFC 1034, 4.3.2, step 3a), or the name does not
exist and the record is at its source of synthesis (step 3c; RFC 4592, 3.3.1).
-/
def Zone.Holds (zone : Zone) (name : Name) (rr : RR) : Prop :=
  rr ∈ zone.RRs ∧ (rr.NAME ≈ name ∨ ¬ Zone.Exists zone name ∧ Zone.IsSourceOfSynthesis zone name rr.NAME)

/--
`rr` is a CNAME record that is synthesized for `name` from a DNAME record of the zone (RFC 6672, 3.1): the name is
below the owner of the DNAME record, and the canonical name is the name with the target in the place of that owner.
The owner of `rr` is the name in any case of its letters, and the canonical name keeps the case of that owner.
-/
def Zone.Synthesizes (zone : Zone) (name : Name) (rr : RR) : Prop :=
  rr.NAME ≈ name ∧ ∃ dname ∈ zone.RRs, Rfc6672.synthesized dname rr.NAME = some rr

/--
The zone has `rr` to answer for `name`: it holds the record for the name, or the record is the CNAME record that is
synthesized for the name from a DNAME record of the zone.
-/
def Zone.Gives (zone : Zone) (name : Name) (rr : RR) : Prop :=
  Zone.Holds zone name rr ∨ Zone.Synthesizes zone name rr

/-- The zones met on the way down the delegations from the root towards `name`. -/
inductive Database.Reaches (db : Database) (name : Name) : Zone → Prop
  | root {zone} : zone ∈ db.zones → zone.origin ≈ Name.root → db.Reaches name zone
  | cut {parent zone cut} : db.Reaches name parent → Zone.IsCut parent cut → IsSubdomain name cut →
      zone ∈ db.zones → zone.origin ≈ cut → db.Reaches name zone

/-- The zone where the way down ends: it is met on the way to `name` and is authoritative for it. -/
def Database.IsAuthority (db : Database) (name : Name) (zone : Zone) : Prop :=
  db.Reaches name zone ∧ Zone.IsAuthoritativeFor zone name

/--
`name` is an alias for `target`: the zone that is authoritative for it gives a CNAME record, which is one that it
holds or one that is synthesized from a DNAME record above the name (RFC 6672).
-/
def Database.IsAlias (db : Database) (name target : Name) : Prop :=
  ∃ zone rr, db.IsAuthority name zone ∧ zone.Gives name rr ∧ rr.RDATA = .CNAME target

/--
The zones give `a` as an address of `host`. This is stated on the data alone, with no server, message or
algorithm:

- the root zone is followed down its delegations to the zone that is authoritative for a name;
- while that zone gives a CNAME record for the name, the canonical name takes the name's place. The zone gives
  one for each name below the owner of a DNAME record (RFC 6672);
- the zone that is authoritative for the name reached gives an A or AAAA record with the address `a`.

A wildcard gives its records to the names that it covers. A name on a circle of aliases has no address, and
neither has a name that a DNAME record would make too long.
-/
inductive Database.HasAddress (db : Database) : Name → Address → Prop
  | address {host a zone rr} : db.IsAuthority host zone → zone.Gives host rr → rr.address? = some a →
      (¬ ∃ target, db.IsAlias host target) → db.HasAddress host a
  | alias {host target a} : db.IsAlias host target → db.HasAddress target a → db.HasAddress host a

/-! ## The hypothesis on the zones -/

/--
The zones are such that no record misleads a lookup, and no chain of aliases is endless. Nothing here speaks of a
server.
-/
structure Database.WellFormed (db : Database) : Prop where
  /-- Only the Internet class is modelled. -/
  internet : ∀ zone ∈ db.zones, zone.CLASS = .IN
  /-- There is a root zone. -/
  root : ∃ zone ∈ db.zones, zone.origin ≈ Name.root
  /-- There is one zone for each origin. -/
  unique : ∀ a ∈ db.zones, ∀ b ∈ db.zones, a.origin ≈ b.origin → a = b
  /-- Each zone satisfies RFC 1034, 4.2.1. -/
  zone : ∀ zone ∈ db.zones, Zone.WellFormed zone
  /-- RFC 1034, 3.6.2; RFC 2181, 10.1: a CNAME record is alone at its name. -/
  cname : ∀ zone ∈ db.zones, CNAMEIsAlone zone.RRs
  /-- RFC 6672, 2.4: no record is below the owner of a DNAME record. -/
  below : ∀ zone ∈ db.zones, Rfc6672.NothingBelow zone.RRs
  /-- RFC 6672, 2.4: a name has at most one DNAME record. -/
  dname : ∀ zone ∈ db.zones, Rfc6672.DNAMEIsSingle zone.RRs
  /-- RFC 2181, 10.3; RFC 6672, 5.1: the name of a name server is not an alias, by a CNAME or by a DNAME record. -/
  server : ∀ zone ∈ db.zones, ∀ ns ∈ zone.RRs, ∀ host, ns.RDATA = .NS host →
    ¬ ∃ target, db.IsAlias host target
  /-- RFC 4592, 4.2: no wildcard domain name owns an NS record, whose meaning is poorly defined. -/
  wildcard : ∀ zone ∈ db.zones, ∀ ns ∈ zone.RRs, ns.TYPE = .NS → ¬ IsWildcard ns.NAME
  /-- Each delegation leads to a zone of the database. -/
  delegation : ∀ parent ∈ db.zones, ∀ cut, Zone.IsCut parent cut → ∃ zone ∈ db.zones, zone.origin ≈ cut
  /-- Each zone is delegated: the way down to its own origin reaches it. -/
  delegated : ∀ zone ∈ db.zones, db.Reaches zone.origin zone
  /--
  An address that a zone holds without authority is right. Glue may be any subset of the addresses of a name
  server.
  -/
  glue : ∀ zone ∈ db.zones, ∀ rr ∈ zone.RRs, ∀ a, rr.address? = some a →
    ¬ Zone.IsAuthoritativeFor zone rr.NAME → db.HasAddress rr.NAME a
  /-- No chain of aliases returns to a name on it. -/
  noLoop : ∀ a b, Relation.TransGen db.IsAlias a b → ¬ a ≈ b

/-! ## The hypothesis on the name servers -/

/-- There is a name server at `a`, and it holds the zone. -/
def Network.Holds (net : Network) (a : Address) (zone : Zone) : Prop :=
  ∃ zones, net.server a = some zones ∧ zone ∈ zones

/--
The name server at `a` works for the zone: it holds the zone, and nothing goes wrong with any query, over UDP or
over TCP (RFC 7766, 5; RFC 9210, 3).
-/
def Network.Works (net : Network) (a : Address) (zone : Zone) : Prop :=
  net.Holds a zone ∧ ∀ transport query, net.fault transport a query = none

/--
The resolver is sure to learn `a` as an address of the name server `host`: the zones give it, and no zone that
holds addresses for `host` leaves it out. Glue that omits an address would otherwise hide it, since a resolver
that has some address for a name server does not look for more.
-/
def Database.Offers (db : Database) (host : Name) (a : Address) : Prop :=
  db.HasAddress host a ∧ ∀ zone ∈ db.zones, (∃ rr ∈ zone.RRs, rr.NAME ≈ host ∧ rr.address?.isSome) →
    ∃ rr ∈ zone.RRs, rr.NAME ≈ host ∧ rr.address? = some a

/--
The resolver can reach a name server that works for the zone. For the root, one is in `SBELT`. For another zone,
the parent can be reached, and an NS record of the delegation names a server that works for the zone at an
address the resolver is sure to learn. If the parent has no address for that server, the zones on the way to the
server's name can be reached too.
-/
inductive Network.Reachable (net : Network) (db : Database) : Zone → Prop
  | root {zone a} : zone ∈ db.zones → zone.origin ≈ Name.root → a ∈ net.SBELT → net.Works a zone →
      net.Reachable db zone
  | delegated {parent zone ns host a} : net.Reachable db parent → zone ∈ db.zones →
      Zone.IsCut parent zone.origin → ns ∈ parent.RRs → ns.NAME ≈ zone.origin → ns.RDATA = .NS host →
      db.Offers host a → net.Works a zone →
      ((¬ ∃ rr ∈ parent.RRs, IsAddressFor rr ns) → ∀ other, db.Reaches host other → net.Reachable db other) →
      net.Reachable db zone

/--
The name servers serve the zones, although some of them may be broken. A broken name server is down, gives no
response, responds with a failure, or does not hold the zone that it is listed for. It never gives wrong data.
-/
structure Network.Serves (net : Network) (db : Database) : Prop where
  /-- No name server holds a zone that is not in the database, such as an old copy. -/
  only : ∀ a zone, net.Holds a zone → zone ∈ db.zones
  /-- At least one name server works for each zone, where the resolver can reach it. -/
  reachable : ∀ zone ∈ db.zones, net.Reachable db zone

/--
The zones that a lookup of `host` needs: those on the way down the delegations to it and, if it is an alias, those
that a lookup of its canonical name needs. The zones on the way to a name server without glue are not listed here:
`Network.Reachable` asks for them.
-/
inductive Database.Needs (db : Database) : Name → Zone → Prop
  | way {host zone} : db.Reaches host zone → db.Needs host zone
  | alias {host target zone} : db.IsAlias host target → db.Needs target zone → db.Needs host zone

/--
The name servers serve the zones of the database as far as a lookup of `host` needs: as `Network.Serves`, but the
resolver must be able to reach a name server that works only for the zones that the lookup needs. The other zones
may have no name server that works (RFC 1123, 6.1.3.7).
-/
structure Network.ServesFor (net : Network) (db : Database) (host : Name) : Prop where
  /-- No name server holds a zone that is not in the database, such as an old copy. -/
  only : ∀ a zone, net.Holds a zone → zone ∈ db.zones
  /-- At least one name server works for each zone that the lookup needs, where the resolver can reach it. -/
  reachable : ∀ zone, db.Needs host zone → net.Reachable db zone

/-!
## The top-level statement

The theorem `lookup_eq_addresses` relates `lookup` to `Database.HasAddress` under the two hypotheses above. It is
stated and proved in `DNS/Lookup.lean`, after the lemmas of `DNS/Lookup/`.
-/

end DNS
