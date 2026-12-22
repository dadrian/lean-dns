import DNS.RFC.Rfc1034

/-!
# Looking up the addresses of a host

This file is ours and transcribes no document. It states what the transcriptions under `DNS/RFC` are meant to add
up to: a resolver that follows RFC 1034, asking name servers that follow RFC 1034, finds exactly the addresses
that the zones hold for a host name.

Nothing here is proved, and most of what the statement rests on is a placeholder.
-/
namespace DNS
open RFC

/-- The name servers that a resolver can reach, at one moment. -/
structure Network where
  /-- The zones that the name server at an address holds, if there is a name server at that address. -/
  server : Address → Option (List Zone)
  /-- The servers that the resolver knows before it has asked anything: `SBELT` in RFC 1034, 5.3.2. -/
  SBELT : List Address

/--
The response to a query sent to an address. A name server there answers from its zones by the algorithm of
RFC 1034, 4.3.2, and no query or response is lost.
-/
def Network.send (net : Network) (to : Address) (query : Message) : Option Message :=
  (net.server to).map (Rfc1034.NameServer.algorithm · query)

/-- The address in an A or AAAA record, and `none` for a record of another type. -/
def RR.address? : RR → Option Address := sorry

/--
The addresses that a resolver finds for a host: the "host name to host address translation" of RFC 1034, 5.2.1,
by the resolver's algorithm (5.3.3) for the A records and for the AAAA records. `choice` is what that algorithm
leaves to the resolver. The value is `none` if a request fails or does not end.
-/
def lookup (net : Network) (choice : Rfc1034.Resolver.Choice) (host : Name) : Option (List Address) := do
  let A ← Rfc1034.Resolver.algorithm net.SBELT net.send choice host .A
  let AAAA ← Rfc1034.Resolver.algorithm net.SBELT net.send choice host .AAAA
  return (A ++ AAAA).filterMap RR.address?

/-- The zones of the domain name space, at one moment. -/
structure Database where
  zones : List Zone

/--
The zones give `a` as an address of `host`. This is to be stated on the data alone, with no server, message or
algorithm:

- the root zone is followed down its delegations to the zone that is authoritative for a name;
- while that zone has a CNAME record at the name, the canonical name takes the name's place;
- the name reached has an A or AAAA record with the address `a` in the zone that is authoritative for it.
-/
def Database.HasAddress (db : Database) (host : Name) (a : Address) : Prop := sorry

/--
The zones are such that every lookup can end:

- there is one zone for each origin, and the root zone is among them;
- each zone satisfies the requirements of the documents, such as that a CNAME record is alone at its name;
- each delegation leads to a zone of the database, and the glue beside it is the addresses of that zone's name
  servers;
- no chain of CNAME records returns to a name on it;
- the name servers of the zones can be found in turn: no zones need each other's name servers in a circle.
-/
def Database.WellFormed (db : Database) : Prop := sorry

/--
The name servers serve the zones:

- `SBELT` is not empty, and at each of its addresses is a name server that holds the root zone;
- at every address that the zones give for a name server of a zone is a name server that holds that zone;
- no name server holds a zone that is not in the database.
-/
def Network.Serves (net : Network) (db : Database) : Prop := sorry

/--
**The top-level statement.** If the zones are well formed and the name servers serve them, then a lookup of the
addresses of a host ends, whatever the resolver chooses on the way, and it finds exactly the addresses that the
zones give for the host.
-/
theorem lookup_eq_addresses (db : Database) (net : Network) (wf : db.WellFormed) (serves : net.Serves db)
    (choice : Rfc1034.Resolver.Choice) (host : Name) :
    ∃ found, lookup net choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a := sorry

end DNS
