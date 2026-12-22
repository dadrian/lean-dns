/-!
# Types that the documents share

A type is here when more than one document defines it. Nothing is transcribed yet: each type that a document
defines is a placeholder that names the clauses it will be taken from, and only `TYPE` and `Address`, whose values
the top-level statement in `DNS/Host.lean` has to name, are written out.
-/
namespace DNS

/-- A domain name. Placeholder for RFC 1034, 3.1; RFC 1035, 2.3 and 3.1; RFC 2181, 11; RFC 4343. -/
def Name : Type := sorry

/-- The types of resource records within the scope so far, by name alone. RFC 1035, 3.2.2; RFC 3596, 2.1. -/
inductive TYPE where
  | A | NS | CNAME | SOA | AAAA
deriving DecidableEq, Repr

/-- The address of a host: 32 bits (RFC 1035, 3.4.1) or 128 bits (RFC 3596, 2.2). -/
inductive Address where
  | IPv4 (address : BitVec 32)
  | IPv6 (address : BitVec 128)
deriving DecidableEq, Repr

/-- A resource record. Placeholder for RFC 1034, 3.6; RFC 1035, 3.2 to 3.4; RFC 2181, 5 and 8; RFC 3596, 2. -/
def RR : Type := sorry

/-- A zone, as a name server holds it. Placeholder for RFC 1034, 4.2; RFC 2181, 6. -/
def Zone : Type := sorry

/-- A message, which is a query or a response. Placeholder for RFC 1035, 4.1; RFC 2308, 2. -/
def Message : Type := sorry

end DNS
