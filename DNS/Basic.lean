/-!
# Types that the documents share

A type is here when more than one document defines it. A definition that belongs to one document is in the module
of that document. `Message` is still a placeholder, which names the clauses it will be taken from.
-/
namespace DNS

/--
A label other than the null label of the root. RFC 1034, 3.1; RFC 1035, 2.3.4 and 3.1; RFC 2181, 11: from 1 to 63
octets, of any value.

`=` on labels compares the octets. The comparison of the DNS, which ignores the case of ASCII letters, is `≈`, from
RFC 4343, 3.
-/
structure Label where
  octets : List UInt8
  length_pos : 0 < octets.length
  length_le : octets.length ≤ 63
deriving DecidableEq, Repr

/--
A domain name. RFC 1034, 3.1; RFC 1035, 2.3.4 and 3.1; RFC 2181, 11: the labels on the path from a node to the root,
the most specific first. The null label of the root, which ends every name, is left implicit, so the name of the root
has no labels here.

The octets that represent the name are at most 255: those of each label, a length octet for each label, and the zero
octet of the root. The case of the labels is kept, and `=` and `≈` differ as they do on labels.
-/
structure Name where
  labels : List Label
  length_le : (labels.map (·.octets.length + 1)).sum + 1 ≤ 255
deriving DecidableEq, Repr

/-- The name of the root, which is the zero length full name. RFC 1034, 3.1; RFC 2181, 11. -/
def Name.root : Name := ⟨[], by decide⟩

/-- The types of resource records within the scope so far, by name alone. RFC 1035, 3.2.2; RFC 3596, 2.1. -/
inductive TYPE where
  | A | NS | CNAME | SOA | AAAA
deriving DecidableEq, Repr

/-- The code of a type. RFC 1035, 3.2.2; RFC 3596, 2.1. -/
def TYPE.value : TYPE → BitVec 16
  | A => 1
  | NS => 2
  | CNAME => 5
  | SOA => 6
  | AAAA => 28

/-- The classes, by name alone. RFC 1034, 3.6; RFC 1035, 3.2.4. -/
inductive CLASS where
  | IN | CS | CH | HS
deriving DecidableEq, Repr

/-- The code of a class. RFC 1035, 3.2.4. -/
def CLASS.value : CLASS → BitVec 16
  | IN => 1
  | CS => 2
  | CH => 3
  | HS => 4

/--
A time to live, in seconds. RFC 1034, 3.6, and RFC 1035, 3.2.1, as RFC 2181, 8, settles them: an unsigned number of
at most 2^31 - 1.
-/
abbrev TTL : Type := BitVec 31

/-- The address of a host: 32 bits (RFC 1035, 3.4.1) or 128 bits (RFC 3596, 2.2). -/
inductive Address where
  | IPv4 (address : BitVec 32)
  | IPv6 (address : BitVec 128)
deriving DecidableEq, Repr

/--
The data of a resource record of a class, which describes the resource. Each constructor is a type of record, and its
arguments are the fields of the format, by their names in the text. The address records exist only in the Internet
class.
-/
inductive RDATA : CLASS → Type where
  /-- RFC 1035, 3.4.1. -/
  | A (ADDRESS : BitVec 32) : RDATA .IN
  /-- RFC 1035, 3.3.11: a host which should be authoritative for the class and the domain of the owner. -/
  | NS {c : CLASS} (NSDNAME : Name) : RDATA c
  /-- RFC 1035, 3.3.1: the canonical name, for which the owner is an alias. -/
  | CNAME {c : CLASS} (CNAME : Name) : RDATA c
  /-- RFC 1035, 3.3.13. The times are in seconds. -/
  | SOA {c : CLASS} (MNAME RNAME : Name) (SERIAL REFRESH RETRY EXPIRE MINIMUM : BitVec 32) : RDATA c
  /-- RFC 3596, 2.1 and 2.2. -/
  | AAAA (ADDRESS : BitVec 128) : RDATA .IN
deriving DecidableEq, Repr

/-- The type of the records that carry the data. RFC 1034, 3.6; RFC 1035, 3.2.1. -/
def RDATA.TYPE {c : CLASS} : RDATA c → DNS.TYPE
  | A .. => .A
  | NS .. => .NS
  | CNAME .. => .CNAME
  | SOA .. => .SOA
  | AAAA .. => .AAAA

/--
A resource record. RFC 1034, 3.6; RFC 1035, 3.2.1: the owner's name, the class, the time to live and the data. The
type is not a field, because the data determines it: see `RR.TYPE`.
-/
structure RR where
  NAME : Name
  CLASS : DNS.CLASS
  TTL : DNS.TTL
  RDATA : DNS.RDATA CLASS
deriving DecidableEq, Repr

/-- The type of a resource record. RFC 1034, 3.6; RFC 1035, 3.2.1. -/
def RR.TYPE (rr : RR) : DNS.TYPE := rr.RDATA.TYPE

/--
A zone, as a name server holds it. RFC 1034, 4.2; RFC 2181, 6: the name of its top node, which identifies it, its
class, and the resource records that describe it, glue and the NS records of its cuts among them.

The order of the records means nothing (RFC 1034, 3.6). What the documents require of the records is stated apart, so
that a zone which breaks a rule can still be written down: `Zone.WellFormed` and `CNAMEIsAlone` in RFC 1034,
`NoDuplicates` and `SameTTL` in RFC 2181.
-/
structure Zone where
  origin : Name
  CLASS : DNS.CLASS
  RRs : List RR
deriving DecidableEq, Repr

/-- A message, which is a query or a response. Placeholder for RFC 1035, 4.1; RFC 2308, 2. -/
def Message : Type := sorry

end DNS
