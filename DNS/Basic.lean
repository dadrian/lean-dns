/-!
# Types that the documents share

A type is here when more than one document defines it. A definition that belongs to one document is in the module
of that document.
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

/--
The types of resource records within the scope so far, by name alone. RFC 1035, 3.2.2; RFC 3596, 2.1; RFC 6672,
2.1.
-/
inductive TYPE where
  | A | NS | CNAME | SOA | AAAA | DNAME
deriving DecidableEq, Repr

/-- The code of a type. RFC 1035, 3.2.2; RFC 3596, 2.1; RFC 6672, 2.1. -/
def TYPE.value : TYPE → BitVec 16
  | A => 1
  | NS => 2
  | CNAME => 5
  | SOA => 6
  | AAAA => 28
  | DNAME => 39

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
  /-- RFC 6672, 2.1: the target, which takes the place of the owner at the end of each name below the owner. -/
  | DNAME {c : CLASS} (target : Name) : RDATA c
deriving DecidableEq, Repr

/-- The type of the records that carry the data. RFC 1034, 3.6; RFC 1035, 3.2.1. -/
def RDATA.TYPE {c : CLASS} : RDATA c → DNS.TYPE
  | A .. => .A
  | NS .. => .NS
  | CNAME .. => .CNAME
  | SOA .. => .SOA
  | AAAA .. => .AAAA
  | DNAME .. => .DNAME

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

/-- The address in an A or AAAA record, and `none` for a record of another type. -/
def RR.address? : RR → Option Address
  | ⟨_, .IN, _, .A a⟩ => some (.IPv4 a)
  | ⟨_, .IN, _, .AAAA a⟩ => some (.IPv6 a)
  | _ => none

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

/-- The kind of query in a message. RFC 1035, 4.1.1. The values from 3 to 15 are reserved, and have no name here. -/
inductive OPCODE where
  /-- A standard query. -/
  | QUERY
  /-- An inverse query. -/
  | IQUERY
  /-- A server status request. -/
  | STATUS
deriving DecidableEq, Repr

/--
The response code. RFC 1035, 4.1.1, and RFC 2136, 2.2, for the value 6. The other values up to 15 have no name
here.
-/
inductive RCODE where
  /-- No error condition. -/
  | NoError
  /-- The name server was unable to interpret the query. -/
  | FormatError
  /-- The name server was unable to process the query due to a problem with the name server. -/
  | ServerFailure
  /-- From an authoritative name server: the domain name of the query does not exist. -/
  | NameError
  /-- The name server does not support the requested kind of query. -/
  | NotImplemented
  /-- The name server refuses to perform the operation for policy reasons. -/
  | Refused
  /--
  A name exists when it should not (RFC 2136, 2.2). Within the scope it is set only for a name that a DNAME record
  would make too long (RFC 6672, 2.2).
  -/
  | YXDomain
deriving DecidableEq, Repr

/--
The header of a message. RFC 1034, 3.7; RFC 1035, 4.1.1. The fields have their names in the text. `Z`, which must
be zero, is left out, and so are the four counts, which are the lengths of the sections.
-/
structure Header where
  /-- The identifier that the requester assigns, which is copied into the reply. -/
  ID : BitVec 16
  /-- The message is a response, and not a query. -/
  QR : Bool
  OPCODE : DNS.OPCODE
  /-- Authoritative Answer: the responding name server is an authority for the domain name of the question. -/
  AA : Bool
  /-- TrunCation: the message was cut to the length that the transmission channel permits. -/
  TC : Bool
  /-- Recursion Desired, which is set in a query and copied into the response. -/
  RD : Bool
  /-- Recursion Available, which is set or cleared in a response. -/
  RA : Bool
  RCODE : DNS.RCODE
deriving DecidableEq, Repr

/--
The question of a message. RFC 1034, 3.7.1; RFC 1035, 4.1.2. The QTYPEs that are not types (AXFR, MAILB, MAILA and
`*`) and the QCLASS that is not a class (`*`) are left out for now, so the question asks for one type in one class.
-/
structure Question where
  QNAME : Name
  QTYPE : TYPE
  QCLASS : CLASS
deriving DecidableEq, Repr

/--
The OPT pseudo-RR of a message, by the fields of its fixed part that vary. RFC 6891, 6.1.2 to 6.1.4. Its name is the
root, its type is OPT, and it has no options here. It is not a resource record: it carries no data of the DNS, and
is in no section of a `Message`.
-/
structure OPT where
  /-- The requestor's UDP payload size, which is in the field CLASS. -/
  payload : BitVec 16
  /-- The upper 8 bits of the extended RCODE of 12 bits. -/
  EXTENDED_RCODE : BitVec 8
  /-- The implementation level of the setter. -/
  VERSION : BitVec 8
  /-- The DNSSEC OK bit. -/
  DO : Bool
deriving DecidableEq, Repr

/--
A message, which is a query or a response. RFC 1034, 3.7; RFC 1035, 4.1: the header, the question, and three
sections of resource records. A message has one question here, where the format allows any number and says that
the number is usually one. Its octets are in `DNS/RFC/Rfc1035/Message.lean`. A message may have an OPT record, which
RFC 6891 adds.
-/
structure Message where
  Header : DNS.Header
  Question : DNS.Question
  /-- The records that answer the question. -/
  Answer : List RR
  /-- The records that point toward an authoritative name server. -/
  Authority : List RR
  /-- The records that relate to the query, and are not strictly answers for the question. -/
  Additional : List RR
  /--
  The OPT record, if the message has one (RFC 6891, 6.1.1). On the wire it is in the additional section, of which
  `Additional` is the resource records.
  -/
  OPT : Option DNS.OPT := none
deriving DecidableEq, Repr

end DNS
