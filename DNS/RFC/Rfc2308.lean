import DNS.RFC.Rfc2181

/-!
# RFC 2308, Negative Caching of DNS Queries (DNS NCACHE) (March 1998)

The name that a negative answer is about, how long the answer holds, and which queries it answers from a cache. The
forms of a name error and of a NODATA response will be here once messages are transcribed.
-/
namespace DNS.RFC.Rfc2308

/--
1: "QNAME" is the name in the question or, where that resolves to a chain of CNAME records in the answer section
`answer`, the data field of the last of them, which does not resolve to another. The records may be in any order. A
chain that returns to a name on it has no last record, so there is no such name.
-/
inductive IsQNAME (answer : List RR) : (question QNAME : Name) → Prop
  | last {name} : (¬ ∃ rr ∈ answer, rr.TYPE = .CNAME ∧ rr.NAME ≈ name) → IsQNAME answer name name
  | cname {name target QNAME} : (∃ rr ∈ answer, rr.RDATA = .CNAME target ∧ rr.NAME ≈ name) →
      IsQNAME answer target QNAME → IsQNAME answer name QNAME

/-- 3, 5: the TTL of a negative answer, which is the minimum of the MINIMUM field of the SOA record and its TTL. -/
def negativeTTL (MINIMUM : BitVec 32) (ttl : TTL) : TTL :=
  if MINIMUM.toNat < ttl.toNat then MINIMUM.setWidth 31 else ttl

/-- 3, 5: nothing is lost when the field of 32 bits becomes a TTL of 31. -/
theorem negativeTTL_toNat (MINIMUM : BitVec 32) (ttl : TTL) :
    (negativeTTL MINIMUM ttl).toNat = min MINIMUM.toNat ttl.toNat := by
  have : ttl.toNat < 2 ^ 31 := ttl.isLt
  unfold negativeTTL
  split
  · rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

/--
3: the SOA record of a zone as an authoritative server puts it in the authority section of a negative answer. The
value is `none` if the record is not an SOA record.
-/
def negativeSOA : RR → Option RR
  | ⟨NAME, CLASS, TTL, .SOA MNAME RNAME SERIAL REFRESH RETRY EXPIRE MINIMUM⟩ =>
    some ⟨NAME, CLASS, negativeTTL MINIMUM TTL, .SOA MNAME RNAME SERIAL REFRESH RETRY EXPIRE MINIMUM⟩
  | _ => none

/-- 5: a negative answer in a cache, with what it is cached against. -/
inductive Negative where
  /-- A name error (NXDOMAIN). -/
  | nameError (QNAME : Name) (QCLASS : CLASS)
  /-- A no data error (NODATA). -/
  | noData (QNAME : Name) (QTYPE : TYPE) (QCLASS : CLASS)
deriving DecidableEq, Repr

/--
5: the cached negative answer is returned in response to a query for the name, type and class. RFC 8020, 3.2, extends
this for a name error: see `Rfc8020.Answers`.
-/
def Negative.Answers (negative : Negative) (name : Name) (type : TYPE) (cls : CLASS) : Prop :=
  match negative with
  | .nameError QNAME QCLASS => name ≈ QNAME ∧ cls = QCLASS
  | .noData QNAME QTYPE QCLASS => name ≈ QNAME ∧ type = QTYPE ∧ cls = QCLASS

end DNS.RFC.Rfc2308
