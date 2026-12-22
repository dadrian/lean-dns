import DNS.RFC.Rfc2181

/-!
# RFC 2308, Negative Caching of DNS Queries (DNS NCACHE) (March 1998)

The forms of a negative answer, the name that it is about, how long it holds, and which queries it answers from a
cache.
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

/-- 2.1: the response is a name error (NXDOMAIN), whatever records are in its authority section. -/
def IsNameError (response : Message) : Prop :=
  response.Header.QR = true ∧ response.Header.RCODE = .NameError

/-- 2.1: the response says that the domain `name` does not exist. It is the QNAME, at the end of the CNAME records. -/
def Denies (response : Message) (name : Name) : Prop :=
  IsNameError response ∧ IsQNAME response.Answer response.Question.QNAME name

/-- 2.2: the authority section has a record of the type. -/
def InAuthority (response : Message) (type : TYPE) : Prop := ∃ rr ∈ response.Authority, rr.TYPE = type

/--
2.2: the response has the RCODE NOERROR, and no relevant answers in the answer section: no records of the type and
class of the question. The CNAME records that lead to the QNAME may be there.
-/
def IsEmptyAnswer (response : Message) : Prop :=
  response.Header.QR = true ∧ response.Header.RCODE = .NoError ∧
    ¬ ∃ rr ∈ response.Answer, rr.TYPE = response.Question.QTYPE ∧ rr.CLASS = response.Question.QCLASS

/--
2.2: the response is a NODATA response: the QNAME is valid but has no records of the type. The authority section has an
SOA record, or no NS records.
-/
def IsNoData (response : Message) : Prop :=
  IsEmptyAnswer response ∧ (InAuthority response .SOA ∨ ¬ InAuthority response .NS)

/-- 2.1, 2.2: the response is a referral: the authority section has NS records and no SOA record. -/
def IsReferral (response : Message) : Prop :=
  IsEmptyAnswer response ∧ InAuthority response .NS ∧ ¬ InAuthority response .SOA

/-- 2.2: a response without relevant answers is either a NODATA response or a referral. -/
theorem isNoData_iff_not_isReferral {response : Message} (h : IsEmptyAnswer response) :
    IsNoData response ↔ ¬ IsReferral response := by
  simp only [IsNoData, IsReferral, h, true_and]
  by_cases InAuthority response .SOA <;> by_cases InAuthority response .NS <;> simp_all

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
5: the negative answer is what a resolver caches from the response. A response without an SOA record should not be
cached, so nothing is cached from it here.
-/
def Negative.IsFrom (negative : Negative) (response : Message) : Prop :=
  InAuthority response .SOA ∧
    match negative with
    | .nameError QNAME QCLASS => Denies response QNAME ∧ QCLASS = response.Question.QCLASS
    | .noData QNAME QTYPE QCLASS =>
      IsNoData response ∧ IsQNAME response.Answer response.Question.QNAME QNAME ∧
        QTYPE = response.Question.QTYPE ∧ QCLASS = response.Question.QCLASS

/--
5: the cached negative answer is returned in response to a query for the name, type and class. RFC 8020, 3.2, extends
this for a name error: see `Rfc8020.Answers`.
-/
def Negative.Answers (negative : Negative) (name : Name) (type : TYPE) (cls : CLASS) : Prop :=
  match negative with
  | .nameError QNAME QCLASS => name ≈ QNAME ∧ cls = QCLASS
  | .noData QNAME QTYPE QCLASS => name ≈ QNAME ∧ type = QTYPE ∧ cls = QCLASS

end DNS.RFC.Rfc2308
