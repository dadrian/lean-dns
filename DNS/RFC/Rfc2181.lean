import DNS.RFC.Rfc4343

/-!
# RFC 2181, Clarifications to the DNS Specification (July 1997)

RRSets and TTLs. Zone cuts and the rule for CNAME records are in `DNS/RFC/Rfc1034.lean`, beside the text that this
document clarifies.
-/
namespace DNS.RFC.Rfc2181

/-- 5: the data of two records is equal. The names in it are compared as names, without regard to case. -/
def SameData {c d : CLASS} : RDATA c → RDATA d → Prop
  | .A a, .A b => a = b
  | .NS a, .NS b => a ≈ b
  | .CNAME a, .CNAME b => a ≈ b
  | .SOA m r s f t e n, .SOA m' r' s' f' t' e' n' =>
    m ≈ m' ∧ r ≈ r' ∧ s = s' ∧ f = f' ∧ t = t' ∧ e = e' ∧ n = n'
  | .AAAA a, .AAAA b => a = b
  | _, _ => False

/-- 5: the Resource Record Set of a label, class and type: the records of `rrs` that have all three. -/
def RRSet (rrs : List RR) (NAME : Name) (CLASS : CLASS) (TYPE : TYPE) : List RR :=
  rrs.filter fun rr => rr.NAME ≈ NAME ∧ rr.CLASS = CLASS ∧ rr.TYPE = TYPE

/-- 5: no two of the records have label, class, type and data all equal. -/
def NoDuplicates (rrs : List RR) : Prop :=
  rrs.Pairwise fun a b => ¬ (a.NAME ≈ b.NAME ∧ a.CLASS = b.CLASS ∧ a.TYPE = b.TYPE ∧ SameData a.RDATA b.RDATA)

/-- 5.2: the TTLs of all the records in an RRSet are the same. -/
def SameTTL (rrs : List RR) : Prop :=
  ∀ a ∈ rrs, ∀ b ∈ RRSet rrs a.NAME a.CLASS a.TYPE, a.TTL = b.TTL

/-- 8: the 32 bit field that transmits a TTL. Its most significant bit is zero, and the TTL is the other 31. -/
def fieldOfTTL (ttl : TTL) : BitVec 32 := 0#1 ++ ttl

/-- 8: the TTL that a received field gives, which is zero if the most significant bit is set. -/
def ttlOfField (field : BitVec 32) : TTL := if field.msb then 0 else field.extractLsb' 0 31

/-- 8: a TTL that is transmitted is received unchanged. -/
theorem ttlOfField_fieldOfTTL (ttl : BitVec 31) : ttlOfField (fieldOfTTL ttl) = ttl := by
  have value : (fieldOfTTL ttl).toNat = ttl.toNat := by simp [fieldOfTTL, BitVec.toNat_append]
  have sign : (fieldOfTTL ttl).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, value]
    have := ttl.isLt
    omega
  apply BitVec.eq_of_toNat_eq
  simp [ttlOfField, sign, value, BitVec.extractLsb'_toNat]
  exact ttl.isLt

end DNS.RFC.Rfc2181
