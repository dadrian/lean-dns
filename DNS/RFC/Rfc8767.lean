import DNS.RFC.Rfc2181

/-!
# RFC 8767, Serving Stale Data to Improve DNS Resiliency (March 2020)

How the TTL field of a received record is read. The use of data after its TTL has run out is not transcribed, since
time is not modelled. What the document requires of the resolver is in `DNS/RFC/Rfc8767/Requirements.lean`.
-/
namespace DNS.RFC.Rfc8767

/--
4: the TTL that a received field gives, with values capped at `cap`. A value that has the high-order bit set is
positive, where RFC 2181, 8, takes it as zero.
-/
def ttlOfField (cap : TTL) (field : BitVec 32) : TTL :=
  if field.toNat ≤ cap.toNat then field.extractLsb' 0 31 else cap

/-- 4: the recommended cap, which is 7 days. -/
def recommendedCap : TTL := 604800

/-- 4: the highest cap that a TTL can have, by RFC 2181, 8. -/
def highestCap : TTL := BitVec.allOnes 31

/-- 4: no TTL is above the highest cap. -/
theorem le_highestCap (ttl : BitVec 31) : ttl ≤ highestCap := by
  have : ttl.toNat < 2 ^ 31 := ttl.isLt
  rw [BitVec.le_def, highestCap, BitVec.toNat_allOnes]
  omega

/-- 4: the value is the number in the field, as an unsigned integer of 32 bits, or the cap if that is less. -/
theorem ttlOfField_toNat (cap : TTL) (field : BitVec 32) :
    (ttlOfField cap field).toNat = min field.toNat cap.toNat := by
  have : cap.toNat < 2 ^ 31 := cap.isLt
  unfold ttlOfField
  split
  · rw [BitVec.extractLsb'_toNat, Nat.shiftRight_zero, Nat.mod_eq_of_lt (by omega)]
    omega
  · omega

/-- 4: a TTL that is transmitted as RFC 2181, 8, says is received unchanged if it is not above the cap. -/
theorem ttlOfField_fieldOfTTL {cap ttl : TTL} (h : ttl ≤ cap) : ttlOfField cap (Rfc2181.fieldOfTTL ttl) = ttl := by
  have value : (Rfc2181.fieldOfTTL ttl).toNat = ttl.toNat := by simp [Rfc2181.fieldOfTTL, BitVec.toNat_append]
  apply BitVec.eq_of_toNat_eq
  rw [ttlOfField_toNat, value]
  exact Nat.min_eq_left h

/-- 4: with the highest cap, the only change from RFC 2181, 8, is for a field with the high-order bit set. -/
theorem ttlOfField_eq {field : BitVec 32} (h : field.msb = false) :
    ttlOfField highestCap field = Rfc2181.ttlOfField field := by
  have : 2 * field.toNat < 2 ^ 32 := BitVec.msb_eq_false_iff_two_mul_lt.1 h
  have : field.toNat ≤ highestCap.toNat := by simp [highestCap]; omega
  simp [ttlOfField, Rfc2181.ttlOfField, h, this]

/-- 4, 6: a field with the high-order bit set gives the cap, and not zero. -/
theorem ttlOfField_msb {cap : TTL} {field : BitVec 32} (h : field.msb = true) : ttlOfField cap field = cap := by
  have : 2 ^ 32 ≤ 2 * field.toNat := BitVec.msb_eq_true_iff_two_mul_ge.1 h
  have : cap.toNat < 2 ^ 31 := cap.isLt
  exact ite_eq_right (by omega)

end DNS.RFC.Rfc8767
