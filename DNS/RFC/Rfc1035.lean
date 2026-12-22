import DNS.Basic

/-!
# RFC 1035, Domain Names - Implementation and Specification (November 1987)

The octets of a domain name. The fields of resource records are types of `DNS/Basic.lean`, which this document shares
with others. Their octets, and the format of messages, are not transcribed yet.
-/
namespace DNS.RFC.Rfc1035

/--
3.1: a domain name as octets, without compression. Each label is a length octet and that number of octets, and the
null label of the root ends the name.
-/
def nameOctets (name : Name) : List UInt8 :=
  name.labels.flatMap (fun label =>
    UInt8.ofNatLT label.octets.length (Nat.lt_of_le_of_lt label.length_le (by decide)) :: label.octets) ++ [0]

/-- 3.1: the total length of a domain name, its label octets and length octets, is 255 octets or less. -/
theorem nameOctets_length_le (name : Name) : (nameOctets name).length ≤ 255 := by
  simpa [nameOctets, List.length_flatMap] using name.length_le

end DNS.RFC.Rfc1035
