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

/--
4.1.1: the response codes by which a name server reports that it did not process a query: Server failure (2) and
Refused (5).
-/
inductive Failure where
  | ServerFailure | Refused
deriving DecidableEq, Repr

/-- 4.1.1: the response to `query` that carries the response code and no records. -/
def Failure.response (failure : Failure) (query : Message) : Message where
  Header := { query.Header with
    QR := true, AA := false, TC := false, RA := false
    RCODE := match failure with
      | .ServerFailure => .ServerFailure
      | .Refused => .Refused }
  Question := query.Question
  Answer := []
  Authority := []
  Additional := []

end DNS.RFC.Rfc1035
