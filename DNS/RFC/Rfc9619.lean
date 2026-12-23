import DNS.RFC.Rfc1035.Message

/-!
# RFC 9619, In the DNS, QDCOUNT Is (Usually) One (July 2024)

A message has at most one question. The model has exactly one in every message (`Message`), and the theorem here says
the same of the octets.
-/
namespace DNS.RFC.Rfc9619
open Rfc1035

/-- 4: octets that are a message have the QDCOUNT 1. Octets with a greater QDCOUNT are therefore not a message. -/
theorem QDCOUNT_eq_one {data : List UInt8} {message : Message} (h : IsMessage data message)
    {header : Header} {QDCOUNT ANCOUNT NSCOUNT ARCOUNT : BitVec 16}
    (starts : HasAt data 0 (headerOctets header QDCOUNT ANCOUNT NSCOUNT ARCOUNT)) : QDCOUNT = 1 := by
  obtain ⟨AN, NS, AR, _, _, _, starts', _⟩ := h
  have same : headerOctets header QDCOUNT ANCOUNT NSCOUNT ARCOUNT = headerOctets message.Header 1 AN NS AR := by
    unfold HasAt at starts starts'
    have length (h : Header) (a b c d) : (headerOctets h a b c d).length = 12 := by simp [headerOctets, octets_length]
    rw [length] at starts starts'
    exact starts.symm.trans starts'
  unfold headerOctets at same
  have same := (List.append_inj' same (by simp [octets_length])).1
  have same := (List.append_inj' same (by simp [octets_length])).1
  have same := (List.append_inj' same (by simp [octets_length])).1
  exact octets_inj (n := 2) (List.append_inj' same (by simp [octets_length])).2

end DNS.RFC.Rfc9619
