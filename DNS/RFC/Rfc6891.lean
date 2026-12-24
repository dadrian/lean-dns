import DNS.RFC.Rfc1035.Message

/-!
# RFC 6891, Extension Mechanisms for DNS (EDNS(0)) (April 2013)

The OPT record, by which a requestor says how large a response it can take over UDP, and the size that follows for
a response. The record is defined by itself here: a `Message` has no place for it yet, and the two algorithms of
RFC 1034 neither send it nor read it. The clause table says which requirements wait for that.
-/
namespace DNS.RFC.Rfc6891
open Rfc1035

/--
6.1.2, 6.1.3, 6.1.4: the OPT pseudo-RR, by the fields of its fixed part that vary. Its name is the root, its type is
OPT, and it has no options here.
-/
structure OPT where
  /-- 6.1.2: the requestor's UDP payload size, which is in the field CLASS. -/
  payload : BitVec 16
  /-- 6.1.3: the upper 8 bits of the extended RCODE of 12 bits. -/
  EXTENDED_RCODE : BitVec 8
  /-- 6.1.3: the implementation level of the setter. -/
  VERSION : BitVec 8
  /-- 6.1.4: the DNSSEC OK bit. -/
  DO : Bool
deriving DecidableEq, Repr

/-- 6.1.1, 9: the code of the type OPT. -/
def typeValue : BitVec 16 := 41

/-- 6.1.3, 6.1.4: the 32 bits of the field TTL: the extended RCODE, the version, DO, and Z, which is zero. -/
def ttlField (opt : OPT) : BitVec 32 := opt.EXTENDED_RCODE ++ opt.VERSION ++ BitVec.ofBool opt.DO ++ 0#15

/--
6.1.2: an OPT record as octets: the name of the root, the type, the payload size in the place of the class, the
extended RCODE and flags in the place of the TTL, and RDLEN, which is zero for a record without options.
-/
def optOctets (opt : OPT) : List UInt8 :=
  [0] ++ octets 2 typeValue ++ octets 2 opt.payload ++ octets 4 (ttlField opt) ++ octets 2 0

/-- 6.1.2: an OPT record without options has 11 octets. -/
theorem optOctets_length (opt : OPT) : (optOctets opt).length = 11 := by simp [optOctets, octets_length]

/-- 6.1.3: the extended RCODE of 12 bits: the 8 bits of the OPT record above the 4 bits of the header. -/
def extendedRCODE (opt : OPT) (RCODE : RCODE) : BitVec 12 := opt.EXTENDED_RCODE ++ rcodeValue RCODE

/-- 6.1.3, 9: the extended RCODE of a responder that does not implement the version of the request. -/
def BADVERS : BitVec 12 := 16

/-- 6.1.3: the version of the request is that of this document, which is 0. -/
def IsVersion0 (opt : OPT) : Prop := opt.VERSION = 0

instance (opt : OPT) : Decidable (IsVersion0 opt) := inferInstanceAs (Decidable (_ = _))

/-- 6.2.3, 6.2.5: the payload size that an OPT record gives. A value lower than 512 is treated as equal to 512. -/
def payloadSize (opt : OPT) : Nat := max 512 opt.payload.toNat

/--
4.3, 6.2.3, 7: the most octets of a response over UDP to a request, by the OPT record of the request if it has one.
A requestor that sends none does not implement the extensions, and the limit is that of RFC 1035, 2.3.4.
-/
def udpLimit : Option OPT → Nat
  | none => 512
  | some opt => payloadSize opt

/-- 6.2.3: no request lowers the limit of RFC 1035 on a response over UDP. -/
theorem le_udpLimit (request : Option OPT) : 512 ≤ udpLimit request := by
  cases request with
  | none => exact Nat.le_refl _
  | some opt => exact Nat.le_max_left _ _

/--
6.1.1, 7: `response` may be the OPT record of the response to a request with `request`: a responder includes one
exactly if the request has one.
-/
def Responds (request response : Option OPT) : Prop := response.isSome = request.isSome

/--
6.1.1: the number of octets of a message that has `opt` in its additional section, without compression. It is `none`
where the message has no octets, by `Rfc1035.messageOctets`.
-/
def size (message : Message) (opt : Option OPT) : Option Nat :=
  (messageOctets message).map fun data => data.length + ((opt.map optOctets).getD []).length

/-- 4.3: the message, with its OPT record if it has one, has at most `limit` octets. -/
def Fits (limit : Nat) (message : Message) (opt : Option OPT) : Prop :=
  ∃ octets, size message opt = some octets ∧ octets ≤ limit

end DNS.RFC.Rfc6891
