import DNS.RFC.Rfc1035.Message

/-!
# RFC 6891, Extension Mechanisms for DNS (EDNS(0)) (April 2013)

The OPT record, by which a requestor says how large a response it can take over UDP, and the size that follows for
a response. The record is a field of a `Message`, in `DNS/Basic.lean`. The resolver of RFC 1034 sends one with each
query, and the name server answers with one.
-/
namespace DNS.RFC.Rfc6891
open Rfc1035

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
6.1.3, 6.2.5: the OPT record of a requestor that takes `payload` octets over UDP, and that of a responder which
takes as many: the version is 0, and no extended RCODE or flag is set.
-/
def opt (payload : BitVec 16) : OPT := { payload, EXTENDED_RCODE := 0, VERSION := 0, DO := false }

/-- 6.2.5: the payload size of the name server's own OPT record, which no requestor of the model uses. -/
def responderPayload : BitVec 16 := 1232

/--
6.1.3: the response to a request with an OPT record of a version that the responder does not implement: the header,
the question, and an OPT record with which the extended RCODE is BADVERS.
-/
def badVersion (query : Message) : Message where
  Header := { query.Header with QR := true, AA := false, TC := false, RA := false, RCODE := .NoError }
  Question := query.Question
  Answer := []
  Authority := []
  Additional := []
  OPT := some { opt responderPayload with EXTENDED_RCODE := 1 }

/-- 6.1.3: the extended RCODE of that response is BADVERS. -/
theorem badVersion_extendedRCODE (query : Message) :
    ((badVersion query).OPT.map fun opt => extendedRCODE opt (badVersion query).Header.RCODE) = some BADVERS := by
  simp only [badVersion, Option.map_some, extendedRCODE, opt, rcodeValue, BADVERS]
  decide

/--
6.1.1: the number of octets of a message, with those of its OPT record if it has one, without compression. It is
`none` where the message has no octets, by `Rfc1035.messageOctets`.
-/
def size (message : Message) : Option Nat :=
  (messageOctets message).map fun data => data.length + ((message.OPT.map optOctets).getD []).length

/-- 4.3: the message, with its OPT record if it has one, has at most `limit` octets. -/
def Fits (limit : Nat) (message : Message) : Prop := ∃ octets, size message = some octets ∧ octets ≤ limit

instance (limit : Nat) (message : Message) : Decidable (Fits limit message) :=
  decidable_of_iff ((size message).any (· ≤ limit) = true) (by unfold Fits; cases size message <;> simp)

end DNS.RFC.Rfc6891
