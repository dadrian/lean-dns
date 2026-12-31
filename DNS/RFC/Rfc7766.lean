import DNS.RFC.Rfc6891

/-!
# RFC 7766, DNS Transport over TCP - Implementation Requirements (March 2016)

The two transports, and what a name server sends over each in place of a response. The network of `DNS/Host.lean`
has both, and the resolver of RFC 1034 asks again over TCP when a response over UDP is truncated. What the document
requires of the two algorithms is in `DNS/RFC/Rfc7766/Requirements.lean`. Connections are not modelled.
-/
namespace DNS.RFC.Rfc7766
open Rfc1035 Rfc6891

/-- 5: the transports, both of which an implementation must support. -/
inductive Transport where
  | UDP
  | TCP
deriving DecidableEq, Repr

/--
8: a message as it is passed to TCP: the length field of two octets (RFC 1035, 4.2.2), and the message. It is `none`
for a message that is too long for the length field.
-/
def tcpOctets (message : List UInt8) : Option (List UInt8) :=
  if h : message.length < 2 ^ 16 then some (octets 2 (BitVec.ofNatLT _ h) ++ message) else none

/--
4: `sent` is the response `whole` truncated so that it fits within `limit` octets: a part of it, with the TC flag
set and with the same OPT record.
-/
structure IsTruncatedTo (limit : Nat) (whole sent : Message) : Prop extends Rfc2181.IsPartOf sent whole where
  TC : sent.Header.TC = true
  OPT : sent.OPT = whole.OPT
  fits : Fits limit sent

/--
4, 5: `sent` is what a name server sends over the transport in place of the response `whole`, to a request with the
OPT record `request`. Over TCP it is the whole response. Over UDP it is the whole response if that fits within the
limit of the request, and else a truncated one.

The TC flag is set whenever anything is left out, also when that is only a record of the additional section. RFC
2181, 9, would have it clear then, and RFC 9471, 3.2, leaves it open for the glue of sibling domains. A response of
any size is sent over TCP, where the length field has room for 65535 octets.
-/
def IsSentOver (transport : Transport) (request : Option OPT) (whole sent : Message) : Prop :=
  match transport with
  | .TCP => sent = whole
  | .UDP => Fits (udpLimit request) whole ∧ sent = whole ∨
      ¬ Fits (udpLimit request) whole ∧ IsTruncatedTo (udpLimit request) whole sent

/-- 4: a response that arrives without the TC flag is the whole response, over either transport. -/
theorem IsSentOver.whole {transport : Transport} {request : Option OPT} {whole sent : Message}
    (h : IsSentOver transport request whole sent) (clear : sent.Header.TC = false) : sent = whole := by
  cases transport with
  | TCP => exact h
  | UDP =>
    rcases h with ⟨_, rfl⟩ | ⟨_, truncated⟩
    · rfl
    · rw [truncated.TC] at clear
      cases clear

/-- 4, 5: over TCP the response is not truncated. -/
theorem isSentOver_TCP (request : Option OPT) (whole sent : Message) :
    IsSentOver .TCP request whole sent ↔ sent = whole := Iff.rfl

/--
4, with RFC 6891, 7: the least that is left of a response: the header with the TC flag set, the question, and the
OPT record if the response has one.
-/
def truncated (whole : Message) : Message where
  Header := { whole.Header with TC := true }
  Question := whole.Question
  Answer := []
  Authority := []
  Additional := []
  OPT := whole.OPT

/--
4, 5: what the name server of the model sends over the transport in place of the response `whole`, to a request
with the OPT record `request`: of the responses that `IsSentOver` allows over UDP for one that does not fit, it is
the least.
-/
def sent (transport : Transport) (request : Option OPT) (whole : Message) : Message :=
  match transport with
  | .TCP => whole
  | .UDP => if Fits (udpLimit request) whole then whole else truncated whole

/-- 4: the least response has at most 512 octets: 12 of the header, at most 259 of the question, 11 of the OPT record. -/
theorem truncated_fits (whole : Message) : Fits 512 (truncated whole) := by
  have name := nameOctets_length_le whole.Question.QNAME
  have opt : ((whole.OPT.map optOctets).getD []).length ≤ 11 := by
    cases whole.OPT with
    | none => simp
    | some opt => simp [optOctets_length]
  refine ⟨_, by simp [size, truncated, messageOctets]; rfl, ?_⟩
  simp [headerOctets, questionOctets, octets_length]
  omega

/-- 4, 5: what the name server of the model sends is a response that the text allows. -/
theorem sent_isSentOver (transport : Transport) (request : Option OPT) (whole : Message) :
    IsSentOver transport request whole (sent transport request whole) := by
  cases transport with
  | TCP => rfl
  | UDP =>
    unfold sent IsSentOver
    dsimp only
    split
    · next fits => exact .inl ⟨fits, rfl⟩
    · next long =>
      refine .inr ⟨long, ⟨⟨rfl, rfl, List.nil_prefix, List.nil_prefix, List.nil_sublist _, by simp [truncated], ?_⟩,
        rfl, rfl, ?_⟩⟩
      · intro rr mem
        cases mem
      · obtain ⟨octets, eq, le⟩ := truncated_fits whole
        exact ⟨octets, eq, Nat.le_trans le (le_udpLimit request)⟩

end DNS.RFC.Rfc7766
