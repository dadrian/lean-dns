import DNS.RFC.Rfc6891

/-!
# RFC 7766, DNS Transport over TCP - Implementation Requirements (March 2016)

The two transports, and what a name server sends over each in place of a response. The network of
`DNS/Host.lean` still carries whole messages, and the resolver of RFC 1034 does not ask again over TCP when a
response is truncated: the clause table has that as not met. Connections are not modelled.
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
4: `sent` is the response `whole` truncated so that it fits within `limit` octets with the OPT record `opt`: a part of
it, with the TC flag set.
-/
structure IsTruncatedTo (limit : Nat) (opt : Option OPT) (whole sent : Message) : Prop
    extends Rfc2181.IsPartOf sent whole where
  TC : sent.Header.TC = true
  fits : Fits limit sent opt

/--
4, 5: `sent` is what a name server sends over the transport in place of the response `whole`, to a request with the
OPT record `request`, when its own OPT record is `response`. Over TCP it is the whole response. Over UDP it is the
whole response if that fits within the limit of the request, and else a truncated one.

The TC flag is set whenever anything is left out, also when that is only a record of the additional section. RFC
2181, 9, would have it clear then, and RFC 9471, 3.2, leaves it open for the glue of sibling domains. A response of
any size is sent over TCP, where the length field has room for 65535 octets.
-/
def IsSentOver (transport : Transport) (request response : Option OPT) (whole sent : Message) : Prop :=
  match transport with
  | .TCP => sent = whole
  | .UDP => Fits (udpLimit request) whole response ∧ sent = whole ∨
      ¬ Fits (udpLimit request) whole response ∧ IsTruncatedTo (udpLimit request) response whole sent

/-- 4: a response that arrives without the TC flag is the whole response, over either transport. -/
theorem IsSentOver.whole {transport : Transport} {request response : Option OPT} {whole sent : Message}
    (h : IsSentOver transport request response whole sent) (clear : sent.Header.TC = false) : sent = whole := by
  cases transport with
  | TCP => exact h
  | UDP =>
    rcases h with ⟨_, rfl⟩ | ⟨_, truncated⟩
    · rfl
    · rw [truncated.TC] at clear
      cases clear

/-- 4, 5: over TCP the response is not truncated. -/
theorem isSentOver_TCP (request response : Option OPT) (whole sent : Message) :
    IsSentOver .TCP request response whole sent ↔ sent = whole := Iff.rfl

end DNS.RFC.Rfc7766
