import DNS.RFC.Rfc1034.Algorithms
import DNS.Text

/-!
# RFC 1034, section 6: a scenario

This file is part of the module of RFC 1034, and its clauses are in the same table. It has the zones and the name
servers of the text's scenario, with the example queries and the example resolution, as theorems on the algorithms in
`DNS/RFC/Rfc1034/Algorithms.lean`. The example of wildcards in 4.3.3 is here too.

Records of types that are outside the scope (MX, HINFO and PTR) are left out. The name servers have no cache, so the
responses that the text gives from a cache are left out as well.
-/
namespace DNS.RFC.Rfc1034.Scenario
open Resolver

/-- 6: an address in the notation of the text, such as 26.0.0.73. -/
def ip (a b c d : BitVec 8) : BitVec 32 := a ++ b ++ c ++ d

/-- 6.1: the SOA record of the root zone. -/
def rootSOA : RR := ⟨name ".", .IN, 86400,
  .SOA (name "SRI-NIC.ARPA.") (name "HOSTMASTER.SRI-NIC.ARPA.") 870611 1800 300 604800 86400⟩

/-- 6.1: the root zone. The TTL of an authoritative record is the MINIMUM field of the SOA record. -/
def rootZone : Zone where
  origin := name "."
  CLASS := .IN
  RRs := [
    rootSOA,
    ⟨name ".", .IN, 86400, .NS (name "A.ISI.EDU.")⟩,
    ⟨name ".", .IN, 86400, .NS (name "C.ISI.EDU.")⟩,
    ⟨name ".", .IN, 86400, .NS (name "SRI-NIC.ARPA.")⟩,
    ⟨name "MIL.", .IN, 86400, .NS (name "SRI-NIC.ARPA.")⟩,
    ⟨name "MIL.", .IN, 86400, .NS (name "A.ISI.EDU.")⟩,
    ⟨name "EDU.", .IN, 86400, .NS (name "SRI-NIC.ARPA.")⟩,
    ⟨name "EDU.", .IN, 86400, .NS (name "C.ISI.EDU.")⟩,
    ⟨name "SRI-NIC.ARPA.", .IN, 86400, .A (ip 26 0 0 73)⟩,
    ⟨name "SRI-NIC.ARPA.", .IN, 86400, .A (ip 10 0 0 51)⟩,
    ⟨name "ACC.ARPA.", .IN, 86400, .A (ip 26 6 0 65)⟩,
    ⟨name "USC-ISIC.ARPA.", .IN, 86400, .CNAME (name "C.ISI.EDU.")⟩,
    ⟨name "A.ISI.EDU.", .IN, 86400, .A (ip 26 3 0 103)⟩,
    ⟨name "C.ISI.EDU.", .IN, 86400, .A (ip 10 0 0 52)⟩]

/-- 6.1: the records of the EDU zone that delegate ISI.EDU, with the glue. -/
def isiNS : List RR := [
  ⟨name "ISI.EDU.", .IN, 172800, .NS (name "VAXA.ISI.EDU.")⟩,
  ⟨name "ISI.EDU.", .IN, 172800, .NS (name "A.ISI.EDU.")⟩,
  ⟨name "ISI.EDU.", .IN, 172800, .NS (name "VENERA.ISI.EDU.")⟩]

/-- 6.1: the glue of the EDU zone for the name servers of ISI.EDU. -/
def isiGlue : List RR := [
  ⟨name "VAXA.ISI.EDU.", .IN, 172800, .A (ip 10 2 0 27)⟩,
  ⟨name "VAXA.ISI.EDU.", .IN, 172800, .A (ip 128 9 0 33)⟩,
  ⟨name "VENERA.ISI.EDU.", .IN, 172800, .A (ip 10 1 0 52)⟩,
  ⟨name "VENERA.ISI.EDU.", .IN, 172800, .A (ip 128 9 0 32)⟩,
  ⟨name "A.ISI.EDU.", .IN, 172800, .A (ip 26 3 0 103)⟩]

/-- 6.1: the EDU zone. -/
def eduZone : Zone where
  origin := name "EDU."
  CLASS := .IN
  RRs := [
    ⟨name "EDU.", .IN, 86400,
      .SOA (name "SRI-NIC.ARPA.") (name "HOSTMASTER.SRI-NIC.ARPA.") 870729 1800 300 604800 86400⟩,
    ⟨name "EDU.", .IN, 86400, .NS (name "SRI-NIC.ARPA.")⟩,
    ⟨name "EDU.", .IN, 86400, .NS (name "C.ISI.EDU.")⟩,
    ⟨name "UCI.EDU.", .IN, 172800, .NS (name "ICS.UCI.EDU.")⟩,
    ⟨name "UCI.EDU.", .IN, 172800, .NS (name "ROME.UCI.EDU.")⟩,
    ⟨name "ICS.UCI.EDU.", .IN, 172800, .A (ip 192 5 19 1)⟩,
    ⟨name "ROME.UCI.EDU.", .IN, 172800, .A (ip 192 5 19 31)⟩] ++ isiNS ++ isiGlue ++ [
    ⟨name "UDEL.EDU.", .IN, 172800, .NS (name "LOUIE.UDEL.EDU.")⟩,
    ⟨name "UDEL.EDU.", .IN, 172800, .NS (name "UMN-REI-UC.ARPA.")⟩,
    ⟨name "LOUIE.UDEL.EDU.", .IN, 172800, .A (ip 10 0 0 96)⟩,
    ⟨name "LOUIE.UDEL.EDU.", .IN, 172800, .A (ip 192 5 39 3)⟩,
    ⟨name "YALE.EDU.", .IN, 172800, .NS (name "YALE.ARPA.")⟩,
    ⟨name "YALE.EDU.", .IN, 172800, .NS (name "YALE-BULLDOG.ARPA.")⟩,
    ⟨name "MIT.EDU.", .IN, 43200, .NS (name "XX.LCS.MIT.EDU.")⟩,
    ⟨name "MIT.EDU.", .IN, 43200, .NS (name "ACHILLES.MIT.EDU.")⟩,
    ⟨name "XX.LCS.MIT.EDU.", .IN, 43200, .A (ip 10 0 0 44)⟩,
    ⟨name "ACHILLES.MIT.EDU.", .IN, 43200, .A (ip 18 72 0 8)⟩]

/--
6: a zone for ISI.EDU, which the text does not write out. The address of C.ISI.EDU is from 6.2.7. The SOA record and
the address of poneria.ISI.EDU are ours.
-/
def isiZone : Zone where
  origin := name "ISI.EDU."
  CLASS := .IN
  RRs := [⟨name "ISI.EDU.", .IN, 86400,
      .SOA (name "VAXA.ISI.EDU.") (name "HOSTMASTER.ISI.EDU.") 1 1800 300 604800 86400⟩] ++ isiNS ++ isiGlue ++ [
    ⟨name "C.ISI.EDU.", .IN, 86400, .A (ip 10 0 0 52)⟩,
    ⟨name "poneria.ISI.EDU.", .IN, 86400, .A (ip 128 9 0 1)⟩]

/-- 6.1: the zones that C.ISI.EDU holds. The text also names MIL, but its response in 6.2.6 is one without MIL. -/
def c : List Zone := [rootZone, eduZone]

/-- 6: the zones that A.ISI.EDU holds, without MIL, which the text does not write out. -/
def a : List Zone := [rootZone, isiZone]

/-- 6.2: the response of a name server that holds the zones to a query without RD. -/
def respond (zones : List Zone) (QNAME : Name) (QTYPE : TYPE) : Message :=
  NameServer.algorithm zones (query QNAME QTYPE 0)

/-- 6.2: a response as the text prints it: the query with RESPONSE, AA and RCODE set, and with the records. -/
def printed (QNAME : Name) (QTYPE : TYPE) (AA : Bool) (RCODE : RCODE)
    (Answer Authority Additional : List RR) : Message :=
  { query QNAME QTYPE 0 with
    Header := { (query QNAME QTYPE 0).Header with QR := true, AA, RCODE }, Answer, Authority, Additional }

/-- 6.2.1: the addresses of SRI-NIC.ARPA, from C.ISI.EDU. -/
theorem sriNic_A : respond c (name "SRI-NIC.ARPA.") .A =
    printed (name "SRI-NIC.ARPA.") .A true .NoError
      [⟨name "SRI-NIC.ARPA.", .IN, 86400, .A (ip 26 0 0 73)⟩, ⟨name "SRI-NIC.ARPA.", .IN, 86400, .A (ip 10 0 0 51)⟩]
      [] [] := by
  decide +kernel

/--
6.2.4: SRI-NIC.ARPA has no NS records. The authority section is empty in the text, and has the SOA record here, as
RFC 2308, 3, requires.
-/
theorem sriNic_NS : respond c (name "SRI-NIC.ARPA.") .NS =
    printed (name "SRI-NIC.ARPA.") .NS true .NoError [] [rootSOA] [] := by
  decide +kernel

/-- 6.2.5: the mistyped name SIR-NIC.ARPA does not exist. -/
theorem sirNic_A : respond c (name "SIR-NIC.ARPA.") .A =
    printed (name "SIR-NIC.ARPA.") .A true .NameError [] [rootSOA] [] := by
  decide +kernel

/-- 6.2.6, 6.2.7: the hosts and addresses in an additional section, each once and without the TTL. -/
def addressesIn (response : Message) : List (Name × Option Address) :=
  (response.Additional.map fun rr => (rr.NAME, rr.address?)).eraseDups

/-- 6.2.6: C.ISI.EDU refers a query for BRL.MIL to the name servers of MIL. -/
theorem brlMil_A :
    let response := respond c (name "BRL.MIL.") .A
    { response with Additional := [] } = printed (name "BRL.MIL.") .A false .NoError []
      [⟨name "MIL.", .IN, 86400, .NS (name "SRI-NIC.ARPA.")⟩, ⟨name "MIL.", .IN, 86400, .NS (name "A.ISI.EDU.")⟩]
      [] ∧
    (addressesIn response).Perm
      [(name "A.ISI.EDU.", some (.IPv4 (ip 26 3 0 103))),
       (name "SRI-NIC.ARPA.", some (.IPv4 (ip 26 0 0 73))), (name "SRI-NIC.ARPA.", some (.IPv4 (ip 10 0 0 51)))] := by
  decide +kernel

/-- 6.2.7, 6.2.8: the alias USC-ISIC.ARPA. -/
def uscIsic : RR := ⟨name "USC-ISIC.ARPA.", .IN, 86400, .CNAME (name "C.ISI.EDU.")⟩

/-- 6.2.7: A.ISI.EDU has the zones of the alias and of the canonical name, and gives a complete reply. -/
theorem uscIsic_A_complete : respond a (name "USC-ISIC.ARPA.") .A =
    printed (name "USC-ISIC.ARPA.") .A true .NoError
      [uscIsic, ⟨name "C.ISI.EDU.", .IN, 86400, .A (ip 10 0 0 52)⟩] [] [] := by
  decide +kernel

/-- 6.2.7: C.ISI.EDU gives the alias with authority, and a referral to the name servers of ISI.EDU. -/
theorem uscIsic_A_referral :
    let response := respond c (name "USC-ISIC.ARPA.") .A
    { response with Additional := [] } = printed (name "USC-ISIC.ARPA.") .A true .NoError [uscIsic] isiNS [] ∧
    (addressesIn response).Perm (isiGlue.map fun rr => (rr.NAME, rr.address?)) := by
  decide +kernel

/-- 6.2.8: for the QTYPE CNAME, the record itself is the answer, from either name server. -/
theorem uscIsic_CNAME : ∀ zones ∈ [a, c], respond zones (name "USC-ISIC.ARPA.") .CNAME =
    printed (name "USC-ISIC.ARPA.") .CNAME true .NoError [uscIsic] [] [] := by
  decide +kernel

/-- 6.3: the safety belt of the resolver, which is SRI-NIC.ARPA and A.ISI.EDU. -/
def SBELT : List Address := [.IPv4 (ip 26 0 0 73), .IPv4 (ip 10 0 0 51), .IPv4 (ip 26 3 0 103)]

/-- 6.3.1: with an empty cache, the resolver copies SBELT into SLIST, with the match count -1. -/
theorem slist_first :
    let SLIST := bestServers SBELT {} (name "ISI.EDU.")
    SLIST.count = -1 ∧ SLIST.entries = SBELT.map .address := by
  decide +kernel

/-- 6.3.1: the reply from SRI-NIC.ARPA, for the type A in place of MX. -/
def isiReferral : Message := printed (name "ISI.EDU.") .A false .NoError [] isiNS isiGlue

/-- 6.3.1: the reply is a closer delegation than SBELT, and the resolver caches all of it. -/
theorem isiReferral_analyze :
    analyze (name "ISI.EDU.") .A (-1) (query (name "ISI.EDU.") .A 0) isiReferral = .delegation (isiNS ++ isiGlue) := by
  rfl

/--
6.3.1, 6.3.3: with the reply in the cache, SLIST has the name servers of ISI.EDU, for ISI.EDU itself and for
poneria.ISI.EDU. The match count is 3 in the text, which counts the label of the root, and 2 here.
-/
theorem slist_second : ∀ SNAME ∈ [name "ISI.EDU.", name "poneria.ISI.EDU."],
    let SLIST := bestServers SBELT { delegations := isiNS ++ isiGlue } SNAME
    SLIST.count = 2 ∧
      SLIST.entries = [ip 10 2 0 27, ip 128 9 0 33, ip 26 3 0 103, ip 10 1 0 52, ip 128 9 0 32].map
        fun address => .address (.IPv4 address) := by
  decide +kernel

/-- 6.3: the name servers SRI-NIC.ARPA and A.ISI.EDU. Those at the other addresses do not respond. -/
def send (address : Address) (query : Message) : Option Message :=
  if address = .IPv4 (ip 26 0 0 73) ∨ address = .IPv4 (ip 10 0 0 51) then some (NameServer.algorithm c query)
  else if address = .IPv4 (ip 26 3 0 103) then some (NameServer.algorithm a query)
  else none

/--
6.3.3: the resolver finds the address of poneria.ISI.EDU from an empty cache, by way of the referral of 6.3.1, for
three ways of choosing among the servers.
-/
theorem poneria_A : ∀ choice ∈ [fun _ => 0, fun _ => 2, fun n => n],
    Resolver.algorithm SBELT send 12 (fun _ => 0) choice (name "poneria.ISI.EDU.") .A =
      some [⟨name "poneria.ISI.EDU.", .IN, 86400, .A (ip 128 9 0 1)⟩] := by
  decide +kernel

/-- 4.3.3: the example of a mail gateway, in the zone COM. AAAA records stand for the MX records. -/
def comZone : Zone where
  origin := name "COM."
  CLASS := .IN
  RRs := [
    ⟨name "X.COM.", .IN, 0, .AAAA 1⟩,
    ⟨name "*.X.COM.", .IN, 0, .AAAA 2⟩,
    ⟨name "A.X.COM.", .IN, 0, .A (ip 1 2 3 4)⟩,
    ⟨name "A.X.COM.", .IN, 0, .AAAA 3⟩,
    ⟨name "*.A.X.COM.", .IN, 0, .AAAA 4⟩]

/--
4.3.3: which of the four records answers for a name, with that name as the owner. The wildcard at `*.X.COM` does not
apply below A.X.COM, which exists, and none applies to XX.COM.
-/
theorem mailGateway :
    (∀ row ∈ [(name "X.COM.", 1), (name "Z.X.COM.", 2), (name "Q.Z.X.COM.", 2), (name "A.X.COM.", 3),
        (name "B.A.X.COM.", 4)],
      (respond [comZone] row.1 .AAAA).Answer = [⟨row.1, .IN, 0, .AAAA row.2⟩]) ∧
    (respond [comZone] (name "XX.COM.") .AAAA).Answer = [] := by
  decide +kernel

end DNS.RFC.Rfc1034.Scenario
