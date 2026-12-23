import DNS.Lookup.NameServer
import DNS.Text

/-!
# RFC 4592: its examples

This file is part of the module of RFC 4592, and its clauses are in the same table. It has the example zones of 2.2.1
and 4.1, with what the text says of them, as theorems on the definitions of `DNS/RFC/Rfc4592.lean` and on the name
server's algorithm (RFC 1034, 4.3.2).

The zones have records of types that are outside the scope. A stands for TXT and for SRV, and AAAA for MX. A query for
the type A at a name without A records becomes one for NS, which that name does not have either.
-/
namespace DNS.RFC.Rfc4592.Examples
open Rfc1034 NameServer

/-- 2.2.1: the zone `example.` -/
def zone : Zone where
  origin := name "example."
  CLASS := .IN
  RRs := [
    ⟨name "example.", .IN, 3600, .SOA (name "ns.example.com.") (name "hostmaster.example.") 1 2 3 4 5⟩,
    ⟨name "example.", .IN, 3600, .NS (name "ns.example.com.")⟩,
    ⟨name "example.", .IN, 3600, .NS (name "ns.example.net.")⟩,
    ⟨name "*.example.", .IN, 3600, .A 1⟩,
    ⟨name "*.example.", .IN, 3600, .AAAA 10⟩,
    ⟨name "sub.*.example.", .IN, 3600, .A 2⟩,
    ⟨name "host1.example.", .IN, 3600, .A 0xC0000201⟩,
    ⟨name "_ssh._tcp.host1.example.", .IN, 3600, .A 3⟩,
    ⟨name "_ssh._tcp.host2.example.", .IN, 3600, .A 4⟩,
    ⟨name "subdel.example.", .IN, 3600, .NS (name "ns.example.com.")⟩,
    ⟨name "subdel.example.", .IN, 3600, .NS (name "ns.example.net.")⟩]

/-- 2.2.1: the response of a name server that holds the zone. -/
def response (QNAME : Name) (QTYPE : TYPE) : Message :=
  algorithm [zone] (Resolver.query QNAME QTYPE 0)

/-- 2.2.1: the three responses that are synthesized from the wildcard. The second is "no error, but no data". -/
theorem synthesized :
    (response (name "host3.example.") .AAAA).Answer = [⟨name "host3.example.", .IN, 3600, .AAAA 10⟩] ∧
    ((response (name "host3.example.") .NS).Header.RCODE = .NoError ∧
      (response (name "host3.example.") .NS).Answer = []) ∧
    (response (name "foo.bar.example.") .A).Answer = [⟨name "foo.bar.example.", .IN, 3600, .A 1⟩] := by
  decide +kernel

/--
2.2.1: the five queries whose responses are not synthesized. The wildcard has records of each QTYPE, and no answer has
one. The first two names exist, two do not and have no source of synthesis, and one is below a zone cut.
-/
theorem notSynthesized :
    (∀ query ∈ [(name "host1.example.", TYPE.AAAA), (name "sub.*.example.", .AAAA)],
      (response query.1 query.2).Answer = [] ∧ (response query.1 query.2).Header.RCODE = .NoError) ∧
    (∀ query ∈ [(name "_telnet._tcp.host1.example.", TYPE.A), (name "ghost.*.example.", .AAAA)],
      (response query.1 query.2).Answer = [] ∧ (response query.1 query.2).Header.RCODE = .NameError) ∧
    (response (name "host.subdel.example.") .A).Answer = [] ∧
    (response (name "host.subdel.example.") .A).Header.AA = false ∧
    (response (name "host.subdel.example.") .A).Authority = zone.RRs.drop 9 := by
  decide +kernel

/-- 3.3.2: the QNAMEs of the chart, with the closest encloser and the source of synthesis, or `none` for "no source". -/
def chart : List (Name × Name × Option Name) := [
  (name "host3.example.", name "example.", some (name "*.example.")),
  (name "_telnet._tcp.host1.example.", name "_tcp.host1.example.", none),
  (name "_dns._udp.host2.example.", name "host2.example.", none),
  (name "_telnet._tcp.host3.example.", name "example.", some (name "*.example.")),
  (name "_chat._udp.host3.example.", name "example.", some (name "*.example.")),
  (name "foobar.*.example.", name "*.example.", none)]

/-- 3.3.2: the chart is right. "No source" is a source of synthesis that does not exist. -/
theorem chart_correct : ∀ row ∈ chart,
    Zone.IsClosestEncloser zone row.1 row.2.1 ∧
    ∀ source, Zone.IsSourceOfSynthesis zone row.1 source →
      match row.2.2 with
      | some expected => source ≈ expected ∧ Zone.Exists zone source
      | none => ¬ Zone.Exists zone source := by
  have found : ∀ row ∈ chart,
      ((ancestors row.1).find? fun name => Zone.Exists zone name) = some row.2.1 := by decide +kernel
  have sources : ∀ row ∈ chart,
      let source := Rfc4343.foldLabel asterisk :: Rfc4343.foldName row.2.1
      (∀ expected ∈ row.2.2, source = Rfc4343.foldName expected ∧ Zone.Exists zone expected) ∧
        (row.2.2 = none → ∀ rr ∈ zone.RRs, ¬ source <:+ Rfc4343.foldName rr.NAME) := by
    decide +kernel
  intro row mem
  have closest := isClosestEncloser_of_find (found row mem)
  refine ⟨closest, ?_⟩
  rintro source ⟨encloser, closest', fold⟩
  rw [equiv_iff.1 (Zone.IsClosestEncloser.unique closest' closest)] at fold
  obtain ⟨synthesis, noSource⟩ := sources row mem
  split
  case h_1 expected is =>
    obtain ⟨same, present⟩ := synthesis expected is
    have equiv : source ≈ expected := equiv_iff.2 (fold.trans same)
    exact ⟨equiv, (Zone.exists_congr equiv).2 present⟩
  case h_2 is =>
    rintro ⟨_, rr, rr_mem, below⟩
    exact noSource is rr rr_mem (fold ▸ below)

/-- 4.1: a zone whose origin is a wildcard domain name. -/
def wildcardZone : Zone where
  origin := name "*.example."
  CLASS := .IN
  RRs := [
    ⟨name "*.example.", .IN, 3600, .SOA (name "ns1.example.com.") (name "hostmaster.example.") 1 2 3 4 5⟩,
    ⟨name "*.example.", .IN, 3600, .NS (name "ns1.example.com.")⟩,
    ⟨name "*.example.", .IN, 3600, .NS (name "ns1.example.net.")⟩,
    ⟨name "www.*.example.", .IN, 3600, .A 1⟩]

/-- 4.1: a query for `www.*.example.` finds the record in that zone. -/
theorem wildcardZone_answers :
    (algorithm [wildcardZone] (Resolver.query (name "www.*.example.") .A 0)).Answer =
      [⟨name "www.*.example.", .IN, 3600, .A 1⟩] := by
  decide +kernel

end DNS.RFC.Rfc4592.Examples
