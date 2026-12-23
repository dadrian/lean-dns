import DNS.RFC.Rfc1034.Algorithms
import DNS.RFC.Rfc9471
import DNS.Text

/-!
# RFC 9471: its examples

This file is part of the module of RFC 9471, and its clauses are in the same table. It has the delegations of section 2
with the referral responses that the text gives for them, as theorems on the name server's algorithm (RFC 1034, 4.3.2).
-/
namespace DNS.RFC.Rfc9471.Examples
open Rfc1034

/-- 2.1: an NS record of the examples. -/
def ns (zone host : Name) : RR := ⟨zone, .IN, 86400, .NS host⟩

/-- 2.1: 192.0.2.1 as the address of a name server. -/
def v4 (host : Name) (last : BitVec 8) : RR := ⟨host, .IN, 86400, .A (0xC00002#24 ++ last)⟩

/-- 2.1: 2001:db8::2:2 as the address of a name server. -/
def v6 (host : Name) (last : BitVec 16) : RR := ⟨host, .IN, 86400, .AAAA (0x20010db80000000000000000#96 ++ 2#16 ++ last)⟩

/-- 2.1, 2.2, 2.3: the delegating zone `test.`, with the records of an example. The SOA and NS records are ours. -/
def test (records : List RR) : Zone where
  origin := name "test."
  CLASS := .IN
  RRs := [⟨name "test.", .IN, 86400, .SOA (name "ns.test.") (name "hostmaster.test.") 1 2 3 4 5⟩,
    ns (name "test.") (name "ns.test.")] ++ records

/-- 2.1: the glue of the first example. -/
def fooGlue : List RR := [v4 (name "ns1.foo.test.") 1, v6 (name "ns2.foo.test.") 2]

/-- 2.1: the delegation of `foo.test.` to in-domain name servers. -/
def inDomain : List RR := [
  ns (name "foo.test.") (name "ns1.foo.test."), ns (name "foo.test.") (name "ns2.foo.test.")]

/-- 2.2: the glue of `bar.test.` -/
def barGlue : List RR := [v4 (name "ns1.bar.test.") 1, v6 (name "ns2.bar.test.") 2]

/-- 2.2: the delegation of `foo.test.` to name servers in the sibling domain `bar.test.` -/
def sibling : List RR := [
  ns (name "foo.test.") (name "ns1.bar.test."), ns (name "foo.test.") (name "ns2.bar.test.")]

/-- 2.2: the zone of the second example. -/
def siblingZone : Zone :=
  test ([ns (name "bar.test.") (name "ns1.bar.test."), ns (name "bar.test.") (name "ns2.bar.test.")] ++
    barGlue ++ sibling)

/-- 2.3: the delegation of `bar.test.` to name servers in `foo.test.` -/
def cyclic : List RR := [
  ns (name "bar.test.") (name "ns1.foo.test."), ns (name "bar.test.") (name "ns2.foo.test.")]

/-- 2.3: the glue for the name servers of `bar.test.` -/
def cyclicGlue : List RR := [v4 (name "ns1.foo.test.") 3, v6 (name "ns2.foo.test.") 4]

/-- 2.3: the zone of the third example, in which each of two delegations needs a name server under the other. -/
def cyclicZone : Zone := test (cyclic ++ barGlue ++ sibling ++ cyclicGlue)

/-- 2.1, 2.2, 2.3: the response of a name server for a zone to a query for the A records of a name. -/
def respond (zone : Zone) (QNAME : Name) : Message := NameServer.algorithm [zone] (Resolver.query QNAME .A 0)

/-- 2.1, 2.2, 2.3: the referral with the two sections that the text shows. -/
def referral (QNAME : Name) (Authority Additional : List RR) : Message :=
  { Resolver.query QNAME .A 0 with
    Header := { (Resolver.query QNAME .A 0).Header with QR := true }, Authority, Additional }

/-- 2.1: the referral for `foo.test.` with glue for its in-domain name servers. -/
theorem inDomain_referral :
    (∀ host ∈ [name "ns1.foo.test.", name "ns2.foo.test."], IsInDomain host (name "foo.test.")) ∧
    respond (test (inDomain ++ fooGlue)) (name "www.foo.test.") =
      referral (name "www.foo.test.") inDomain fooGlue := by
  decide +kernel

/-- 2.2: the referral for `foo.test.` with glue for its name servers in a sibling domain. -/
theorem sibling_referral :
    (∀ host ∈ [name "ns1.bar.test.", name "ns2.bar.test."], IsSibling siblingZone host (name "foo.test.")) ∧
    respond siblingZone (name "www.foo.test.") = referral (name "www.foo.test.") sibling barGlue := by
  decide +kernel

/-- 2.3: the referral for `bar.test.` with glue for its name servers in a sibling domain that needs `bar.test.` -/
theorem cyclic_referral :
    (∀ host ∈ [name "ns1.foo.test.", name "ns2.foo.test."], IsSibling cyclicZone host (name "bar.test.")) ∧
    (∀ host ∈ [name "ns1.bar.test.", name "ns2.bar.test."], IsSibling cyclicZone host (name "foo.test.")) ∧
    respond cyclicZone (name "www.bar.test.") = referral (name "www.bar.test.") cyclic cyclicGlue := by
  decide +kernel

/-- 2.4: the referral of 2.1 without its glue, and with the TC bit as given. -/
def missing (TC : Bool) : Message :=
  let sent := referral (name "www.foo.test.") inDomain []
  { sent with Header := { sent.Header with TC } }

/--
2.4, 3.1: a referral that lacks the glue for in-domain name servers must have the TC bit set. By RFC 2181, 9, alone, the
bit would have to be clear, since that text takes the additional section for extra information.
-/
theorem missing_glue :
    let whole := referral (name "www.foo.test.") inDomain fooGlue
    (∀ TC, IsCutTo whole (missing TC) ↔ TC = true) ∧ ∀ TC, Rfc2181.IsCutTo whole (missing TC) ↔ TC = false := by
  intro whole
  have part (TC) : Rfc2181.IsPartOf (missing TC) whole :=
    ⟨rfl, rfl, List.prefix_refl _, List.prefix_refl _, List.nil_sublist _, by simp [missing, whole, referral],
      fun _ mem => absurd mem List.not_mem_nil⟩
  have lacks (TC) : LacksGlue whole (missing TC) (name "ns1.foo.test.") (name "foo.test.") :=
    ⟨⟨ns (name "foo.test.") (name "ns1.foo.test."), .head _, rfl, rfl⟩, v4 (name "ns1.foo.test.") 1, .head _,
      Setoid.refl _, rfl, List.not_mem_nil⟩
  refine ⟨fun TC => ⟨fun h => h.inDomain _ _ (by decide +kernel) (lacks TC), ?_⟩, fun TC => ⟨fun h => ?_, ?_⟩⟩
  · rintro rfl
    exact ⟨part _, fun _ => rfl, fun _ _ _ _ => rfl, fun _ => .inr ⟨_, _, lacks _⟩⟩
  · cases TC with
    | false => rfl
    | true => exact absurd ⟨rfl, rfl⟩ (h.TC.1 rfl)
  · rintro rfl
    exact ⟨part _, by simp [missing, whole, referral]⟩

end DNS.RFC.Rfc9471.Examples
