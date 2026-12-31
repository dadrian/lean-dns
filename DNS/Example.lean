import DNS.Host

/-!
# A database and a network that meet the hypotheses

This file is ours. It shows that the hypotheses of `lookup_eq_addresses` do not contradict each other: a small
database is well formed, and a network with broken name servers serves it.

```
.        SOA                      a        SOA
.        NS    ns                 a        NS    ns.a
ns       A     1                  ns.a     A     3
ns       A     2                  ns.a     AAAA  4
a        NS    ns.a               www.a    A     5
ns.a     A     3    (glue)        *.a      CNAME www.a
```

- The glue for `ns.a` in the root zone leaves out one of its two addresses.
- `*.a` is an alias, so `x.a` has the address of `www.a`.
- A name server at `1` holds the root zone, and one at `3` holds the zone `a`. Nothing is at `2`. The name server
  at `4` holds only the root zone, and answers every query with a server failure.
-/
namespace DNS.Example
open RFC Rfc1034 Rfc4592

/-! ## Deciding the predicates of the documents -/

/-- The name of the server in an NS record. -/
def nsdname? : RR → Option Name
  | ⟨_, _, _, .NS host⟩ => some host
  | _ => none

theorem nsdname?_eq {ns : RR} {host : Name} (h : ns.RDATA = .NS host) : nsdname? ns = some host := by
  obtain ⟨_, _, _, data⟩ := ns
  simp only at h
  subst h
  rfl

theorem isAddressFor_iff (rr ns : RR) : IsAddressFor rr ns ↔
    (rr.TYPE = .A ∨ rr.TYPE = .AAAA) ∧ (nsdname? ns).any (fun host => decide (rr.NAME ≈ host)) = true := by
  obtain ⟨_, _, _, data⟩ := ns
  cases data <;> simp [IsAddressFor, nsdname?]

instance (rr ns : RR) : Decidable (IsAddressFor rr ns) := decidable_of_iff _ (isAddressFor_iff rr ns).symm

theorem type_of_cname {rr : RR} {target : Name} (h : rr.RDATA = .CNAME target) : rr.TYPE = .CNAME := by
  simp [RR.TYPE, h, RDATA.TYPE]

theorem exists_congr {zone : Zone} {x y : Name} (h : x ≈ y) (e : Zone.Exists zone x) : Zone.Exists zone y := by
  unfold Zone.Exists IsSubdomain at *
  rw [← (h : Rfc4343.foldName x = Rfc4343.foldName y)]
  exact e

/-! ## The zones -/

def label (octet : UInt8) : Label := ⟨[octet], by simp, by simp⟩

def a : Name := ⟨[label 0x61], by decide⟩
def ns : Name := ⟨[label 0x6E], by decide⟩
def nsA : Name := ⟨[label 0x6E, label 0x61], by decide⟩
def wwwA : Name := ⟨[label 0x77, label 0x61], by decide⟩
def starA : Name := ⟨[asterisk, label 0x61], by decide⟩
def xA : Name := ⟨[label 0x78, label 0x61], by decide⟩

def soa (name : Name) : RR := ⟨name, .IN, 0, .SOA name name 0 0 0 0 0⟩
def nsRR : RR := ⟨a, .IN, 0, .NS nsA⟩
def glueRR : RR := ⟨nsA, .IN, 0, .A 3⟩
def wwwRR : RR := ⟨wwwA, .IN, 0, .A 5⟩
def wildRR : RR := ⟨starA, .IN, 0, .CNAME wwwA⟩

def rootZone : Zone := ⟨Name.root, .IN,
  [soa Name.root, ⟨Name.root, .IN, 0, .NS ns⟩, ⟨ns, .IN, 0, .A 1⟩, ⟨ns, .IN, 0, .A 2⟩, nsRR, glueRR]⟩

def aZone : Zone := ⟨a, .IN, [soa a, nsRR, glueRR, ⟨nsA, .IN, 0, .AAAA 4⟩, wwwRR, wildRR]⟩

def db : Database := ⟨[rootZone, aZone]⟩

theorem root_mem : rootZone ∈ db.zones := by simp [db]
theorem a_mem : aZone ∈ db.zones := by simp [db]

theorem zones_cases {zone : Zone} (h : zone ∈ db.zones) : zone = rootZone ∨ zone = aZone := by
  simpa [db] using h

theorem reaches_mem {name : Name} {zone : Zone} (h : db.Reaches name zone) : zone ∈ db.zones := by
  cases h <;> assumption

theorem reaches_root (name : Name) : db.Reaches name rootZone := .root root_mem (by decide)

theorem reaches_a {name : Name} (h : IsSubdomain name a) : db.Reaches name aZone :=
  .cut (reaches_root name) (by decide : Zone.IsCut rootZone a) h a_mem (by decide)

/-- The only cut of the root zone is at `a`. -/
theorem cut_root {cut : Name} (h : Zone.IsCut rootZone cut) : a ≈ cut := by
  obtain ⟨_, ne, rr, mem, type, name⟩ := h
  have all : ∀ rr ∈ rootZone.RRs, rr.TYPE = .NS → rr.NAME ≈ rootZone.origin ∨ rr.NAME ≈ a := by decide
  rcases all rr mem type with top | at_a
  · exact absurd (Setoid.trans (Setoid.symm name) top) ne
  · exact Setoid.trans (Setoid.symm at_a) name

/-- The zone `a` has no cut. -/
theorem cut_a {cut : Name} : ¬ Zone.IsCut aZone cut := by
  rintro ⟨_, ne, rr, mem, type, name⟩
  have all : ∀ rr ∈ aZone.RRs, rr.TYPE = .NS → rr.NAME ≈ aZone.origin := by decide
  exact ne (Setoid.trans (Setoid.symm name) (all rr mem type))

/-- The only alias is through the wildcard, to `www.a`. -/
theorem alias_elim {name target : Name} (h : db.IsAlias name target) :
    target = wwwA ∧ Zone.IsAuthoritativeFor aZone name ∧ (starA ≈ name ∨ ¬ Zone.Exists aZone name) := by
  obtain ⟨zone, rr, authority, gives, data⟩ := h
  have only : ∀ zone ∈ db.zones, ∀ rr ∈ zone.RRs, rr.TYPE = .CNAME → zone = aZone ∧ rr = wildRR := by decide
  have plain : ∀ zone ∈ db.zones, ∀ rr ∈ zone.RRs, Rfc6672.DNAME? rr = none := by decide
  have gives : Zone.Holds zone name rr := gives.resolve_right fun ⟨_, dname, mem, synthesized⟩ => by
    simp [Rfc6672.synthesized, Rfc6672.redirected, plain zone (reaches_mem authority.1) dname mem] at synthesized
  obtain ⟨rfl, rfl⟩ := only zone (reaches_mem authority.1) rr gives.1 (type_of_cname data)
  refine ⟨?_, authority.2, gives.2.imp id (·.1)⟩
  simp only [wildRR] at data
  cases data
  rfl

theorem not_alias {name : Name} (wild : ¬ starA ≈ name)
    (other : Zone.Exists aZone name ∨ ¬ Zone.IsAuthoritativeFor aZone name) :
    ¬ ∃ target, db.IsAlias name target := by
  rintro ⟨target, h⟩
  obtain ⟨_, authority, at_wild | missing⟩ := alias_elim h
  · exact wild at_wild
  · exact other.elim missing (· authority)

theorem nsA_address : db.HasAddress nsA (.IPv4 3) :=
  .address (zone := aZone) (rr := glueRR) ⟨reaches_a (by decide), by decide⟩ (.inl ⟨by decide, .inl (by decide)⟩) rfl
    (not_alias (by decide) (.inl (by decide)))

/-- The wildcard gives `x.a`, which does not exist, the address of `www.a`. -/
theorem xA_address : db.HasAddress xA (.IPv4 5) := by
  refine .alias (target := wwwA) ⟨aZone, wildRR, ⟨reaches_a (by decide), by decide⟩,
    .inl ⟨by decide, .inr ⟨by decide, a, ⟨by decide, by decide, ?_⟩, by decide⟩⟩, rfl⟩
    (.address (zone := aZone) (rr := wwwRR) ⟨reaches_a (by decide), by decide⟩ (.inl ⟨by decide, .inl (by decide)⟩) rfl
      (not_alias (by decide) (.inl (by decide))))
  intro other above present
  have above : Rfc4343.foldName other <:+ Rfc4343.foldLabel (label 0x78) :: Rfc4343.foldName a := above
  rcases List.suffix_cons_iff.1 above with same | below
  · have : xA ≈ other := same.symm
    exact absurd (exists_congr (Setoid.symm this) present) (by decide)
  · exact below

/-! ## The database is well formed -/

theorem zone_root : Zone.WellFormed rootZone where
  CLASS := by decide
  NS := by decide
  SOA := ⟨soa Name.root, by decide, by decide⟩
  parts := by decide
  glue := by
    have all : ∀ ns ∈ rootZone.RRs, Zone.IsCut rootZone ns.NAME → ∃ rr ∈ rootZone.RRs, IsAddressFor rr ns := by
      decide
    exact fun ns mem cut _ _ _ => all ns mem cut

theorem zone_a : Zone.WellFormed aZone where
  CLASS := by decide
  NS := by decide
  SOA := ⟨soa a, by decide, by decide⟩
  parts := by decide
  glue := fun _ _ cut => absurd cut cut_a

theorem wellFormed : db.WellFormed where
  internet := by decide
  root := ⟨rootZone, root_mem, by decide⟩
  unique := by decide
  zone := by
    intro zone mem
    rcases zones_cases mem with rfl | rfl
    · exact zone_root
    · exact zone_a
  cname := by
    unfold CNAMEIsAlone
    decide
  below := by
    unfold Rfc6672.NothingBelow
    decide
  dname := by
    unfold Rfc6672.DNAMEIsSingle
    decide
  server := by
    intro zone mem ns ns_mem host data
    have all : ∀ zone ∈ db.zones, ∀ ns ∈ zone.RRs, (nsdname? ns).all fun host =>
        decide (¬ starA ≈ host ∧ (Zone.Exists aZone host ∨ ¬ Zone.IsAuthoritativeFor aZone host)) := by decide
    have := all zone mem ns ns_mem
    rw [nsdname?_eq data] at this
    simp only [Option.all_some, decide_eq_true_eq] at this
    exact not_alias this.1 this.2
  wildcard := by decide
  delegation := by
    intro parent mem cut is_cut
    rcases zones_cases mem with rfl | rfl
    · exact ⟨aZone, a_mem, cut_root is_cut⟩
    · exact absurd is_cut cut_a
  delegated := by
    intro zone mem
    rcases zones_cases mem with rfl | rfl
    · exact reaches_root _
    · exact reaches_a (by decide)
  glue := by
    intro zone mem rr rr_mem address is_address outside
    have all : ∀ zone ∈ db.zones, ∀ rr ∈ zone.RRs, rr.address?.isSome →
        ¬ Zone.IsAuthoritativeFor zone rr.NAME → rr = glueRR := by decide
    obtain rfl := all zone mem rr rr_mem (by simp [is_address]) outside
    cases is_address
    exact nsA_address
  noLoop := by
    intro x y chain
    have target : y = wwwA ∧ ∃ t, db.IsAlias x t := by
      induction chain with
      | single h => exact ⟨(alias_elim h).1, _, h⟩
      | tail _ h ih => exact ⟨(alias_elim h).1, ih.2⟩
    intro same
    obtain ⟨rfl, t, alias⟩ := target
    obtain ⟨_, _, at_wild | missing⟩ := alias_elim alias
    · exact absurd (Setoid.trans at_wild same) (by decide)
    · exact missing (exists_congr (Setoid.symm same) (by decide))

/-! ## The network serves it -/

def net : Network where
  server address :=
    if address = .IPv4 1 then some [rootZone]
    else if address = .IPv4 3 then some [aZone]
    else if address = .IPv6 4 then some [rootZone]
    else none
  fault _ address _ := if address = .IPv6 4 then some (.failure .ServerFailure) else none
  SBELT := [.IPv4 2, .IPv4 1]
  payload := 1232

/-- Nothing is at the first address of `SBELT`. -/
example (query : Message) : net.send (.IPv4 2) query = none := rfl

/-- The name server at the address that the glue leaves out fails. -/
example (query : Message) :
    net.send (.IPv6 4) query = some (Rfc1035.Failure.ServerFailure.response query) := rfl

theorem reachable_root : net.Reachable db rootZone :=
  .root (a := .IPv4 1) root_mem (by decide) (by decide) ⟨⟨_, rfl, by simp⟩, fun _ _ => rfl⟩

theorem reachable_a : net.Reachable db aZone :=
  .delegated (ns := nsRR) (host := nsA) (a := .IPv4 3) reachable_root a_mem (by decide) (by decide) (by decide) rfl
    ⟨nsA_address, by decide⟩ ⟨⟨_, rfl, by simp⟩, fun _ _ => rfl⟩ fun none => absurd (by decide) none

theorem serves : net.Serves db where
  only := by
    rintro address zone ⟨zones, held, mem⟩
    simp only [net] at held
    repeat' split at held
    all_goals first | cases held | skip
    all_goals simp_all [db]
  reachable := by
    intro zone mem
    rcases zones_cases mem with rfl | rfl
    · exact reachable_root
    · exact reachable_a

/-! ## The two algorithms on this example -/

open Resolver in
/-- The name server for `a` follows the alias at the wildcard, and answers for `x.a` with the address of `www.a`. -/
example : (NameServer.algorithm [aZone] (query xA .A 0)).Answer = [{ wildRR with NAME := xA }, wwwRR] := by
  decide +kernel

open Resolver in
/-- The name server for the root refers a query for `x.a` to the name server of `a`, with the glue that it has. -/
example :
    let response := NameServer.algorithm [rootZone] (query xA .A 0)
    response.Header.AA = false ∧ response.Answer = [] ∧ response.Authority = [nsRR] ∧
      response.Additional = [glueRR] := by
  decide +kernel

open Resolver in
/--
The name server for `a` says with authority that `www.a` has no AAAA record, and that `y.www.a` does not exist.
Each response has the SOA record of the zone in its authority section (RFC 2308, 3).
-/
example :
    let nodata := NameServer.algorithm [aZone] (query wwwA .AAAA 0)
    let missing := NameServer.algorithm [aZone] (query ⟨[label 0x79, label 0x77, label 0x61], by decide⟩ .A 0)
    nodata.Header.AA = true ∧ nodata.Header.RCODE = .NoError ∧ nodata.Answer = [] ∧
      nodata.Authority = [soa a] ∧
      missing.Header.AA = true ∧ missing.Header.RCODE = .NameError ∧ missing.Authority = [soa a] := by
  decide +kernel

/-- A zone in which `www.a` is an alias for `x.a`, which does not exist. -/
def danglingZone : Zone := ⟨a, .IN, [soa a, ⟨wwwA, .IN, 0, .CNAME xA⟩]⟩

open Resolver in
/--
For an alias to a name that does not exist, the name server answers with the CNAME record and a name error, which is
that of the last name (RFC 6604, 3), and with the SOA record of the zone.
-/
example :
    let response := NameServer.algorithm [danglingZone] (query wwwA .A 0)
    response.Header.AA = true ∧ response.Header.RCODE = .NameError ∧
      response.Answer = [⟨wwwA, .IN, 0, .CNAME xA⟩] ∧ response.Authority = [soa a] := by
  decide +kernel

/-- A zone in which `www.a` and `x.a` are aliases for each other. -/
def loopZone : Zone := ⟨a, .IN, [soa a, ⟨wwwA, .IN, 0, .CNAME xA⟩, ⟨xA, .IN, 0, .CNAME wwwA⟩]⟩

open Resolver in
/--
For a loop of aliases, the name server answers with each CNAME record of the loop once (RFC 2181, 5.5), and without
an error: it stops where the loop comes back to the name of the question.
-/
example :
    let response := NameServer.algorithm [loopZone] (query wwwA .A 0)
    response.Header.AA = true ∧ response.Header.RCODE = .NoError ∧
      response.Answer = [⟨wwwA, .IN, 0, .CNAME xA⟩, ⟨xA, .IN, 0, .CNAME wwwA⟩] ∧ response.Authority = [] := by
  decide +kernel

/--
A resolver that always takes the first thing it can do finds the address of `x.a`, with a limit of 8 on its work.
It asks the address `2`, where nothing is, then the root name server at `1`, and then the name server of `a` at
`3`, twice: for `x.a`, which is an alias, and for `www.a`, since it trusts only the CNAME record of the first
response (RFC 2181, 5.4.1). The root name server is asked for the A records of `a` and no more (RFC 9156). For the
AAAA records the name server of `a` is asked four times, since each of the two names is asked for with the type A
first. A limit of 7 is too small.

This is one run for one host, and not a proof of the top-level statement.
-/
example : lookup net 8 (fun _ => 0) (fun _ => 0) xA = some [.IPv4 5] ∧ lookup net 7 (fun _ => 0) (fun _ => 0) xA = none := by
  decide +kernel

/-! ## Name servers that need each other

```
.        NS    ns                 a        NS    ns.a           b        NS    ns.b
ns       A     1                  a        NS    ms.b           b        NS    ms.a
a        NS    ns.a               ns.a     A     3              ns.b     A     4
ns.a     A     3    (glue)        ms.a     A     7              ms.b     A     8
a        NS    ms.b               www.a    A     5
b        NS    ns.b
ns.b     A     4    (glue)
b        NS    ms.a
```

The root zone has no address for `ms.b`, which is in `b`, nor for `ms.a`, which is in `a`. A resolver that looks
for the address of `ms.b` comes to the name servers of `b`, where it may look for the address of `ms.a`, which
brings it back to the name servers of `a`. Each of the two zones also has a name server that works and has glue.

The hypotheses of the top-level statement are not proved of this database. The runs below show what the counter
of RFC 1035, 7.1, does.
-/

def b : Name := ⟨[label 0x62], by decide⟩
def nsB : Name := ⟨[label 0x6E, label 0x62], by decide⟩
def msA : Name := ⟨[label 0x6D, label 0x61], by decide⟩
def msB : Name := ⟨[label 0x6D, label 0x62], by decide⟩

def circleRoot : Zone := ⟨Name.root, .IN,
  [soa Name.root, ⟨Name.root, .IN, 0, .NS ns⟩, ⟨ns, .IN, 0, .A 1⟩,
   nsRR, glueRR, ⟨a, .IN, 0, .NS msB⟩,
   ⟨b, .IN, 0, .NS nsB⟩, ⟨nsB, .IN, 0, .A 4⟩, ⟨b, .IN, 0, .NS msA⟩]⟩

def circleA : Zone := ⟨a, .IN, [soa a, nsRR, ⟨a, .IN, 0, .NS msB⟩, glueRR, ⟨msA, .IN, 0, .A 7⟩, wwwRR]⟩

def circleB : Zone := ⟨b, .IN,
  [soa b, ⟨b, .IN, 0, .NS nsB⟩, ⟨b, .IN, 0, .NS msA⟩, ⟨nsB, .IN, 0, .A 4⟩, ⟨msB, .IN, 0, .A 8⟩]⟩

/-- Name servers at `1`, `3` and `4` hold the three zones. Nothing is at `7` and `8`. -/
def circle : Network where
  server address :=
    if address = .IPv4 1 then some [circleRoot]
    else if address = .IPv4 3 then some [circleA]
    else if address = .IPv4 4 then some [circleB]
    else none
  fault _ _ _ := none
  SBELT := [.IPv4 1]
  payload := 1232

/--
A resolver that always takes the second thing it can do, which here is always to look for the address of the name
server that has none, still finds the address of `www.a`. Each request for an address starts with a lower counter
than the one that started it, so the requests on the circle run out and fail, and each request that started one
goes on with the name server that it has an address for. So does a resolver that takes the things in turn.
-/
example :
    lookup circle 12 (fun _ => 0) (fun _ => 1) wwwA = some [.IPv4 5] ∧ lookup circle 12 (fun _ => 0) (fun n => n) wwwA = some [.IPv4 5] := by
  decide +kernel

end DNS.Example
