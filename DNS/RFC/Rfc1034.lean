import DNS.RFC.Rfc4343

/-!
# RFC 1034, Domain Names - Concepts and Facilities (November 1987)

The name space, the rule for CNAME records and the division into zones. The algorithms of the name server (4.3.2)
and of the resolver (5.3.3) are in `DNS/RFC/Rfc1034/Algorithms.lean`, since they need the definitions of RFC 4592.
-/
namespace DNS.RFC.Rfc1034

/--
3.1: the domain that `sub` identifies is a subdomain of the one that `name` identifies: `sub` ends with the labels of
`name`. A domain is a subdomain of itself, so this also says that the node `sub` is in the domain `name`.
-/
def IsSubdomain (sub name : Name) : Prop := Rfc4343.foldName name <:+ Rfc4343.foldName sub

instance (sub name : Name) : Decidable (IsSubdomain sub name) :=
  inferInstanceAs (Decidable (_ <:+ _))

/-- 3.1: the names of the nodes on the path from the node of the given labels to the root, the given one first. -/
def ancestorsOf : (labels : List Label) → (labels.map (·.octets.length + 1)).sum + 1 ≤ 255 → List Name
  | [], h => [⟨[], h⟩]
  | label :: rest, h => ⟨label :: rest, h⟩ :: ancestorsOf rest (by simp at h; omega)

/-- 3.1: the name and the names of the domains that it is in, from the name itself up to the root. -/
def ancestors (name : Name) : List Name := ancestorsOf name.labels name.length_le

/-- 3.6.2: if a CNAME record is present at a node, no other data is. -/
def CNAMEIsAlone (rrs : List RR) : Prop :=
  ∀ rr ∈ rrs, rr.TYPE = .CNAME → rrs.filter (·.NAME ≈ rr.NAME) = [rr]

/--
4.2: there is a cut in the name space just above the node `name`, at the bottom of the zone. The NS records at a node
of the zone other than its top show it (4.2.1).
-/
def Zone.IsCut (zone : Zone) (name : Name) : Prop :=
  IsSubdomain name zone.origin ∧ ¬ name ≈ zone.origin ∧ ∃ rr ∈ zone.RRs, rr.TYPE = .NS ∧ rr.NAME ≈ name

instance (zone : Zone) (name : Name) : Decidable (Zone.IsCut zone name) :=
  inferInstanceAs (Decidable (IsSubdomain name zone.origin ∧ ¬ name ≈ zone.origin ∧
    ∃ rr ∈ zone.RRs, rr.TYPE = .NS ∧ rr.NAME ≈ name))

/--
4.2: the zone is authoritative for `name`, which is in the connected region from the top node of the zone down to the
cuts. The name need not have records, or exist.
-/
def Zone.IsAuthoritativeFor (zone : Zone) (name : Name) : Prop :=
  IsSubdomain name zone.origin ∧ ¬ ∃ rr ∈ zone.RRs, Zone.IsCut zone rr.NAME ∧ IsSubdomain name rr.NAME

instance (zone : Zone) (name : Name) : Decidable (Zone.IsAuthoritativeFor zone name) :=
  inferInstanceAs (Decidable (IsSubdomain name zone.origin ∧
    ¬ ∃ rr ∈ zone.RRs, Zone.IsCut zone rr.NAME ∧ IsSubdomain name rr.NAME))

/-- 4.2.1: `rr` is an address record for the server that an NS record names. -/
def IsAddressFor (rr ns : RR) : Prop :=
  (rr.TYPE = .A ∨ rr.TYPE = .AAAA) ∧ ∃ NSDNAME, ns.RDATA = .NS NSDNAME ∧ rr.NAME ≈ NSDNAME

/-- 4.2.1: what the text requires of the records that describe a zone. -/
structure Zone.WellFormed (zone : Zone) : Prop where
  /-- 4.2: the database of a class is separate from those of all other classes. -/
  CLASS : ∀ rr ∈ zone.RRs, rr.CLASS = zone.CLASS
  /-- NS records at the top node list the servers for the zone. -/
  NS : ∃ rr ∈ zone.RRs, rr.TYPE = .NS ∧ rr.NAME ≈ zone.origin
  /-- A single SOA record, at the top node, describes the management of the zone. -/
  SOA : ∃ rr, zone.RRs.filter (·.TYPE = .SOA) = [rr] ∧ rr.NAME ≈ zone.origin
  /--
  Every record is authoritative data, or an NS record at a cut around the bottom of the zone, or glue. A cut is
  around the bottom if it is not below another.
  -/
  parts : ∀ rr ∈ zone.RRs,
    Zone.IsAuthoritativeFor zone rr.NAME ∨
    (rr.TYPE = .NS ∧ Zone.IsCut zone rr.NAME ∧
      ∀ cut ∈ zone.RRs, Zone.IsCut zone cut.NAME → IsSubdomain rr.NAME cut.NAME → rr.NAME ≈ cut.NAME) ∨
    ∃ ns ∈ zone.RRs, IsAddressFor rr ns
  /-- If the name of a server for a subzone is below the cut, then there is glue for it. -/
  glue : ∀ ns ∈ zone.RRs, Zone.IsCut zone ns.NAME → ∀ NSDNAME, ns.RDATA = .NS NSDNAME →
    IsSubdomain NSDNAME ns.NAME → ∃ rr ∈ zone.RRs, IsAddressFor rr ns

end DNS.RFC.Rfc1034
