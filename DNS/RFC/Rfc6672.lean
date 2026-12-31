import DNS.RFC.Rfc4592

/-!
# RFC 6672, DNAME Redirection in the DNS (June 2012)

The DNAME record, which redirects the names below its owner to the names below its target, the substitution that
does this, and the CNAME record that a name server synthesizes from it. The record itself is in the types of
`DNS/Basic.lean`: `TYPE` and `RDATA`. Its octets are in `DNS/RFC/Rfc1035.lean`, with those of the other types.

The revised algorithms of the name server (3.2) and of the resolver (3.4.1) are transcribed with those of RFC 1034,
4.3.2 and 5.3.3, in `DNS/RFC/Rfc1034/Algorithms.lean`. `DNS/RFC/Rfc6672/Requirements.lean` has what is proved of
them, and `DNS/RFC/Rfc6672/Examples.lean` has the table of 2.2 and a zone with a DNAME record.
-/
namespace DNS.RFC.Rfc6672
open Rfc1034

/-- 2.1: the target in a DNAME record, and `none` for another type. -/
def DNAME? : RR → Option Name
  | ⟨_, _, _, .DNAME target⟩ => some target
  | _ => none

/--
2.2: `name` is below `owner`: in its domain, and not the owner itself. A DNAME record redirects these names, and
not its owner (2.3).
-/
def IsBelow (name owner : Name) : Prop := IsSubdomain name owner ∧ ¬ name ≈ owner

instance (name owner : Name) : Decidable (IsBelow name owner) :=
  inferInstanceAs (Decidable (IsSubdomain name owner ∧ ¬ name ≈ owner))

/--
2.2: the DNAME substitution, for a name below the owner of a DNAME record: the labels of the owner at the end of the
name are replaced by those of the target. Only whole labels are replaced, and the case of the labels that stay is
kept. It is `none` if the name is not below the owner ("no match" in the table of the text), or if the result would
be longer than a domain name may be.
-/
def substitute (name owner target : Name) : Option Name :=
  if IsBelow name owner then
    let labels := name.labels.take (name.labels.length - owner.labels.length) ++ target.labels
    if h : (labels.map (·.octets.length + 1)).sum + 1 ≤ 255 then some ⟨labels, h⟩ else none
  else none

/-- 2.2: the name to which the record redirects `name`, if it is a DNAME record above the name. -/
def redirected (name : Name) (rr : RR) : Option Name := (DNAME? rr).bind (substitute name rr.NAME)

/--
3.1: the CNAME record that is synthesized from a DNAME record for QNAME, which the record redirects to `target`. Its
owner is QNAME, and its TTL is that of the DNAME record.
-/
def synthesize (dname : RR) (QNAME target : Name) : RR :=
  { NAME := QNAME, CLASS := dname.CLASS, TTL := dname.TTL, RDATA := .CNAME target }

/-- 3.1: the owner of the synthesized CNAME record is the QNAME, and its TTL is equal to that of the DNAME record. -/
theorem synthesize_spec (dname : RR) (QNAME target : Name) :
    (synthesize dname QNAME target).NAME = QNAME ∧ (synthesize dname QNAME target).TTL = dname.TTL ∧
      (synthesize dname QNAME target).RDATA = .CNAME target :=
  ⟨rfl, rfl, rfl⟩

/-- 3.1: the CNAME record that is synthesized from the record for QNAME, if it is a DNAME record that redirects it. -/
def synthesized (dname : RR) (QNAME : Name) : Option RR := (redirected QNAME dname).map (synthesize dname QNAME)

/-- 2.4: resource records do not exist at any subdomain of the owner of a DNAME record. -/
def NothingBelow (rrs : List RR) : Prop :=
  ∀ rr ∈ rrs, rr.TYPE = .DNAME → ∀ other ∈ rrs, ¬ IsBelow other.NAME rr.NAME

/-- 2.4: DNAME is a singleton type: the owner of a DNAME record has only one. -/
def DNAMEIsSingle (rrs : List RR) : Prop :=
  ∀ a ∈ rrs, ∀ b ∈ rrs, a.TYPE = .DNAME → b.TYPE = .DNAME → a.NAME ≈ b.NAME → a = b

end DNS.RFC.Rfc6672
