import DNS.RFC.Rfc1034
import DNS.RFC.Rfc2181

/-!
# RFC 9471, DNS Glue Requirements in Referral Responses (September 2023)

The kinds of glue, and when a referral that does not fit must have the TC bit set. What the document requires of the
name server is in `DNS/RFC/Rfc9471/Requirements.lean`, and its examples are in `DNS/RFC/Rfc9471/Examples.lean`.
-/
namespace DNS.RFC.Rfc9471
open Rfc1034

/-- 2.1: the name server `host` is in-domain for the delegated zone `cut`: its name is below the delegation point. -/
def IsInDomain (host cut : Name) : Prop := IsSubdomain host cut

instance (host cut : Name) : Decidable (IsInDomain host cut) :=
  inferInstanceAs (Decidable (IsSubdomain host cut))

/--
2.2: the name server `host` is in a sibling domain of the delegated zone `cut`: it is not in that zone, and it is in
another zone that `parent` delegates.
-/
def IsSibling (parent : Zone) (host cut : Name) : Prop :=
  ¬ IsInDomain host cut ∧ ∃ rr ∈ parent.RRs, Zone.IsCut parent rr.NAME ∧ IsSubdomain host rr.NAME

instance (parent : Zone) (host cut : Name) : Decidable (IsSibling parent host cut) :=
  inferInstanceAs (Decidable (_ ∧ _))

/--
3.1, 3.2: an address record for the name server `host`, which an NS record of the authority section of `whole` names
for the zone `cut`, is in `whole` and not in `sent`.
-/
def LacksGlue (whole sent : Message) (host cut : Name) : Prop :=
  (∃ ns ∈ whole.Authority, ns.RDATA = .NS host ∧ ns.NAME = cut) ∧
    ∃ rr ∈ whole.Additional, rr.NAME ≈ host ∧ rr.address?.isSome ∧ rr ∉ sent.Additional

/--
3.1, 3.2, 3.3: `sent` is a referral that a name server may send in place of `whole`, when `whole` does not fit. This is
`Rfc2181.IsCutTo` with another rule for the TC bit.
-/
structure IsCutTo (whole sent : Message) : Prop extends Rfc2181.IsPartOf sent whole where
  /-- RFC 2181, 9: the TC bit is set if something is missing from the answer or from the authority section. -/
  required : ¬ (sent.Answer = whole.Answer ∧ sent.Authority = whole.Authority) → sent.Header.TC = true
  /-- 3.1: it is set if glue for an in-domain name server is missing. -/
  inDomain : ∀ host cut, IsInDomain host cut → LacksGlue whole sent host cut → sent.Header.TC = true
  /-- 3.2: it may be set if other glue is missing. Without any of these it is clear, by RFC 2181, 9. -/
  only : sent.Header.TC = true → ¬ (sent.Answer = whole.Answer ∧ sent.Authority = whole.Authority) ∨
    ∃ host cut, LacksGlue whole sent host cut

/-- 3.1: a referral that is sent whole has the TC bit clear. -/
theorem isCutTo_self (message : Message) : IsCutTo message message ↔ message.Header.TC = false := by
  have whole (host cut) : ¬ LacksGlue message message host cut := fun ⟨_, _, mem, _, _, absent⟩ => absent mem
  constructor
  · intro h
    have := h.only
    simpa [whole] using this
  · exact fun h => ⟨.refl message, by simp, fun host cut _ lacks => absurd lacks (whole host cut), by simp [h]⟩

end DNS.RFC.Rfc9471
