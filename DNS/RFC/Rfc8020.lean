import DNS.RFC.Rfc2308
import DNS.RFC.Rfc4592

/-!
# RFC 8020, NXDOMAIN: There Really Is Nothing Underneath (November 2016)

What a name error says of the names below it.
-/
namespace DNS.RFC.Rfc8020
open Rfc1034 Rfc4592

/-- 2: if a name in the tree of a zone does not exist, then no name in the subtree at that name exists. -/
theorem not_exists_below {zone : Zone} {name sub : Name} (inZone : IsSubdomain name zone.origin)
    (nonexistent : ¬ Zone.Exists zone name) (below : IsSubdomain sub name) : ¬ Zone.Exists zone sub := by
  rintro ⟨_, rr, mem, h⟩
  exact nonexistent ⟨inZone, rr, mem, List.IsSuffix.trans below h⟩

/--
2, 3.2: the cached negative answer is returned in response to a query for the name, type and class. This is the rule of
RFC 2308, 5, revised for a name error, which also answers for the descendants of the name that does not exist.
-/
def Answers (negative : Rfc2308.Negative) (name : Name) (type : TYPE) (cls : CLASS) : Prop :=
  match negative with
  | .nameError QNAME QCLASS => IsSubdomain name QNAME ∧ cls = QCLASS
  | .noData QNAME QTYPE QCLASS => name ≈ QNAME ∧ type = QTYPE ∧ cls = QCLASS

/-- 3.2: the revised rule answers every query that the rule of RFC 2308 answers. -/
theorem answers_of_answers {negative : Rfc2308.Negative} {name : Name} {type : TYPE} {cls : CLASS}
    (h : negative.Answers name type cls) : Answers negative name type cls := by
  cases negative with
  | nameError QNAME => exact ⟨⟨[], h.1.symm⟩, h.2⟩
  | noData => exact h

end DNS.RFC.Rfc8020
