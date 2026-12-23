import DNS.RFC.Rfc2308
import DNS.RFC.Rfc9471
import DNS.Text

/-!
# RFC 9499, DNS Terminology (March 2024)

Most of the terms are those of other documents. Here are the three meanings of QNAME, which change the definition of
RFC 2308, 1, and the relationships between a zone and the names of its servers.
-/
namespace DNS.RFC.Rfc9499
open Rfc1034

/--
4: QNAME (original), the name in the question section of a query. It is also in that of the reply, and it is what
QNAME means without a qualifier.
-/
def original (message : Message) : Name := message.Question.QNAME

/--
4: QNAME (effective), a name that is actually resolved: the name `question` that was originally queried, or a name to
which a chain of CNAME records in the answer section `answer` leads from there.
-/
inductive IsEffective (answer : List RR) (question : Name) : Name → Prop
  | original : IsEffective answer question question
  | cname {name target} : IsEffective answer question name →
      (∃ rr ∈ answer, rr.RDATA = .CNAME target ∧ rr.NAME ≈ name) → IsEffective answer question target

/-- 4: QNAME (final), the name that was queried or the last name in the chain of CNAME records. -/
def IsFinal (answer : List RR) (question name : Name) : Prop :=
  IsEffective answer question name ∧ ¬ ∃ rr ∈ answer, rr.TYPE = .CNAME ∧ rr.NAME ≈ name

private theorem IsEffective.prepend {answer : List RR} {name target last : Name}
    (first : ∃ rr ∈ answer, rr.RDATA = .CNAME target ∧ rr.NAME ≈ name) (h : IsEffective answer target last) :
    IsEffective answer name last := by
  induction h with
  | original => exact .cname .original first
  | cname _ next ih => exact .cname ih next

private theorem IsEffective.isQNAME {answer : List RR} {question name last : Name}
    (h : IsEffective answer question name) (rest : Rfc2308.IsQNAME answer name last) :
    Rfc2308.IsQNAME answer question last := by
  induction h with
  | original => exact rest
  | cname _ next ih => exact ih (.cname next rest)

/-- 4: what RFC 2308, 1, calls QNAME is QNAME (final). -/
theorem isFinal_iff (answer : List RR) (question name : Name) :
    IsFinal answer question name ↔ Rfc2308.IsQNAME answer question name := by
  constructor
  · exact fun ⟨effective, last⟩ => effective.isQNAME (.last last)
  · intro h
    induction h with
    | last last => exact ⟨.original, last⟩
    | cname first _ ih => exact ⟨ih.1.prepend first, ih.2⟩

/--
7: the name server `host` is in a sibling domain of the zone `owner`, which the zone `parent` delegates: its name is at
or below `parent`, and not at or below `owner`. RFC 9471, 2.2, uses the word for less: see `isSibling_of_glue`.
-/
def IsSibling (parent owner host : Name) : Prop := IsSubdomain host parent ∧ ¬ Rfc9471.IsInDomain host owner

/-- 7: the name server `host` is unrelated to a zone that the zone `parent` delegates: it is not in `parent`. -/
def IsUnrelated (parent host : Name) : Prop := ¬ IsSubdomain host parent

instance (parent owner host : Name) : Decidable (IsSibling parent owner host) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance (parent host : Name) : Decidable (IsUnrelated parent host) :=
  inferInstanceAs (Decidable (¬ _))

private theorem subdomain_trans {a b c : Name} (h : IsSubdomain a b) (h' : IsSubdomain b c) : IsSubdomain a c :=
  List.IsSuffix.trans h' h

/-- 7: a name server has exactly one of the three relationships to a zone that `parent` delegates. -/
theorem one_relationship {parent owner : Name} (delegated : IsSubdomain owner parent) (host : Name) :
    (Rfc9471.IsInDomain host owner ∧ ¬ IsSibling parent owner host ∧ ¬ IsUnrelated parent host) ∨
    (¬ Rfc9471.IsInDomain host owner ∧ IsSibling parent owner host ∧ ¬ IsUnrelated parent host) ∨
    (¬ Rfc9471.IsInDomain host owner ∧ ¬ IsSibling parent owner host ∧ IsUnrelated parent host) := by
  have inside : Rfc9471.IsInDomain host owner → IsSubdomain host parent := fun h => subdomain_trans h delegated
  unfold IsSibling IsUnrelated
  by_cases h : Rfc9471.IsInDomain host owner <;> by_cases h' : IsSubdomain host parent <;> simp_all

/--
7: a name server that is in a sibling domain by RFC 9471, 2.2, is in one here. That document asks also that the zone
delegates the sibling domain, so that it has glue for the name.
-/
theorem isSibling_of_glue {parent : Zone} {owner host : Name} (h : Rfc9471.IsSibling parent host owner) :
    IsSibling parent.origin owner host :=
  have ⟨outside, _, _, cut, below⟩ := h
  ⟨subdomain_trans below cut.1, outside⟩

/-- 7: the examples of table 1: the delegated zone, its parent and the name of the server. -/
theorem table :
    (∀ row ∈ [(name "net.", name ".", name "a.gtld-servers.net."),
        (name "example.org.", name "org.", name "ns.example.org."),
        (name "example.jp.", name "jp.", name "ns.example.jp.")], Rfc9471.IsInDomain row.2.2 row.1) ∧
    (∀ row ∈ [(name "com.", name ".", name "a.gtld-servers.net."),
        (name "example.org.", name "org.", name "ns.ietf.org."),
        (name "example.jp.", name "jp.", name "ns.example.ne.jp.")], IsSibling row.2.1 row.1 row.2.2) ∧
    (∀ row ∈ [(name "example.org.", name "org.", name "ns.example.com."),
        (name "example.jp.", name "jp.", name "ns.example.com.")], IsUnrelated row.2.1 row.2.2) := by
  decide +kernel

end DNS.RFC.Rfc9499
