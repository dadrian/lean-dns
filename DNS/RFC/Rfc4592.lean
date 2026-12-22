import DNS.RFC.Rfc1034

/-!
# RFC 4592, The Role of Wildcards in the Domain Name System (July 2006)

Which names exist in a zone, and where a name that does not exist gets its records from. The step that this
document adds to the name server's algorithm, for a CNAME record at a wildcard (3.2 and 3.3.3), is transcribed
with RFC 1034, 4.3.2, in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc4592
open Rfc1034

/-- 2.1.1: the "asterisk label", which is the one octet 0x2A. -/
def asterisk : Label := ⟨[0x2A], by decide, by decide⟩

/-- 2.1.1: a "wildcard domain name", whose initial label is the asterisk label. -/
def IsWildcard (name : Name) : Prop := name.labels.head? = some asterisk

instance (name : Name) : Decidable (IsWildcard name) :=
  inferInstanceAs (Decidable (name.labels.head? = some asterisk))

/--
2.2.3: the name exists in the zone: it is in the zone's tree, and it or one of its descendants owns a record. A
name that owns nothing and has such a descendant is an empty non-terminal. A name at a cut owns NS records, so it
exists.
-/
def Zone.Exists (zone : Zone) (name : Name) : Prop :=
  IsSubdomain name zone.origin ∧ ∃ rr ∈ zone.RRs, IsSubdomain rr.NAME name

instance (zone : Zone) (name : Name) : Decidable (Zone.Exists zone name) :=
  inferInstanceAs (Decidable (IsSubdomain name zone.origin ∧ ∃ rr ∈ zone.RRs, IsSubdomain rr.NAME name))

/--
3.3.1: `encloser` is the closest encloser of `name`: the existing name of the zone that matches the most labels
of `name`, counted from the root downward.
-/
def Zone.IsClosestEncloser (zone : Zone) (name encloser : Name) : Prop :=
  IsSubdomain name encloser ∧ Zone.Exists zone encloser ∧
    ∀ other, IsSubdomain name other → Zone.Exists zone other → IsSubdomain encloser other

/--
3.3.1: `source` is the source of synthesis for `name`: the wildcard domain name immediately below the closest
encloser, of the form `<asterisk label>.<closest encloser>`. It need not exist or own a record, and there is no
other place to look.
-/
def Zone.IsSourceOfSynthesis (zone : Zone) (name source : Name) : Prop :=
  ∃ encloser, Zone.IsClosestEncloser zone name encloser ∧
    Rfc4343.foldName source = Rfc4343.foldLabel asterisk :: Rfc4343.foldName encloser

end DNS.RFC.Rfc4592
