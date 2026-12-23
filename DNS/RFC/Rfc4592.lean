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

/--
2.1.2, 2.3: only the asterisk label itself matches it. Other labels with an asterisk do not, and an asterisk label in
a query name has no special effect.
-/
theorem equiv_asterisk_iff (label : Label) : label ≈ asterisk ↔ label = asterisk := by
  refine ⟨fun h => ?_, fun h => h ▸ Setoid.refl _⟩
  obtain ⟨octets, _, _⟩ := label
  have h : octets.map Rfc4343.foldCase = [0x2A] := h
  obtain ⟨octet, rfl, fold⟩ := List.map_eq_singleton_iff.1 h
  have only : ∀ octet : UInt8, Rfc4343.foldCase octet = 0x2A → octet = 0x2A := by
    intro octet same
    have := (Rfc4343.foldCase_eq_iff octet 0x2A).1 (same.trans (by decide))
    revert this
    simp only [UInt8.le_iff_toNat_le, ← UInt8.toNat_inj, UInt8.toNat_add]
    have := octet.toNat_lt
    simp
    omega
  simp [asterisk, only octet fold]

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

/--
4.1: the origin of the zone, where the SOA record is, is not the source of synthesis for any name. It is above the
closest encloser or the same, and the source is below.
-/
theorem not_isSourceOfSynthesis_origin (zone : Zone) (name : Name) :
    ¬ Zone.IsSourceOfSynthesis zone name zone.origin := by
  rintro ⟨encloser, ⟨-, ⟨below, -⟩, -⟩, fold⟩
  have := List.IsSuffix.length_le below
  simp [fold] at this
  omega

end DNS.RFC.Rfc4592
