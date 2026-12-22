import DNS.Lookup.Response

/-!
# Referrals, for the proof of the lookup theorem

This file is ours. It says what a name server sends when it has no authority for a name (RFC 1034, 4.3.2, step
3b), and what step 4b of the resolver's algorithm makes of it. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-! ## The addresses that a name server adds for a name server -/

/-- The address records that a zone holds for a name, as steps 3b and 6 take them. -/
def heldBy (QCLASS : CLASS) (host : Name) (zone : Zone) : List RR :=
  zone.RRs.filter fun rr => zone.CLASS = QCLASS ∧ rr.NAME ≈ host ∧ rr.address?.isSome

theorem mem_heldBy {QCLASS : CLASS} {host : Name} {zone : Zone} {rr : RR} :
    rr ∈ heldBy QCLASS host zone ↔ rr ∈ zone.RRs ∧ zone.CLASS = QCLASS ∧ rr.NAME ≈ host ∧ rr.address?.isSome := by
  simp [heldBy]

theorem addresses_eq (zones : List Zone) (QCLASS : CLASS) (host : Name) :
    addresses zones QCLASS host =
      if (zones.flatMap fun zone =>
          if Zone.IsAuthoritativeFor zone host then heldBy QCLASS host zone else []).isEmpty then
        zones.flatMap (heldBy QCLASS host)
      else zones.flatMap fun zone => if Zone.IsAuthoritativeFor zone host then heldBy QCLASS host zone else [] :=
  rfl

/-- Each address that the name server adds is an address record for the name in a zone that it holds. -/
theorem mem_addresses {zones : List Zone} {QCLASS : CLASS} {host : Name} {rr : RR}
    (mem : rr ∈ addresses zones QCLASS host) : ∃ zone ∈ zones, rr ∈ heldBy QCLASS host zone := by
  rw [addresses_eq] at mem
  split at mem
  · exact List.mem_flatMap.1 mem
  · obtain ⟨zone, zone_mem, mem⟩ := List.mem_flatMap.1 mem
    split at mem
    · exact ⟨zone, zone_mem, mem⟩
    · exact absurd mem List.not_mem_nil

/-- If a zone that the name server holds has an address record for the name, the name server adds one. -/
theorem addresses_ne_nil {zones : List Zone} {QCLASS : CLASS} {host : Name} {zone : Zone} {rr : RR}
    (zone_mem : zone ∈ zones) (mem : rr ∈ heldBy QCLASS host zone) : addresses zones QCLASS host ≠ [] := by
  rw [addresses_eq]
  split
  · exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨zone, zone_mem, mem⟩)
  · next some => exact fun h => some (List.isEmpty_iff.2 h)

/--
The addresses that the name server adds for a name come zone by zone: with one record of a zone they have all
the address records that the zone has for the name.
-/
theorem addresses_whole {zones : List Zone} {QCLASS : CLASS} {host : Name} {rr : RR}
    (mem : rr ∈ addresses zones QCLASS host) :
    ∃ zone ∈ zones, rr ∈ heldBy QCLASS host zone ∧
      ∀ rr' ∈ heldBy QCLASS host zone, rr' ∈ addresses zones QCLASS host := by
  rw [addresses_eq] at mem ⊢
  split
  · next empty =>
    simp only [empty, ↓reduceIte] at mem
    obtain ⟨zone, zone_mem, mem⟩ := List.mem_flatMap.1 mem
    exact ⟨zone, zone_mem, mem, fun rr' mem' => List.mem_flatMap.2 ⟨zone, zone_mem, mem'⟩⟩
  · next some =>
    simp only [some] at mem
    obtain ⟨zone, zone_mem, mem⟩ := List.mem_flatMap.1 mem
    split at mem
    · next authority =>
      exact ⟨zone, zone_mem, mem, fun rr' mem' =>
        List.mem_flatMap.2 ⟨zone, zone_mem, by simp only [authority, ↓reduceIte]; exact mem'⟩⟩
    · exact absurd mem List.not_mem_nil

/-! ## Step 3b: the referral -/

/-- What steps 2 to 4 find when they find a cut: the NS records of the cut, and addresses for their name servers. -/
def referral (zones : List Zone) (zone : Zone) (cut : Name) : Found :=
  { Authority := zone.RRs.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ cut
    Additional := ((zone.RRs.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ cut).filterMap NSDNAME?).flatMap
      (addresses zones .IN) }

/--
Steps 2 to 4 find a cut exactly if the nearest zone that the name server holds has one at or above the name, and
then they find the referral for the highest such cut.
-/
theorem search_cut {zones : List Zone} {QTYPE : TYPE} {aliases : Nat} {original : Bool} {QNAME : Name}
    {zone : Zone} (nearest : nearestZone zones .IN QNAME = some zone) {cut : Name} (is_cut : Zone.IsCut zone cut)
    (below : IsSubdomain QNAME cut) :
    ∃ cut', Zone.IsCut zone cut' ∧ IsSubdomain QNAME cut' ∧
      search zones QTYPE .IN aliases original QNAME = referral zones zone cut' := by
  cases found : (ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name with
  | none =>
    obtain ⟨-, -, sub, -⟩ := nearestZone_eq_some nearest
    exact absurd below ((Zone.isAuthoritativeFor_iff.1 (cut_eq_none sub found)).2 cut is_cut)
  | some cut' =>
    refine ⟨cut', (cut_eq_some found).1, (cut_eq_some found).2, ?_⟩
    cases aliases <;> (unfold search; simp only [nearest, found]; rfl)

/-! ## Step 4b: the delegation -/

/--
What step 4b of the resolver's algorithm makes of a referral to a cut that is closer to the name than the name
servers of SLIST: a delegation, whose records are the NS records of the cut and the addresses that the name
server added for their name servers.
-/
theorem analyze_referral {db : Database} (wf : db.WellFormed) {zones : List Zone} {zone : Zone}
    (zone_mem : zone ∈ db.zones) {cut : Name} (is_cut : Zone.IsCut zone cut) {SNAME : Name}
    (below : IsSubdomain SNAME cut) (STYPE : TYPE) {count : Int} (n : Nat) (closer : count < cut.labels.length)
    {extra : List RR} (extra_eq : ∀ rr, rr ∈ extra ↔ rr ∈ (referral zones zone cut).Additional) :
    ∃ rrs, analyze SNAME STYPE count (query SNAME STYPE n)
        (respond (query SNAME STYPE n) (referral zones zone cut) extra) = .delegation rrs ∧
      ∀ rr, rr ∈ rrs ↔ (rr ∈ zone.RRs ∧ rr.TYPE = .NS ∧ rr.NAME ≈ cut) ∨
        ∃ ns ∈ zone.RRs, ns.TYPE = .NS ∧ ns.NAME ≈ cut ∧ ∃ host, NSDNAME? ns = some host ∧
          rr ∈ addresses zones .IN host := by
  have internet : ∀ rr ∈ zone.RRs, rr.CLASS = .IN := fun rr mem =>
    ((wf.zone _ zone_mem).CLASS rr mem).trans (wf.internet _ zone_mem)
  unfold analyze
  dsimp only [respond, query, referral]
  obtain ⟨first, first_mem, first_type, first_name⟩ := is_cut.2.2
  cases hfind : (List.find? (fun rr => decide (rr.TYPE = TYPE.NS ∧ rr.CLASS = CLASS.IN))
      (List.filter (fun rr => decide (rr.TYPE = TYPE.NS ∧ rr.NAME ≈ cut)) zone.RRs)) with
  | none =>
    have := List.find?_eq_none.1 hfind first (by simp [first_mem, first_type, first_name])
    simp [first_type, internet first first_mem] at this
  | some ns =>
    have ns_mem := List.mem_of_find?_eq_some hfind
    simp only [List.mem_filter, decide_eq_true_eq] at ns_mem
    have cond : IsSubdomain SNAME ns.NAME ∧ count < ↑ns.NAME.labels.length :=
      ⟨below.congr_right (Setoid.symm ns_mem.2.2), by rw [length_eq_of_equiv ns_mem.2.2]; exact closer⟩
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, List.isEmpty_nil, and_self, cond]
    refine ⟨_, rfl, fun rr => ?_⟩
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, extra_eq, referral, List.mem_flatMap,
      List.mem_filterMap, List.any_eq_true]
    constructor
    · rintro (⟨h, -⟩ | ⟨⟨host, ⟨ns', ⟨mem', type', name'⟩, eq⟩, added⟩, -⟩)
      · exact .inl h
      · exact .inr ⟨ns', mem', type', name', host, eq, added⟩
    · rintro (⟨mem, type, name⟩ | ⟨ns', mem', type', name', host, eq, added⟩)
      · exact .inl ⟨⟨mem, type, name⟩, type, internet rr mem, Setoid.trans name (Setoid.symm ns_mem.2.2)⟩
      · obtain ⟨_, -, held⟩ := mem_addresses added
        have held := mem_heldBy.1 held
        obtain ⟨a, address⟩ := Option.isSome_iff_exists.1 held.2.2.2
        exact .inr ⟨⟨host, ⟨ns', ⟨mem', type', name'⟩, eq⟩, added⟩, (type_of_address address).2, held.2.2.2, host,
          ⟨ns', ⟨⟨mem', type', name'⟩, type', internet ns' mem', Setoid.trans name' (Setoid.symm ns_mem.2.2)⟩, eq⟩,
          held.2.2.1⟩

end DNS
