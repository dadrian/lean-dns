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
    rr ∈ heldBy QCLASS host zone ↔
      rr ∈ zone.RRs ∧ zone.CLASS = QCLASS ∧ rr.NAME ≈ host ∧ rr.address?.isSome := by
  simp [heldBy]

theorem addresses_eq (zones : List Zone) (QCLASS : CLASS) (host : Name) :
    addresses zones QCLASS host =
      once (if (zones.flatMap fun zone =>
          if Zone.IsAuthoritativeFor zone host then heldBy QCLASS host zone else []).isEmpty then
        zones.flatMap (heldBy QCLASS host)
      else zones.flatMap fun zone => if Zone.IsAuthoritativeFor zone host then heldBy QCLASS host zone else []) :=
  rfl

/-- A record that is kept once is one of the records. -/
theorem mem_of_mem_once {rrs : List RR} {rr : RR} (mem : rr ∈ once rrs) : rr ∈ rrs := by
  induction rrs with
  | nil => cases mem
  | cons head rest ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (List.mem_filter.1 mem).1)

/-- Of each record, one with its name and address is kept. -/
theorem exists_mem_once {rrs : List RR} {rr : RR} (mem : rr ∈ rrs) :
    ∃ kept ∈ once rrs, kept.NAME ≈ rr.NAME ∧ kept.address? = rr.address? := by
  induction rrs with
  | nil => cases mem
  | cons head rest ih =>
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨rr, List.mem_cons_self, Setoid.refl _, rfl⟩
    · obtain ⟨kept, kept_mem, name, address⟩ := ih mem
      by_cases same : kept.NAME ≈ head.NAME ∧ kept.address? = head.address?
      · exact ⟨head, List.mem_cons_self, Setoid.trans (Setoid.symm same.1) name, same.2.symm.trans address⟩
      · exact ⟨kept, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨kept_mem, decide_eq_true same⟩), name, address⟩

/-- No two of the records that are kept have the same name and address. -/
theorem once_pairwise (rrs : List RR) :
    (once rrs).Pairwise fun a b => ¬ (a.NAME ≈ b.NAME ∧ a.address? = b.address?) := by
  induction rrs with
  | nil => exact .nil
  | cons head rest ih =>
    refine List.Pairwise.cons (fun other mem same => ?_) (ih.filter _)
    have := (List.mem_filter.1 mem).2
    simp only [decide_not, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    exact this ⟨Setoid.symm same.1, same.2.symm⟩

/-- Each address that the name server adds is an address record for the name in a zone that it holds. -/
theorem mem_addresses {zones : List Zone} {QCLASS : CLASS} {host : Name} {rr : RR}
    (mem : rr ∈ addresses zones QCLASS host) : ∃ zone ∈ zones, rr ∈ heldBy QCLASS host zone := by
  rw [addresses_eq] at mem
  replace mem := mem_of_mem_once mem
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
  have ne : ∀ {l : List RR}, l ≠ [] → once l ≠ [] := fun {l} h => by
    obtain ⟨x, x_mem⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨kept, kept_mem, -⟩ := exists_mem_once x_mem
    exact List.ne_nil_of_mem kept_mem
  split
  · exact ne (List.ne_nil_of_mem (List.mem_flatMap.2 ⟨zone, zone_mem, mem⟩))
  · next some => exact ne fun h => some (List.isEmpty_iff.2 h)

/--
The addresses that the name server adds for a name come zone by zone: with one record of a zone they have every
address that the zone has for the name, in a record with the name. The record may be that of another zone, which
has the same address (RFC 2181, 5.5).
-/
theorem addresses_whole {zones : List Zone} {QCLASS : CLASS} {host : Name} {rr : RR}
    (mem : rr ∈ addresses zones QCLASS host) :
    ∃ zone ∈ zones, rr ∈ heldBy QCLASS host zone ∧
      ∀ rr' ∈ heldBy QCLASS host zone,
        ∃ kept ∈ addresses zones QCLASS host, kept.NAME ≈ rr'.NAME ∧ kept.address? = rr'.address? := by
  rw [addresses_eq] at mem ⊢
  replace mem := mem_of_mem_once mem
  split
  · next empty =>
    simp only [empty, ↓reduceIte] at mem
    obtain ⟨zone, zone_mem, mem⟩ := List.mem_flatMap.1 mem
    exact ⟨zone, zone_mem, mem, fun rr' mem' => exists_mem_once (List.mem_flatMap.2 ⟨zone, zone_mem, mem'⟩)⟩
  · next some =>
    simp only [some] at mem
    obtain ⟨zone, zone_mem, mem⟩ := List.mem_flatMap.1 mem
    split at mem
    · next authority =>
      exact ⟨zone, zone_mem, mem, fun rr' mem' => exists_mem_once
        (List.mem_flatMap.2 ⟨zone, zone_mem, by simp only [authority, ↓reduceIte]; exact mem'⟩)⟩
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
theorem search_cut {zones : List Zone} {QTYPE : TYPE} {aliases : Nat} {QNAME : Name}
    {zone : Zone} (nearest : nearestZone zones .IN QNAME = some zone) {cut : Name} (is_cut : Zone.IsCut zone cut)
    (below : IsSubdomain QNAME cut) :
    ∃ cut', Zone.IsCut zone cut' ∧ IsSubdomain QNAME cut' ∧
      search zones QTYPE .IN aliases QNAME = referral zones zone cut' := by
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
    (below : IsSubdomain SNAME cut) (STYPE : TYPE) (count : Int) (n : BitVec 16)
    {extra : List RR} (extra_eq : ∀ rr, rr ∈ extra ↔ rr ∈ (referral zones zone cut).Additional) :
    ∃ rrs, analyze SNAME STYPE count (query SNAME STYPE n)
        (respond (query SNAME STYPE n) (referral zones zone cut) extra) =
        (if count < cut.labels.length then .delegation rrs else .bizarre) ∧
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
    have below' : IsSubdomain SNAME ns.NAME := below.congr_right (Setoid.symm ns_mem.2.2)
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true, List.isEmpty_nil, and_self, below',
      true_and, length_eq_of_equiv ns_mem.2.2]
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
        have name'' := Setoid.trans name' (Setoid.symm ns_mem.2.2)
        exact .inr ⟨⟨host, ⟨ns', ⟨mem', type', name'⟩, eq⟩, added⟩, (type_of_address address).2, held.2.2.2,
          host, ⟨ns', ⟨⟨mem', type', name'⟩, type', internet ns' mem', name''⟩, eq⟩, held.2.2.1⟩

/-- What steps 2 to 4 find: nothing, or a referral, or something with authority. -/
theorem search_cases (zones : List Zone) (QTYPE : TYPE) (aliases : Nat) (QNAME : Name) :
    (nearestZone zones .IN QNAME = none ∧ search zones QTYPE .IN aliases QNAME = {}) ∨
    (∃ zone cut, nearestZone zones .IN QNAME = some zone ∧ Zone.IsCut zone cut ∧ IsSubdomain QNAME cut ∧
      search zones QTYPE .IN aliases QNAME = referral zones zone cut) ∨
    (∃ zone, nearestZone zones .IN QNAME = some zone ∧
      (search zones QTYPE .IN aliases QNAME).authoritative = true) := by
  cases nearest : nearestZone zones .IN QNAME with
  | none =>
    refine .inl ⟨rfl, ?_⟩
    cases aliases <;> (unfold search; simp only [nearest])
  | some zone =>
    cases found : (ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name with
    | some cut =>
      refine .inr (.inl ⟨zone, cut, rfl, (cut_eq_some found).1, (cut_eq_some found).2, ?_⟩)
      cases aliases <;> (unfold search; simp only [nearest, found]; rfl)
    | none =>
      refine .inr (.inr ⟨zone, rfl, ?_⟩)
      cases aliases <;> (unfold search; simp only [nearest, found]; repeat' split) <;> rfl

/--
The records of a delegation that the resolver may cache, from a name server that holds `zones`, for a name and an
SLIST with the match count `count`: the NS records of a cut of one of the zones, which is at or above the name
and closer to it than SLIST, and the addresses that the name server added for their name servers.
-/
def DelegationOK (zones : List Zone) (SNAME : Name) (count : Int) (rrs : List RR) : Prop :=
  ∃ zone ∈ zones, ∃ cut, Zone.IsCut zone cut ∧ IsSubdomain SNAME cut ∧ count < cut.labels.length ∧
    ∀ rr, rr ∈ rrs ↔ (rr ∈ zone.RRs ∧ rr.TYPE = .NS ∧ rr.NAME ≈ cut) ∨
      ∃ ns ∈ zone.RRs, ns.TYPE = .NS ∧ ns.NAME ≈ cut ∧ ∃ host, NSDNAME? ns = some host ∧
        rr ∈ addresses zones .IN host

/--
What step 4 makes of the response of a name server that holds `zones` and does not fail: an answer is the truth,
an alias is one of the database, the records to cache are true, a delegation is as `DelegationOK`, and the
response is of use if the name server holds a zone above the name that is no higher than the zone of SLIST.
-/
def AnalysisFull (db : Database) (zones : List Zone) (SNAME : Name) (STYPE : TYPE) (count : Int) : Analysis → Prop
  | .answer result answers => ResultOK db SNAME STYPE result ∧ CacheOK db answers
  | .alias target answers => db.IsAlias SNAME target ∧ CacheOK db answers
  | .delegation rrs => DelegationOK zones SNAME count rrs
  | .bizarre => ∀ zone ∈ zones, IsSubdomain SNAME zone.origin → ¬ count ≤ zone.origin.labels.length

theorem analyze_algorithm {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) (SNAME : Name)
    (count : Int) (n : BitVec 16) :
    AnalysisFull db zones SNAME STYPE count
      (analyze SNAME STYPE count (query SNAME STYPE n) (NameServer.algorithm zones (query SNAME STYPE n))) := by
  have good := analyze_honest wf held type SNAME count n
  have eq : NameServer.algorithm zones (query SNAME STYPE n) =
      respond (query SNAME STYPE n)
        (search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME)
        ((search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME).Additional ++
          ((search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME).Answer.filterMap
            NSDNAME?).flatMap (addresses zones .IN)) := rfl
  rw [eq] at good ⊢
  rcases search_cases zones STYPE ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME with
    ⟨nearest, found⟩ | ⟨zone, cut, nearest, is_cut, below, found⟩ | ⟨zone, nearest, authoritative⟩
  · rw [found]
    have nothing : ∀ extra, analyze SNAME STYPE count (query SNAME STYPE n)
        (respond (query SNAME STYPE n) {} extra) = .bizarre := by
      intro extra
      simp [analyze, respond, query]
    rw [nothing]
    exact fun zone mem sub _ =>
      nearestZone_eq_none nearest zone mem (wf.internet _ (held zone mem)) sub
  · obtain ⟨zone_mem, -, -, lowest⟩ := nearestZone_eq_some nearest
    rw [found]
    obtain ⟨rrs, eq, members⟩ := analyze_referral (zones := zones) wf (held zone zone_mem) is_cut below STYPE
      count n (extra := (referral zones zone cut).Additional ++
        ((referral zones zone cut).Answer.filterMap NSDNAME?).flatMap (addresses zones .IN))
      (fun rr => by simp [referral])
    rw [eq]
    by_cases closer : count < cut.labels.length
    · simp only [closer, ↓reduceIte]
      exact ⟨zone, zone_mem, cut, is_cut, below, closer, members⟩
    · simp only [closer, ↓reduceIte]
      intro other mem sub le
      have := (lowest other mem (wf.internet _ (held other mem)) sub).length_le
      have := is_cut.1.length_lt is_cut.2.1
      omega
  · rw [authoritative] at good
    generalize analyze SNAME STYPE count (query SNAME STYPE n) (respond (query SNAME STYPE n) _ _) = analysis
      at good ⊢
    cases analysis <;> first | exact good | cases good

end DNS
