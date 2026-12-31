import DNS.Lookup.Zones

/-!
# What the name server answers, for the proof of the lookup theorem

This file is ours. It relates the name server's algorithm (RFC 1034, 4.3.2) to what the zones give
(`Zone.Gives`, `Database.IsAuthority`, `Database.IsAlias`): whatever zones of a well-formed database a name
server holds, what it finds for a name is what the database gives. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer

/-! ## Step 2: the nearest zone -/

/-- The zone that step 2 finds is held, of the class, above the name, and below every other such zone. -/
theorem nearestZone_eq_some {zones : List Zone} {QCLASS : CLASS} {QNAME : Name} {zone : Zone}
    (h : nearestZone zones QCLASS QNAME = some zone) :
    zone ∈ zones ∧ zone.CLASS = QCLASS ∧ IsSubdomain QNAME zone.origin ∧
      ∀ other ∈ zones, other.CLASS = QCLASS → IsSubdomain QNAME other.origin →
        IsSubdomain zone.origin other.origin := by
  obtain ⟨before, a, after, split, found, none⟩ := List.findSome?_eq_some_iff.1 h
  have mem := List.mem_of_find?_eq_some found
  have holds := List.find?_some found
  simp only [decide_eq_true_eq] at holds
  have a_mem : a ∈ ancestors QNAME := by simp [split]
  refine ⟨mem, holds.1, (isSubdomain_of_mem_ancestors a_mem).congr_right (Setoid.symm holds.2), ?_⟩
  intro other other_mem cls sub
  obtain ⟨a', mem', eq'⟩ := exists_mem_ancestors sub
  have split' := ancestors_split split
  rw [split, List.mem_append, List.mem_cons] at mem'
  rcases mem' with early | rfl | late
  · have := List.find?_eq_none.1 (none a' early) other other_mem
    simp only [decide_eq_true_eq, not_and] at this
    exact absurd (Setoid.symm eq') (this cls)
  · exact IsSubdomain.of_equiv (Setoid.trans holds.2 eq')
  · exact ((IsSubdomain.of_equiv holds.2).trans (split'.2 a' late)).congr_right eq'

/-- If step 2 finds no zone, the name server holds none of the class above the name. -/
theorem nearestZone_eq_none {zones : List Zone} {QCLASS : CLASS} {QNAME : Name}
    (h : nearestZone zones QCLASS QNAME = none) :
    ∀ zone ∈ zones, zone.CLASS = QCLASS → ¬ IsSubdomain QNAME zone.origin := by
  intro zone mem cls sub
  obtain ⟨a, a_mem, eq⟩ := exists_mem_ancestors sub
  have := List.find?_eq_none.1 (List.findSome?_eq_none_iff.1 h a a_mem) zone mem
  simp only [decide_eq_true_eq, not_and] at this
  exact this cls (Setoid.symm eq)

/-! ## Step 3b: the cut -/

theorem cut_eq_some {zone : Zone} {QNAME cut : Name}
    (h : ((ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name) = some cut) :
    Zone.IsCut zone cut ∧ IsSubdomain QNAME cut := by
  have holds := List.find?_some h
  simp only [decide_eq_true_eq] at holds
  exact ⟨holds, isSubdomain_of_mem_ancestors (List.mem_reverse.1 (List.mem_of_find?_eq_some h))⟩

/-- If step 3b finds no cut, the zone is authoritative for the name. -/
theorem cut_eq_none {zone : Zone} {QNAME : Name} (sub : IsSubdomain QNAME zone.origin)
    (h : ((ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name) = none) :
    Zone.IsAuthoritativeFor zone QNAME := by
  refine Zone.isAuthoritativeFor_iff.2 ⟨sub, fun c cut below => ?_⟩
  obtain ⟨a, mem, eq⟩ := exists_mem_ancestors below
  have := List.find?_eq_none.1 h a (List.mem_reverse.2 mem)
  simp only [decide_eq_true_eq] at this
  exact this (cut.congr (Setoid.symm eq))

/-! ## Steps 3a and 3c: the records for the name -/

/-- The closest encloser that step 3c finds is the one of RFC 4592, 3.3.1. -/
theorem isClosestEncloser_of_find {zone : Zone} {QNAME encloser : Name}
    (h : ((ancestors QNAME).find? fun name => Zone.Exists zone name) = some encloser) :
    Zone.IsClosestEncloser zone QNAME encloser := by
  have holds := List.find?_some h
  simp only [decide_eq_true_eq] at holds
  obtain ⟨_, before, after, split, none⟩ := List.find?_eq_some_iff_append.1 h
  refine ⟨isSubdomain_of_mem_ancestors (List.mem_of_find?_eq_some h), holds, fun other sub present => ?_⟩
  obtain ⟨a, mem, eq⟩ := exists_mem_ancestors sub
  have split' := ancestors_split split
  rw [split, List.mem_append, List.mem_cons] at mem
  rcases mem with early | rfl | late
  · have := none a early
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at this
    exact absurd ((Zone.exists_congr eq).2 present) this
  · exact IsSubdomain.of_equiv eq
  · exact (split'.2 a late).congr_right eq

/-- If step 3c finds no closest encloser, there is none. -/
theorem not_isClosestEncloser_of_find {zone : Zone} {QNAME : Name}
    (h : ((ancestors QNAME).find? fun name => Zone.Exists zone name) = none) (encloser : Name) :
    ¬ Zone.IsClosestEncloser zone QNAME encloser := by
  rintro ⟨sub, present, -⟩
  obtain ⟨a, mem, eq⟩ := exists_mem_ancestors sub
  have := List.find?_eq_none.1 h a mem
  simp only [decide_eq_true_eq] at this
  exact this ((Zone.exists_congr eq).2 present)

/-- The source of synthesis that step 3c computes is the one of RFC 4592, 3.3.1. -/
theorem sourceOfSynthesis_eq_some {zone : Zone} {QNAME : Name} {source : List (List UInt8)}
    (h : sourceOfSynthesis zone QNAME = some source) (name : Name) :
    Zone.IsSourceOfSynthesis zone QNAME name ↔ Rfc4343.foldName name = source := by
  simp only [sourceOfSynthesis, Option.map_eq_some_iff] at h
  obtain ⟨encloser, found, rfl⟩ := h
  have closest := isClosestEncloser_of_find found
  constructor
  · rintro ⟨other, closest', eq⟩
    rw [eq, equiv_iff.1 (Zone.IsClosestEncloser.unique closest' closest)]
  · exact fun eq => ⟨encloser, closest, eq⟩

theorem sourceOfSynthesis_eq_none {zone : Zone} {QNAME : Name} (h : sourceOfSynthesis zone QNAME = none)
    (name : Name) : ¬ Zone.IsSourceOfSynthesis zone QNAME name := by
  simp only [sourceOfSynthesis, Option.map_eq_none_iff] at h
  rintro ⟨encloser, closest, -⟩
  exact not_isClosestEncloser_of_find h encloser closest

/-! ## Step 3c: the DNAME record at the last label matched (RFC 6672, 3.2) -/

/-- The DNAME record that step 3c finds is a DNAME record of the zone above QNAME. -/
theorem redirection_eq_some {zone : Zone} {QNAME : Name} {dname : RR} (h : redirection zone QNAME = some dname) :
    dname ∈ zone.RRs ∧ dname.TYPE = .DNAME ∧ Rfc6672.IsBelow QNAME dname.NAME := by
  unfold redirection at h
  split at h
  · cases h
  · next missing =>
    obtain ⟨encloser, found, h⟩ := Option.bind_eq_some_iff.1 h
    have holds := List.find?_some h
    simp only [decide_eq_true_eq] at holds
    have closest := isClosestEncloser_of_find found
    refine ⟨List.mem_of_find?_eq_some h, holds.1, closest.1.congr_right (Setoid.symm holds.2), fun eq => ?_⟩
    exact missing ((Zone.exists_congr (Setoid.trans eq holds.2)).2 closest.2.1)

/--
If step 3c finds no DNAME record, no DNAME record of the zone is above QNAME: nothing exists below the owner of
a DNAME record, so the owner would be the last label matched.
-/
theorem redirection_eq_none {zone : Zone} (wf : Zone.WellFormed zone) (nothing : Rfc6672.NothingBelow zone.RRs)
    {QNAME : Name} (h : redirection zone QNAME = none) {dname : RR} (mem : dname ∈ zone.RRs)
    (type : dname.TYPE = .DNAME) : ¬ Rfc6672.IsBelow QNAME dname.NAME := by
  intro below
  have missing := below_not_exists nothing mem type below
  have present : Zone.Exists zone dname.NAME :=
    ⟨(dname_authoritative wf mem type).1, dname, mem, IsSubdomain.refl _⟩
  unfold redirection at h
  simp only [missing, ↓reduceIte] at h
  cases found : (ancestors QNAME).find? fun name => Zone.Exists zone name with
  | none =>
    obtain ⟨a, a_mem, eq⟩ := exists_mem_ancestors below.1
    have := List.find?_eq_none.1 found a a_mem
    simp only [decide_eq_true_eq] at this
    exact this ((Zone.exists_congr eq).2 present)
  | some encloser =>
    rw [found, Option.bind_some] at h
    have closest := isClosestEncloser_of_find found
    have above : IsSubdomain encloser dname.NAME := closest.2.2 dname.NAME below.1 present
    by_cases same : encloser ≈ dname.NAME
    · have := List.find?_eq_none.1 h dname mem
      simp [type, Setoid.symm same] at this
    · obtain ⟨-, rr, rr_mem, sub⟩ := closest.2.1
      exact nothing dname mem type rr rr_mem (Rfc6672.IsBelow.of_subdomain sub ⟨above, same⟩)

/-- If step 3c finds no DNAME record, the zone synthesizes no CNAME record for QNAME. -/
theorem not_synthesizes_of_redirection {zone : Zone} (wf : Zone.WellFormed zone)
    (nothing : Rfc6672.NothingBelow zone.RRs) {QNAME : Name} (h : redirection zone QNAME = none) (rr : RR) :
    ¬ Zone.Synthesizes zone QNAME rr := by
  intro synthesizes
  obtain ⟨-, dname, mem, -, -, -, -, type, below⟩ := synthesizes.spec
  exact redirection_eq_none wf nothing h mem type below

/-- A record with another owner: what step 3c does to a record of the source of synthesis. -/
def renamed (rr : RR) (name : Name) : RR := { rr with NAME := name }

/--
The records that steps 3a and 3c take for a name: those at the node if the name exists, and else those at the
source of synthesis, with the name as owner. It is `none` if the name does not exist and nothing is at or below
the source of synthesis, which is a name error.
-/
def dataFor (zone : Zone) (QNAME : Name) : Option (List RR) :=
  if Zone.Exists zone QNAME then
    some (zone.RRs.filter fun rr => rr.NAME ≈ QNAME)
  else
    (sourceOfSynthesis zone QNAME).bind fun source =>
      if zone.RRs.any fun rr => source <:+ Rfc4343.foldName rr.NAME then
        some ((zone.RRs.filter fun rr => Rfc4343.foldName rr.NAME = source).map ({ · with NAME := QNAME }))
      else none

/-- Each record that steps 3a and 3c take is one that the zone gives for the name, with an owner that matches. -/
theorem gives_of_mem_dataFor {zone : Zone} {QNAME : Name} {data : List RR} (h : dataFor zone QNAME = some data)
    {rr : RR} (mem : rr ∈ data) :
    rr.NAME ≈ QNAME ∧ ∃ rr0, Zone.Gives zone QNAME rr0 ∧ rr = renamed rr0 rr.NAME := by
  unfold dataFor at h
  split at h
  · cases h
    simp only [List.mem_filter, decide_eq_true_eq] at mem
    exact ⟨mem.2, rr, .inl ⟨mem.1, .inl mem.2⟩, rfl⟩
  · next missing =>
    obtain ⟨source, source_eq, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at mem
      obtain ⟨rr0, ⟨mem0, at_source⟩, rfl⟩ := mem
      exact ⟨Setoid.refl _, rr0,
        .inl ⟨mem0, .inr ⟨missing, (sourceOfSynthesis_eq_some source_eq _).2 at_source⟩⟩, rfl⟩
    · cases h

/-- Each record that the zone holds for a name of its domain is among those that steps 3a and 3c take. -/
theorem mem_dataFor_of_gives {zone : Zone} {QNAME : Name} (sub : IsSubdomain QNAME zone.origin) {rr0 : RR}
    (gives : Zone.Holds zone QNAME rr0) :
    ∃ data, dataFor zone QNAME = some data ∧ ∃ rr ∈ data, rr = renamed rr0 rr.NAME := by
  unfold dataFor
  obtain ⟨mem0, at_name | ⟨missing, source⟩⟩ := gives
  · have present : Zone.Exists zone QNAME := ⟨sub, rr0, mem0, IsSubdomain.of_equiv at_name⟩
    simp only [present, ↓reduceIte]
    exact ⟨_, rfl, rr0, by simp [mem0, at_name], rfl⟩
  · simp only [missing, ↓reduceIte]
    cases source_eq : sourceOfSynthesis zone QNAME with
    | none => exact absurd source (sourceOfSynthesis_eq_none source_eq _)
    | some s =>
      have at_source := (sourceOfSynthesis_eq_some source_eq _).1 source
      have any : (zone.RRs.any fun rr => s <:+ Rfc4343.foldName rr.NAME) = true :=
        List.any_eq_true.2 ⟨rr0, mem0, by simp [at_source]⟩
      simp only [Option.bind_some, any, ite_true]
      exact ⟨_, rfl, renamed rr0 QNAME, List.mem_map.2 ⟨rr0, by simp [mem0, at_source], rfl⟩, rfl⟩

/-! ## The whole of steps 2 to 4 -/

theorem renamed_type (rr : RR) (name : Name) : (renamed rr name).TYPE = rr.TYPE := rfl

theorem renamed_cname (rr : RR) (name : Name) : CNAME? (renamed rr name) = CNAME? rr := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> rfl

theorem renamed_address (rr : RR) (name : Name) : (renamed rr name).address? = rr.address? := by
  obtain ⟨_, cls, _, data⟩ := rr
  cases cls <;> cases data <;> rfl

theorem cname_of_type {rr : RR} (h : rr.TYPE = .CNAME) : ∃ target, CNAME? rr = some target := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> first | exact ⟨_, rfl⟩ | cases h

theorem rdata_of_cname {rr : RR} {target : Name} (h : CNAME? rr = some target) : rr.RDATA = .CNAME target := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> simp_all [CNAME?]

/--
The records of a type that a zone gives for a name: each record of the list is one of them, with an owner that
matches the name, and each of them is in the list.
-/
def DataAt (zone : Zone) (name : Name) (type : TYPE) (rrs : List RR) : Prop :=
  (∀ rr ∈ rrs,
      rr.NAME ≈ name ∧ rr.TYPE = type ∧ ∃ rr0, Zone.Gives zone name rr0 ∧ rr = renamed rr0 rr.NAME) ∧
    ∀ rr0, Zone.Gives zone name rr0 → rr0.TYPE = type → ∃ rr ∈ rrs, rr = renamed rr0 rr.NAME

/--
An answer section for a name that an alias led to: nothing, or the records of the type that the authoritative
zone gives for a name that is not an alias, or a CNAME record of the database followed by such a section for
the canonical name. A DNAME record of the database may come before any of these (RFC 6672, 3.1).
-/
inductive Chain (db : Database) (type : TYPE) : Name → List RR → Prop
  | nil {name} : Chain db type name []
  | data {name zone rrs} : db.IsAuthority name zone → (∀ rr0, Zone.Gives zone name rr0 → rr0.TYPE ≠ .CNAME) →
      DataAt zone name type rrs → Chain db type name rrs
  | alias {name rr target rest} : rr.NAME ≈ name → rr.CLASS = .IN → CNAME? rr = some target →
      db.IsAlias name target →
      Chain db type target rest → Chain db type name (rr :: rest)
  | dname {name rr rest zone} : zone ∈ db.zones → rr ∈ zone.RRs → rr.TYPE = .DNAME →
      Chain db type name rest → Chain db type name (rr :: rest)

theorem takeWhile_all {α} {p : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = true) → l.takeWhile p = l
  | [], _ => rfl
  | a :: l, h => by
    rw [List.takeWhile_cons, h a List.mem_cons_self]
    exact congrArg _ (takeWhile_all fun b mem => h b (List.mem_cons_of_mem _ mem))

/--
An answer section for a name stays one when it is cut before the first record that fails a test on the name and the
type of a record.
-/
theorem Chain.takeWhile {db : Database} {type : TYPE} {name : Name} {rrs : List RR} (chain : Chain db type name rrs)
    (p : RR → Bool) (respects : ∀ a b : RR, a.NAME ≈ b.NAME → a.TYPE = b.TYPE → p a = p b) :
    Chain db type name (rrs.takeWhile p) := by
  induction chain with
  | nil => exact .nil
  | @data name zone rrs authority plain data =>
    cases rrs with
    | nil => exact .nil
    | cons head rest =>
      cases keep : p head with
      | false =>
        simp only [List.takeWhile_cons, keep, Bool.false_eq_true, ↓reduceIte]
        exact .nil
      | true =>
        have all : (head :: rest).takeWhile p = head :: rest :=
          takeWhile_all fun rr mem => by
            rw [← keep]
            exact respects _ _ (Setoid.trans (data.1 rr mem).1 (Setoid.symm (data.1 head List.mem_cons_self).1))
              ((data.1 rr mem).2.1.trans (data.1 head List.mem_cons_self).2.1.symm)
        rw [all]
        exact .data authority plain data
  | @alias name rr target rest at_rr cls cname isAlias _ ih =>
    cases keep : p rr with
    | false =>
      simp only [List.takeWhile_cons, keep, Bool.false_eq_true, ↓reduceIte]
      exact .nil
    | true =>
      simp only [List.takeWhile_cons, keep, ↓reduceIte]
      exact .alias at_rr cls cname isAlias ih
  | @dname name rr rest zone zone_mem mem type _ ih =>
    cases keep : p rr with
    | false =>
      simp only [List.takeWhile_cons, keep, Bool.false_eq_true, ↓reduceIte]
      exact .nil
    | true =>
      simp only [List.takeWhile_cons, keep, ↓reduceIte]
      exact .dname zone_mem mem type ih

/-- The records without a DNAME record, where the query is not for the type DNAME, are among the records. -/
theorem once_sublist (QTYPE : TYPE) (d : RR) (rrs : List RR) :
    (if QTYPE = .DNAME then rrs else rrs.filter (· ≠ d)).Sublist rrs := by
  split
  · exact List.Sublist.refl _
  · exact List.filter_sublist

/--
An answer section for a name stays one without a DNAME record, which step 3c copies once (RFC 2181, 5.5): for a
query that is not for the type DNAME, the record is none of the data.
-/
theorem Chain.once {db : Database} {type : TYPE} {name : Name} {rrs : List RR} (chain : Chain db type name rrs)
    {d : RR} (d_type : d.TYPE = .DNAME) :
    Chain db type name (if type = .DNAME then rrs else rrs.filter (· ≠ d)) := by
  split
  · exact chain
  · next other =>
    induction chain with
    | nil => exact .nil
    | @data name zone rrs authority plain data =>
      have all : rrs.filter (· ≠ d) = rrs := List.filter_eq_self.2 fun rr mem => by
        refine decide_eq_true fun eq => other ?_
        rw [← (data.1 rr mem).2.1, eq, d_type]
      rw [all]
      exact .data authority plain data
    | @alias name rr target rest at_rr cls cname isAlias _ ih =>
      have ne : rr ≠ d := fun eq => by
        subst eq
        obtain ⟨_, _, _, data⟩ := rr
        cases data <;> simp_all [CNAME?, RR.TYPE, RDATA.TYPE]
      simp only [List.filter_cons, ne, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      exact .alias at_rr cls cname isAlias ih
    | @dname name rr rest zone zone_mem mem type _ ih =>
      by_cases eq : rr = d
      · simp only [List.filter_cons, eq, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact ih
      · simp only [List.filter_cons, eq, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        exact .dname zone_mem mem type ih

theorem no_gives_of_dataFor_none {zone : Zone} {QNAME : Name} (sub : IsSubdomain QNAME zone.origin)
    (plain : ∀ rr, ¬ Zone.Synthesizes zone QNAME rr)
    (h : dataFor zone QNAME = none) (rr0 : RR) : ¬ Zone.Gives zone QNAME rr0 := by
  rintro (gives | synthesizes)
  case inr => exact plain rr0 synthesizes
  obtain ⟨data, eq, -⟩ := mem_dataFor_of_gives sub gives
  rw [h] at eq
  cases eq

/-- A CNAME record among those that steps 3a and 3c take shows that the name is an alias. -/
theorem isAlias_of_find {db : Database} {zone : Zone} {QNAME : Name} {data : List RR} {rr : RR}
    (authority : db.IsAuthority QNAME zone) (internet : ∀ rr ∈ zone.RRs, rr.CLASS = .IN)
    (h : dataFor zone QNAME = some data) (found : data.find? (·.TYPE = .CNAME) = some rr) :
    rr.NAME ≈ QNAME ∧ rr.CLASS = .IN ∧ ∃ target, CNAME? rr = some target ∧ db.IsAlias QNAME target := by
  have type := List.find?_some found
  simp only [decide_eq_true_eq] at type
  obtain ⟨name, rr0, gives, eq⟩ := gives_of_mem_dataFor h (List.mem_of_find?_eq_some found)
  obtain ⟨target, cname⟩ := cname_of_type type
  refine ⟨name, (congrArg RR.CLASS eq).trans (gives.class internet), target, cname, zone, rr0, authority, gives, ?_⟩
  rw [eq, renamed_cname] at cname
  exact rdata_of_cname cname

/-- If no CNAME record is among those that steps 3a and 3c take, the name is no alias, and step 3 copies its data. -/
theorem dataAt_of_find_none {zone : Zone} {QNAME : Name} {data : List RR} (sub : IsSubdomain QNAME zone.origin)
    (plain : ∀ rr, ¬ Zone.Synthesizes zone QNAME rr) (h : dataFor zone QNAME = some data) (none : data.find? (·.TYPE = .CNAME) = none) (QTYPE : TYPE) :
    (∀ rr0, Zone.Gives zone QNAME rr0 → rr0.TYPE ≠ .CNAME) ∧
      DataAt zone QNAME QTYPE (data.filter (·.TYPE = QTYPE)) := by
  have complete : ∀ rr0, Zone.Gives zone QNAME rr0 → ∃ rr ∈ data, rr = renamed rr0 rr.NAME := by
    rintro rr0 (gives | synthesizes)
    case inr => exact absurd synthesizes (plain rr0)
    obtain ⟨data', eq, found⟩ := mem_dataFor_of_gives sub gives
    rw [h] at eq
    cases eq
    exact found
  refine ⟨fun rr0 gives type => ?_, fun rr mem => ?_, fun rr0 gives type => ?_⟩
  · obtain ⟨rr, mem, eq⟩ := complete rr0 gives
    have := List.find?_eq_none.1 none rr mem
    rw [eq] at this
    simp [renamed_type, type] at this
  · simp only [List.mem_filter, decide_eq_true_eq] at mem
    obtain ⟨name, found⟩ := gives_of_mem_dataFor h mem.1
    exact ⟨name, mem.2, found⟩
  · obtain ⟨rr, mem, eq⟩ := complete rr0 gives
    refine ⟨rr, ?_, eq⟩
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨mem, by rw [eq, renamed_type, type]⟩

/--
A name for which the database has nothing: its authoritative zone gives no record for it, or it is an alias for
such a name.
-/
inductive Missing (db : Database) : Name → Prop
  | here {name zone} : db.IsAuthority name zone → (∀ rr0, ¬ Zone.Gives zone name rr0) → Missing db name
  | alias {name target} : db.IsAlias name target → Missing db target → Missing db name

/-- A name for which the database has nothing has no address. -/
theorem Missing.no_address {db : Database} (wf : db.WellFormed) {name : Name} (missing : Missing db name)
    (a : Address) : ¬ db.HasAddress name a := by
  induction missing with
  | here authority nothing =>
    intro has
    obtain ⟨rr, gives, -⟩ :=
      (wf.hasAddress_iff_gives authority (fun rr0 gives => absurd gives (nothing rr0)) a).1 has
    exact nothing rr gives
  | alias isAlias _ ih => rw [wf.hasAddress_of_alias isAlias]; exact ih

/--
What steps 2 to 4 find for a name, in the Internet class and for a type other than CNAME, whatever zones of a
well-formed database the name server holds. One of five:

- nothing with authority: a referral, or no zone above the name;
- the authoritative zone gives no record for the name: a name error;
- the name is an alias: its CNAME record, and then what is found for the canonical name. The CNAME record may be
  one that is synthesized from a DNAME record, which then comes before it (RFC 6672, 3.1). A name error is then
  that of the canonical name, for which the database has nothing (RFC 6604, 3), and so is a name that is too long;
- the name is no alias: the records of the type that the authoritative zone gives;
- a DNAME record would make the name too long (RFC 6672, 2.2): the authoritative zone gives no record for it.
-/
def Spec (db : Database) (QTYPE : TYPE) (QNAME : Name) (found : Found) : Prop :=
  (found.authoritative = false ∧ found.nameError = false ∧ found.tooLong = false ∧ found.Answer = []) ∨
  (found.authoritative = true ∧ found.nameError = true ∧ found.Answer = [] ∧
    ∃ zone, db.IsAuthority QNAME zone ∧ ∀ rr0, ¬ Zone.Gives zone QNAME rr0) ∨
  (found.authoritative = true ∧
    (found.nameError = true ∨ found.tooLong = true → ∃ target, db.IsAlias QNAME target ∧ Missing db target) ∧
    ∃ pre rr target rest, found.Answer = pre ++ rr :: rest ∧
    (∀ d ∈ pre, d.TYPE = .DNAME ∧ Rfc6672.IsBelow QNAME d.NAME ∧ d.CLASS = .IN ∧ ∃ zone ∈ db.zones, d ∈ zone.RRs) ∧
    rr.NAME ≈ QNAME ∧ rr.CLASS = .IN ∧ CNAME? rr = some target ∧ db.IsAlias QNAME target ∧
    Chain db QTYPE target rest) ∨
  (found.authoritative = true ∧ found.nameError = false ∧ found.tooLong = false ∧
    ∃ zone, db.IsAuthority QNAME zone ∧
    (∀ rr0, Zone.Gives zone QNAME rr0 → rr0.TYPE ≠ .CNAME) ∧ DataAt zone QNAME QTYPE found.Answer) ∨
  (found.authoritative = true ∧ found.nameError = false ∧ found.tooLong = true ∧
    (∃ d, found.Answer = [d] ∧ d.TYPE = .DNAME ∧ Rfc6672.IsBelow QNAME d.NAME ∧ d.CLASS = .IN ∧
      ∃ zone ∈ db.zones, d ∈ zone.RRs) ∧
    ∃ zone, db.IsAuthority QNAME zone ∧ ∀ rr0, ¬ Zone.Gives zone QNAME rr0)

/-- DNAME records of the database may come before an answer section. -/
theorem Chain.pre {db : Database} {type : TYPE} {name : Name} {rrs : List RR} (chain : Chain db type name rrs) :
    ∀ (pre : List RR), (∀ d ∈ pre, d.TYPE = .DNAME ∧ ∃ zone ∈ db.zones, d ∈ zone.RRs) →
      Chain db type name (pre ++ rrs)
  | [], _ => chain
  | d :: pre, h =>
    let ⟨type, _, zone_mem, mem⟩ := h d List.mem_cons_self
    .dname zone_mem mem type (Chain.pre chain pre fun x x_mem => h x (List.mem_cons_of_mem _ x_mem))

/-- What steps 2 to 4 find for a name is an answer section for the name. -/
theorem Spec.chain {db : Database} {QTYPE : TYPE} {QNAME : Name} {found : Found} (spec : Spec db QTYPE QNAME found) :
    Chain db QTYPE QNAME found.Answer := by
  rcases spec with ⟨-, -, -, e⟩ | ⟨-, -, e, -⟩ | ⟨-, -, pre, rr, target, rest, e, dnames, name, cls, cname, isAlias, chain⟩ |
    ⟨-, -, -, zone, authority, none, data⟩ | ⟨-, -, -, ⟨d, e, type, -, -, zone, zone_mem, mem⟩, -⟩
  · rw [e]; exact .nil
  · rw [e]; exact .nil
  · rw [e]
    exact (Chain.alias name cls cname isAlias chain).pre pre fun d mem => ⟨(dnames d mem).1, (dnames d mem).2.2.2⟩
  · exact .data authority none data
  · rw [e]; exact .dname zone_mem mem type .nil

/-- If steps 2 to 4 end in an error for a name, the database has nothing for the name. -/
theorem Spec.missing {db : Database} {QTYPE : TYPE} {QNAME : Name} {found : Found} (spec : Spec db QTYPE QNAME found)
    (error : found.nameError = true ∨ found.tooLong = true) : Missing db QNAME := by
  rcases spec with ⟨-, no, no', -⟩ | ⟨-, -, -, zone, authority, nothing⟩ | ⟨-, missing, -⟩ | ⟨-, no, no', -⟩ |
    ⟨-, -, -, -, zone, authority, nothing⟩
  · rw [no, no'] at error; simp at error
  · exact .here authority nothing
  · obtain ⟨target, isAlias, missing⟩ := missing error
    exact .alias isAlias missing
  · rw [no, no'] at error; simp at error
  · exact .here authority nothing

/-- `Spec` holds of what steps 2 to 4 find. -/
theorem search_spec {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {QTYPE : TYPE} (type : QTYPE ≠ .CNAME) (aliases : Nat)
    (QNAME : Name) : Spec db QTYPE QNAME (search zones QTYPE .IN aliases QNAME) := by
  induction aliases generalizing QNAME with
  | zero =>
    unfold search
    split
    · next zone nearest =>
      obtain ⟨mem, -, sub, -⟩ := nearestZone_eq_some nearest
      split
      · exact .inl ⟨rfl, rfl, rfl, rfl⟩
      · next no_cut =>
        have authority := wf.isAuthority (held zone mem) (cut_eq_none sub no_cut)
        have internet : ∀ rr ∈ zone.RRs, rr.CLASS = .IN := fun rr rr_mem =>
          ((wf.zone _ (held zone mem)).CLASS rr rr_mem).trans (wf.internet _ (held zone mem))
        split
        · next dname redirection =>
          obtain ⟨d_mem, d_type, below⟩ := redirection_eq_some redirection
          cases redirected : Rfc6672.redirected QNAME dname with
          | none =>
            exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl,
              ⟨dname, rfl, d_type, below, internet dname d_mem, zone, held zone mem, d_mem⟩, zone, authority,
              gives_nothing_of_tooLong (wf.zone _ (held zone mem)) (wf.below _ (held zone mem))
                (wf.dname _ (held zone mem)) d_mem d_type below redirected⟩)))
          | some target =>
            refine .inr (.inr (.inl ⟨rfl, by simp, [dname], Rfc6672.synthesize dname QNAME target, target, [], rfl,
              ?_, Setoid.refl _, internet dname d_mem, rfl, wf.isAlias_of_redirected (held zone mem) d_mem redirected,
              .nil⟩))
            intro d d_in
            obtain rfl := List.mem_singleton.1 d_in
            exact ⟨d_type, below, internet d d_mem, zone, held zone mem, d_mem⟩
        next redirection =>
        have plain := not_synthesizes_of_redirection (wf.zone _ (held zone mem)) (wf.below _ (held zone mem))
          redirection
        generalize data_eq : ite (Zone.Exists zone QNAME) _ _ = data
        replace data_eq : dataFor zone QNAME = data := data_eq
        cases data with
        | none => exact .inr (.inl ⟨rfl, rfl, rfl, zone, authority, no_gives_of_dataFor_none sub plain data_eq⟩)
        | some data =>
          simp only [type, ↓reduceIte]
          cases found : data.find? (·.TYPE = .CNAME) with
          | some rr =>
            obtain ⟨name, cls, target, cname, isAlias⟩ := isAlias_of_find authority internet data_eq found
            exact .inr (.inr (.inl ⟨rfl, by simp, [], rr, target, [], rfl, nofun, name, cls, cname, isAlias, .nil⟩))
          | none =>
            have copied := dataAt_of_find_none sub plain data_eq found QTYPE
            exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, zone, authority, copied.1, copied.2⟩)))
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩
  | succ aliases ih =>
    unfold search
    split
    · next zone nearest =>
      obtain ⟨mem, -, sub, -⟩ := nearestZone_eq_some nearest
      split
      · exact .inl ⟨rfl, rfl, rfl, rfl⟩
      · next no_cut =>
        have authority := wf.isAuthority (held zone mem) (cut_eq_none sub no_cut)
        have internet : ∀ rr ∈ zone.RRs, rr.CLASS = .IN := fun rr rr_mem =>
          ((wf.zone _ (held zone mem)).CLASS rr rr_mem).trans (wf.internet _ (held zone mem))
        split
        · next dname redirection =>
          obtain ⟨d_mem, d_type, below⟩ := redirection_eq_some redirection
          cases redirected : Rfc6672.redirected QNAME dname with
          | none =>
            exact .inr (.inr (.inr (.inr ⟨rfl, rfl, rfl,
              ⟨dname, rfl, d_type, below, internet dname d_mem, zone, held zone mem, d_mem⟩, zone, authority,
              gives_nothing_of_tooLong (wf.zone _ (held zone mem)) (wf.below _ (held zone mem))
                (wf.dname _ (held zone mem)) d_mem d_type below redirected⟩)))
          | some target =>
            have isAlias := wf.isAlias_of_redirected (held zone mem) d_mem redirected
            have pre : ∀ d ∈ [dname], d.TYPE = .DNAME ∧ Rfc6672.IsBelow QNAME d.NAME ∧ d.CLASS = .IN ∧
                ∃ zone ∈ db.zones, d ∈ zone.RRs := by
              intro d d_in
              obtain rfl := List.mem_singleton.1 d_in
              exact ⟨d_type, below, internet d d_mem, zone, held zone mem, d_mem⟩
            have ih' := ih target
            simp only [type, ↓reduceIte]
            split
            · refine .inr (.inr (.inl ⟨rfl, by simp, [dname], Rfc6672.synthesize dname QNAME target, target, _, rfl,
                pre, Setoid.refl _, internet dname d_mem, rfl, isAlias,
                (ih'.chain.takeWhile _ ?_).once d_type⟩))
              intro a b same_name same_type
              simp only [same_type, equiv_iff.1 same_name, equiv_iff]
            · exact .inr (.inr (.inl ⟨rfl, fun error => ⟨target, isAlias, ih'.missing error⟩,
                [dname], Rfc6672.synthesize dname QNAME target, target, _, rfl,
                pre, Setoid.refl _, internet dname d_mem, rfl, isAlias, ih'.chain.once d_type⟩))
        next redirection =>
        have plain := not_synthesizes_of_redirection (wf.zone _ (held zone mem)) (wf.below _ (held zone mem))
          redirection
        generalize data_eq : ite (Zone.Exists zone QNAME) _ _ = data
        replace data_eq : dataFor zone QNAME = data := data_eq
        cases data with
        | none => exact .inr (.inl ⟨rfl, rfl, rfl, zone, authority, no_gives_of_dataFor_none sub plain data_eq⟩)
        | some data =>
          simp only [type, ↓reduceIte]
          cases found : data.find? (·.TYPE = .CNAME) with
          | some rr =>
            obtain ⟨name, cls, target, cname, isAlias⟩ := isAlias_of_find authority internet data_eq found
            simp only [cname]
            have ih' := ih target
            split
            · refine .inr (.inr (.inl ⟨rfl, by simp, [], rr, target, _, rfl, nofun, name, cls, cname, isAlias,
                ih'.chain.takeWhile _ ?_⟩))
              intro a b same_name same_type
              simp only [same_type, equiv_iff.1 same_name, equiv_iff]
            · exact .inr (.inr (.inl ⟨rfl, fun error => ⟨target, isAlias, ih'.missing error⟩,
                [], rr, target, _, rfl, nofun, name, cls, cname, isAlias, ih'.chain⟩))
          | none =>
            have copied := dataAt_of_find_none sub plain data_eq found QTYPE
            exact .inr (.inr (.inr (.inl ⟨rfl, rfl, rfl, zone, authority, copied.1, copied.2⟩)))
    · exact .inl ⟨rfl, rfl, rfl, rfl⟩

theorem of_mem_takeWhile {α} {p : α → Bool} {w : α} : ∀ {l : List α}, w ∈ l.takeWhile p → p w = true
  | [], mem => by cases mem
  | a :: l, mem => by
    rw [List.takeWhile_cons] at mem
    cases pa : p a with
    | false => simp [pa] at mem
    | true =>
      simp only [pa, ↓reduceIte] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact pa
      · exact of_mem_takeWhile mem

/--
No CNAME record of an answer section is at the name of a CNAME record before it: the search stops where a loop of
aliases comes back to a name.
-/
theorem search_aliasOnce (zones : List Zone) {QTYPE : TYPE} (type : QTYPE ≠ .CNAME) (QCLASS : CLASS)
    (aliases : Nat) (QNAME : Name) :
    (search zones QTYPE QCLASS aliases QNAME).Answer.Pairwise fun a b => a.TYPE = .CNAME → b.TYPE = .CNAME → ¬ b.NAME ≈ a.NAME := by
  have plain (data : List RR) :
      (data.filter (·.TYPE = QTYPE)).Pairwise fun a b => a.TYPE = .CNAME → b.TYPE = .CNAME → ¬ b.NAME ≈ a.NAME := by
    refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_ (List.pairwise_of_forall fun _ _ => trivial)
    intro a b a_mem _ _ is_cname _
    exact absurd ((of_decide_eq_true (List.mem_filter.1 a_mem).2).symm.trans is_cname) type
  have first {dname : RR} (d_type : dname.TYPE = .DNAME) {rest : List RR}
      (h : rest.Pairwise fun a b => a.TYPE = .CNAME → b.TYPE = .CNAME → ¬ b.NAME ≈ a.NAME) :
      (dname :: rest).Pairwise fun a b => a.TYPE = .CNAME → b.TYPE = .CNAME → ¬ b.NAME ≈ a.NAME :=
    .cons (fun b _ is_cname => absurd (d_type.symm.trans is_cname) (by decide)) h
  induction aliases generalizing QNAME with
  | zero =>
    unfold search
    split
    · split
      · exact .nil
      · split
        · next dname redirection =>
          obtain ⟨-, d_type, -⟩ := redirection_eq_some redirection
          cases Rfc6672.redirected QNAME dname with
          | none => exact List.pairwise_singleton _ _
          | some target => exact first d_type (List.pairwise_singleton _ _)
        generalize ite (Zone.Exists _ QNAME) _ _ = data
        cases data with
        | none => exact .nil
        | some data =>
          simp only [type, ↓reduceIte]
          cases data.find? (·.TYPE = .CNAME) with
          | some rr => exact List.pairwise_singleton _ _
          | none => exact plain data
    · exact .nil
  | succ aliases ih =>
    unfold search
    split
    · split
      · exact .nil
      · split
        · next dname redirection =>
          obtain ⟨-, d_type, -⟩ := redirection_eq_some redirection
          cases Rfc6672.redirected QNAME dname with
          | none => exact List.pairwise_singleton _ _
          | some target =>
            simp only [type, ↓reduceIte]
            split
            · refine first d_type (.cons (fun b mem _ b_type at_name => ?_)
                ((ih _).sublist ((once_sublist QTYPE dname _).trans (List.takeWhile_sublist _))))
              have := of_mem_takeWhile (p := fun rr : RR => decide (¬ (rr.TYPE = .CNAME ∧ rr.NAME ≈ QNAME)))
                ((once_sublist QTYPE dname _).subset mem)
              exact of_decide_eq_true this ⟨b_type, at_name⟩
            · next never =>
              exact first d_type (.cons (fun b mem _ b_type at_name =>
                never (List.any_eq_true.2
                  ⟨b, (once_sublist QTYPE dname _).subset mem, decide_eq_true ⟨b_type, at_name⟩⟩))
                ((ih _).sublist (once_sublist QTYPE dname _)))
        generalize ite (Zone.Exists _ QNAME) _ _ = data
        cases data with
        | none => exact .nil
        | some data =>
          simp only [type, ↓reduceIte]
          cases data.find? (·.TYPE = .CNAME) with
          | some rr =>
            dsimp only
            split
            · split
              · exact .cons (fun b mem _ b_type at_name => of_decide_eq_true
                    (of_mem_takeWhile (p := fun x : RR => decide (¬ (x.TYPE = .CNAME ∧ x.NAME ≈ rr.NAME))) mem)
                    ⟨b_type, at_name⟩)
                  ((ih _).sublist (List.takeWhile_sublist _))
              · next never =>
                exact .cons (fun b mem _ b_type h =>
                  never (List.any_eq_true.2 ⟨b, mem, decide_eq_true ⟨b_type, h⟩⟩)) (ih _)
            · exact List.pairwise_singleton _ _
          | none => exact plain data
    · exact .nil

end DNS
