import DNS.Lookup.Names

/-!
# Lemmas on zones, for the proof of the lookup theorem

This file is ours. It shows that the way down the delegations to a name is one line of zones, so that a name has
one zone with authority for it, and that what the zones give does not depend on the case of the letters of the
name. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS.RFC.Rfc1034

/-! ## Cuts and authority in one zone -/

theorem Zone.IsCut.congr {zone : Zone} {a b : Name} (h : a ≈ b) (cut : Zone.IsCut zone a) : Zone.IsCut zone b :=
  ⟨cut.1.congr_left h, fun eq => cut.2.1 (Setoid.trans h eq),
    cut.2.2.imp fun _ ⟨mem, type, name⟩ => ⟨mem, type, Setoid.trans name h⟩⟩

/-- The zone is authoritative for the names of its domain that no cut is at or above. -/
theorem Zone.isAuthoritativeFor_iff {zone : Zone} {name : Name} :
    Zone.IsAuthoritativeFor zone name ↔
      IsSubdomain name zone.origin ∧ ∀ cut, Zone.IsCut zone cut → ¬ IsSubdomain name cut := by
  constructor
  · rintro ⟨sub, none⟩
    refine ⟨sub, fun c cut below => none ?_⟩
    obtain ⟨rr, mem, -, eq⟩ := cut.2.2
    exact ⟨rr, mem, cut.congr (Setoid.symm eq), below.congr_right (Setoid.symm eq)⟩
  · rintro ⟨sub, none⟩
    exact ⟨sub, fun ⟨rr, _, cut, below⟩ => none _ cut below⟩

theorem Zone.IsAuthoritativeFor.congr {zone : Zone} {a b : Name} (h : a ≈ b)
    (authority : Zone.IsAuthoritativeFor zone a) : Zone.IsAuthoritativeFor zone b := by
  rw [Zone.isAuthoritativeFor_iff] at *
  exact ⟨authority.1.congr_left h, fun c cut below => authority.2 c cut (below.congr_left (Setoid.symm h))⟩

/-- No cut of a well-formed zone is below another: the NS records below the top are at the bottom of the zone. -/
theorem Zone.WellFormed.cut_top {zone : Zone} (wf : Zone.WellFormed zone) {a b : Name} (ca : Zone.IsCut zone a)
    (cb : Zone.IsCut zone b) (ab : IsSubdomain a b) : a ≈ b := by
  obtain ⟨rr, mem, type, eq⟩ := ca.2.2
  obtain ⟨rb, memb, -, eqb⟩ := cb.2.2
  rcases wf.parts rr mem with authority | ⟨-, -, top⟩ | ⟨ns, -, address, -⟩
  · exact absurd ⟨rr, mem, ca.congr (Setoid.symm eq), IsSubdomain.refl _⟩ authority.2
  · have := top rb memb (cb.congr (Setoid.symm eqb))
      (((IsSubdomain.of_equiv eq).trans ab).congr_right (Setoid.symm eqb))
    exact Setoid.trans (Setoid.symm eq) (Setoid.trans this eqb)
  · rcases address with h | h <;> rw [type] at h <;> cases h

end DNS.RFC.Rfc1034

namespace DNS
open RFC Rfc1034 Rfc4592

/-! ## The way down the delegations -/

theorem Database.Reaches.mem {db : Database} {name : Name} {zone : Zone} (h : db.Reaches name zone) :
    zone ∈ db.zones := by
  cases h <;> assumption

/-- A name is in the domain of each zone on the way down to it. -/
theorem Database.Reaches.subdomain {db : Database} {name : Name} {zone : Zone} (h : db.Reaches name zone) :
    IsSubdomain name zone.origin := by
  cases h with
  | root _ top => exact (IsSubdomain.root name).congr_right (Setoid.symm top)
  | cut _ _ below _ eq => exact below.congr_right (Setoid.symm eq)

/-- The way down to a zone is on the way down to every name of its domain. -/
theorem Database.Reaches.of_subdomain {db : Database} {name other : Name} {zone : Zone} (h : db.Reaches name zone)
    (sub : IsSubdomain other zone.origin) : db.Reaches other zone := by
  induction h with
  | root mem top => exact .root mem top
  | cut _ cut below mem eq ih =>
    exact .cut (ih ((sub.congr_right eq).trans cut.1)) cut (sub.congr_right eq) mem eq

theorem Database.Reaches.congr {db : Database} {a b : Name} {zone : Zone} (h : a ≈ b) (reaches : db.Reaches a zone) :
    db.Reaches b zone :=
  reaches.of_subdomain (reaches.subdomain.congr_left h)

/-- Every zone whose domain a name is in is on the way down to the name. -/
theorem Database.WellFormed.reaches {db : Database} (wf : db.WellFormed) {name : Name} {zone : Zone}
    (mem : zone ∈ db.zones) (sub : IsSubdomain name zone.origin) : db.Reaches name zone :=
  (wf.delegated zone mem).of_subdomain sub

/--
Of two zones whose domains are one in the other, the upper one has a cut at or above the top of the lower one:
no zone hangs between a zone and its cut.
-/
theorem Database.WellFormed.cut_above {db : Database} (wf : db.WellFormed) {name : Name} {lower upper : Zone}
    (reaches : db.Reaches name lower) (mem : upper ∈ db.zones) (sub : IsSubdomain lower.origin upper.origin)
    (ne : ¬ lower.origin ≈ upper.origin) : ∃ cut, Zone.IsCut upper cut ∧ IsSubdomain lower.origin cut := by
  generalize hk : lower.origin.labels.length = k
  induction k using Nat.strongRecOn generalizing name lower upper with
  | _ k ih =>
    cases reaches with
    | root _ top =>
      exact absurd (IsSubdomain.antisymm sub ((IsSubdomain.root _).congr_right (Setoid.symm top))) ne
    | @cut parent _ c to_parent cut below _ eq =>
      have sub_parent : IsSubdomain lower.origin parent.origin := (IsSubdomain.of_equiv eq).trans cut.1
      have ne_parent : ¬ lower.origin ≈ parent.origin := fun h => cut.2.1 (Setoid.trans (Setoid.symm eq) h)
      have lt_parent := sub_parent.length_lt ne_parent
      rcases IsSubdomain.total sub_parent sub with above | between
      · by_cases same : parent.origin ≈ upper.origin
        · obtain rfl := wf.unique _ to_parent.mem _ mem same
          exact ⟨c, cut, IsSubdomain.of_equiv eq⟩
        · obtain ⟨c', cut', below'⟩ := ih _ (hk ▸ lt_parent) to_parent mem above same rfl
          exact ⟨c', cut', sub_parent.trans below'⟩
      · by_cases same : upper.origin ≈ parent.origin
        · obtain rfl := wf.unique _ mem _ to_parent.mem same
          exact ⟨c, cut, IsSubdomain.of_equiv eq⟩
        · obtain ⟨c', cut', below'⟩ :=
            ih _ (hk ▸ sub.length_lt ne) (wf.delegated _ mem) to_parent.mem between same rfl
          have same_cut : c ≈ c' := (wf.zone _ to_parent.mem).cut_top cut cut'
            (((IsSubdomain.of_equiv (Setoid.symm eq)).trans sub).trans below')
          exact absurd (IsSubdomain.antisymm sub
            ((below'.congr_right (Setoid.symm same_cut)).congr_right (Setoid.symm eq))) ne

/-- A zone of the database that is authoritative for a name is the authority for it. -/
theorem Database.WellFormed.isAuthority {db : Database} (wf : db.WellFormed) {name : Name} {zone : Zone}
    (mem : zone ∈ db.zones) (authority : Zone.IsAuthoritativeFor zone name) : db.IsAuthority name zone :=
  ⟨wf.reaches mem authority.1, authority⟩

/-- A name has at most one zone with authority for it. -/
theorem Database.WellFormed.authority_unique {db : Database} (wf : db.WellFormed) {name : Name} {a b : Zone}
    (ha : db.IsAuthority name a) (hb : db.IsAuthority name b) : a = b := by
  have key : ∀ {a b : Zone}, db.IsAuthority name a → db.IsAuthority name b → IsSubdomain a.origin b.origin →
      a = b := by
    intro a b ha hb sub
    by_cases same : a.origin ≈ b.origin
    · exact wf.unique _ ha.1.mem _ hb.1.mem same
    · obtain ⟨c, cut, below⟩ := wf.cut_above ha.1 hb.1.mem sub same
      exact absurd (ha.1.subdomain.trans below) ((Zone.isAuthoritativeFor_iff.1 hb.2).2 c cut)
  rcases IsSubdomain.total ha.1.subdomain hb.1.subdomain with sub | sub
  · exact key ha hb sub
  · exact (key hb ha sub).symm

theorem Database.IsAuthority.congr {db : Database} {a b : Name} {zone : Zone} (h : a ≈ b)
    (authority : db.IsAuthority a zone) : db.IsAuthority b zone :=
  ⟨authority.1.congr h, authority.2.congr h⟩

/-! ## What the zones give does not depend on the case of the name -/

theorem Zone.exists_congr {zone : Zone} {a b : Name} (h : a ≈ b) : Zone.Exists zone a ↔ Zone.Exists zone b := by
  unfold Zone.Exists IsSubdomain
  rw [equiv_iff.1 h]

theorem Zone.isClosestEncloser_congr {zone : Zone} {a b encloser : Name} (h : a ≈ b) :
    Zone.IsClosestEncloser zone a encloser ↔ Zone.IsClosestEncloser zone b encloser := by
  unfold Zone.IsClosestEncloser IsSubdomain
  rw [equiv_iff.1 h]

theorem Zone.Holds.congr {zone : Zone} {a b : Name} {rr : RR} (h : a ≈ b) (holds : Zone.Holds zone a rr) :
    Zone.Holds zone b rr := by
  refine ⟨holds.1, holds.2.imp (Setoid.trans · h) ?_⟩
  rintro ⟨missing, encloser, closest, source⟩
  exact ⟨fun present => missing ((Zone.exists_congr h).2 present), encloser,
    (Zone.isClosestEncloser_congr h).1 closest, source⟩

theorem Zone.Gives.congr {zone : Zone} {a b : Name} {rr : RR} (h : a ≈ b) (gives : Zone.Gives zone a rr) :
    Zone.Gives zone b rr :=
  gives.imp (·.congr h) fun ⟨at_name, synthesized⟩ => ⟨Setoid.trans at_name h, synthesized⟩

theorem Database.IsAlias.congr {db : Database} {a b target : Name} (h : a ≈ b) (alias : db.IsAlias a target) :
    db.IsAlias b target := by
  obtain ⟨zone, rr, authority, gives, data⟩ := alias
  exact ⟨zone, rr, authority.congr h, gives.congr h, data⟩

theorem Database.HasAddress.congr {db : Database} {a b : Name} {address : Address} (h : a ≈ b)
    (has : db.HasAddress a address) : db.HasAddress b address := by
  cases has with
  | address authority gives eq none =>
    exact .address (authority.congr h) (gives.congr h) eq
      fun ⟨target, isAlias⟩ => none ⟨target, isAlias.congr (Setoid.symm h)⟩
  | alias isAlias has => exact .alias (isAlias.congr h) has

/-! ## The names below a DNAME record (RFC 6672) -/

open Rfc6672

/-- A DNAME record is in the authoritative data of its zone: it is no NS record of a cut, and no glue. -/
theorem dname_authoritative {zone : Zone} (wf : Zone.WellFormed zone) {dname : RR} (mem : dname ∈ zone.RRs)
    (type : dname.TYPE = .DNAME) : Zone.IsAuthoritativeFor zone dname.NAME := by
  rcases wf.parts dname mem with authority | ⟨ns, -, -⟩ | ⟨ns, -, address, -⟩
  · exact authority
  · rw [type] at ns
    cases ns
  · rcases address with h | h <;> rw [type] at h <;> cases h

/-- The zone of a DNAME record is authoritative for the names below its owner: no cut is below it. -/
theorem below_authoritative {zone : Zone} (wf : Zone.WellFormed zone) (nothing : NothingBelow zone.RRs) {dname : RR}
    (mem : dname ∈ zone.RRs) (type : dname.TYPE = .DNAME) {name : Name} (below : IsBelow name dname.NAME) :
    Zone.IsAuthoritativeFor zone name := by
  have authority := dname_authoritative wf mem type
  rw [Zone.isAuthoritativeFor_iff] at authority ⊢
  refine ⟨below.1.trans authority.1, fun c cut sub => ?_⟩
  obtain ⟨ns, ns_mem, -, at_c⟩ := cut.2.2
  rcases IsBelow.total sub below.1 with same | under | over
  · exact authority.2 c cut (IsSubdomain.of_equiv (Setoid.symm same))
  · exact nothing dname mem type ns ns_mem (under.congr_left (Setoid.symm at_c))
  · exact authority.2 c cut over.1

/-- No name below the owner of a DNAME record exists in the zone. -/
theorem below_not_exists {zone : Zone} (nothing : NothingBelow zone.RRs) {dname : RR} (mem : dname ∈ zone.RRs)
    (type : dname.TYPE = .DNAME) {name : Name} (below : IsBelow name dname.NAME) : ¬ Zone.Exists zone name := by
  rintro ⟨-, rr, rr_mem, sub⟩
  exact nothing dname mem type rr rr_mem (below.of_subdomain sub)

/-- The zone holds no record for a name below the owner of a DNAME record: none at the name, and none at a wildcard. -/
theorem below_not_holds {zone : Zone} (wf : Zone.WellFormed zone) (nothing : NothingBelow zone.RRs) {dname : RR}
    (mem : dname ∈ zone.RRs) (type : dname.TYPE = .DNAME) {name : Name} (below : IsBelow name dname.NAME) (rr : RR) :
    ¬ Zone.Holds zone name rr := by
  rintro ⟨rr_mem, at_name | ⟨-, encloser, closest, source⟩⟩
  · exact nothing dname mem type rr rr_mem (below.congr_left (Setoid.symm at_name))
  · have present : Zone.Exists zone dname.NAME :=
      ⟨(dname_authoritative wf mem type).1, dname, mem, IsSubdomain.refl _⟩
    have above : IsSubdomain encloser dname.NAME := closest.2.2 dname.NAME below.1 present
    have longer : rr.NAME.labels.length = encloser.labels.length + 1 := by
      simpa [Rfc4343.foldName] using congrArg List.length source
    refine nothing dname mem type rr rr_mem ⟨?_, fun eq => ?_⟩
    · unfold IsSubdomain at above ⊢
      rw [source]
      exact above.trans (List.suffix_cons _ _)
    · have := length_eq_of_equiv eq
      have := above.length_le
      omega

/-- A record that is synthesized for a name: a CNAME record, from a DNAME record of the zone above the name. -/
theorem Zone.Synthesizes.spec {zone : Zone} {name : Name} {rr : RR} (h : Zone.Synthesizes zone name rr) :
    rr.NAME ≈ name ∧ ∃ dname ∈ zone.RRs, ∃ target, redirected rr.NAME dname = some target ∧
      rr.RDATA = .CNAME target ∧ rr.CLASS = dname.CLASS ∧ dname.TYPE = .DNAME ∧ IsBelow name dname.NAME := by
  obtain ⟨at_name, dname, mem, synthesized⟩ := h
  obtain ⟨target, redirected, eq⟩ := synthesized_eq_some synthesized
  obtain ⟨type, below, -⟩ := redirected_eq_some redirected
  exact ⟨at_name, dname, mem, target, redirected, by rw [eq]; rfl, by rw [eq]; rfl, type, below.congr_left at_name⟩

/-- A record that a zone gives and that is no CNAME record is one that the zone holds. -/
theorem Zone.Gives.holds {zone : Zone} {name : Name} {rr : RR} (gives : Zone.Gives zone name rr)
    (type : rr.TYPE ≠ .CNAME) : Zone.Holds zone name rr := by
  rcases gives with holds | synthesizes
  · exact holds
  · obtain ⟨-, -, -, target, -, data, -⟩ := synthesizes.spec
    exact absurd (by simp [RR.TYPE, data, RDATA.TYPE]) type

/-- A record that a zone gives is of the class of the zone's records. -/
theorem Zone.Gives.class {zone : Zone} {name : Name} {rr : RR} (gives : Zone.Gives zone name rr) {c : DNS.CLASS}
    (all : ∀ rr ∈ zone.RRs, rr.CLASS = c) : rr.CLASS = c := by
  rcases gives with holds | synthesizes
  · exact all rr holds.1
  · obtain ⟨-, dname, mem, -, -, -, cls, -⟩ := synthesizes.spec
    exact cls.trans (all dname mem)

/-- The zone gives a CNAME record for each name that a DNAME record of the zone redirects. -/
theorem gives_of_redirected {zone : Zone} {dname : RR} (mem : dname ∈ zone.RRs) {name target : Name}
    (h : redirected name dname = some target) :
    Zone.Gives zone name (synthesize dname name target) ∧
      (synthesize dname name target).RDATA = .CNAME target :=
  ⟨.inr ⟨Setoid.refl _, dname, mem, by simp [synthesized, synthesize, h]⟩, rfl⟩

/-- A name that a DNAME record of the database redirects is an alias for the name of the substitution. -/
theorem Database.WellFormed.isAlias_of_redirected {db : Database} (wf : db.WellFormed) {zone : Zone}
    (zone_mem : zone ∈ db.zones) {dname : RR} (mem : dname ∈ zone.RRs) {name target : Name}
    (h : redirected name dname = some target) : db.IsAlias name target := by
  obtain ⟨type, below, -⟩ := redirected_eq_some h
  have authority := below_authoritative (wf.zone _ zone_mem) (wf.below _ zone_mem) mem type below
  exact ⟨zone, _, wf.isAuthority zone_mem authority, (gives_of_redirected mem h).1, (gives_of_redirected mem h).2⟩

/--
A name below the owner of a DNAME record that the record does not redirect, because the name would be too long:
its zone gives nothing for it.
-/
theorem gives_nothing_of_tooLong {zone : Zone} (wf : Zone.WellFormed zone) (nothing : NothingBelow zone.RRs)
    (single : DNAMEIsSingle zone.RRs) {dname : RR} (mem : dname ∈ zone.RRs) (type : dname.TYPE = .DNAME)
    {name : Name} (below : IsBelow name dname.NAME) (tooLong : redirected name dname = none) (rr : RR) :
    ¬ Zone.Gives zone name rr := by
  rintro (holds | synthesizes)
  · exact below_not_holds wf nothing mem type below rr holds
  · obtain ⟨at_name, other, other_mem, target, redirected, -, -, type', below'⟩ := synthesizes.spec
    have same : other = dname := by
      rcases IsBelow.total below'.1 below.1 with eq | under | over
      · exact single other other_mem dname mem type' type eq
      · exact absurd under (nothing dname mem type other other_mem)
      · exact absurd over (nothing other other_mem type' dname mem)
    subst same
    obtain ⟨_, again, -⟩ := redirected_congr at_name redirected
    rw [tooLong] at again
    cases again

/-! ## The addresses of a name, from its authoritative zone -/

theorem Zone.IsClosestEncloser.unique {zone : Zone} {name a b : Name} (ha : Zone.IsClosestEncloser zone name a)
    (hb : Zone.IsClosestEncloser zone name b) : a ≈ b :=
  IsSubdomain.antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

/-- The records that a zone holds for a name are all at one name: the name itself, or its source of synthesis. -/
theorem Zone.Holds.same_owner {zone : Zone} {name : Name} {a b : RR} (sub : IsSubdomain name zone.origin)
    (ha : Zone.Holds zone name a) (hb : Zone.Holds zone name b) : a.NAME ≈ b.NAME := by
  obtain ⟨mem_a, at_a | ⟨missing_a, encloser_a, closest_a, source_a⟩⟩ := ha <;>
    obtain ⟨mem_b, at_b | ⟨missing_b, encloser_b, closest_b, source_b⟩⟩ := hb
  · exact Setoid.trans at_a (Setoid.symm at_b)
  · exact absurd ⟨sub, a, mem_a, IsSubdomain.of_equiv at_a⟩ missing_b
  · exact absurd ⟨sub, b, mem_b, IsSubdomain.of_equiv at_b⟩ missing_a
  · rw [equiv_iff, source_a, source_b, equiv_iff.1 (Zone.IsClosestEncloser.unique closest_a closest_b)]

/-- A CNAME record that a zone holds for a name is the only record that it holds for the name. -/
theorem Zone.Holds.cname_alone {zone : Zone} {name : Name} {a b : RR} (alone : CNAMEIsAlone zone.RRs)
    (sub : IsSubdomain name zone.origin) (ha : Zone.Holds zone name a) (type : a.TYPE = .CNAME)
    (hb : Zone.Holds zone name b) : b = a := by
  have mem : b ∈ zone.RRs.filter (·.NAME ≈ a.NAME) := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨hb.1, hb.same_owner sub ha⟩
  rw [alone a ha.1 type] at mem
  simpa using mem

theorem type_of_rdata_cname {rr : RR} {target : Name} (h : rr.RDATA = .CNAME target) : rr.TYPE = .CNAME := by
  simp [RR.TYPE, h, RDATA.TYPE]

/--
A name is an alias for one name. The case of its letters is not determined where a DNAME record redirects the name:
the canonical name keeps the case in which the name is written.
-/
theorem Database.WellFormed.alias_unique {db : Database} (wf : db.WellFormed) {name a b : Name}
    (ha : db.IsAlias name a) (hb : db.IsAlias name b) : a ≈ b := by
  obtain ⟨zone, rr, authority, gives, data⟩ := ha
  obtain ⟨zone', rr', authority', gives', data'⟩ := hb
  obtain rfl := wf.authority_unique authority authority'
  have zone_mem := authority.1.mem
  rcases gives with holds | synthesizes <;> rcases gives' with holds' | synthesizes'
  · obtain rfl := holds.cname_alone (wf.cname _ zone_mem) authority.2.1 (type_of_rdata_cname data) holds'
    rw [data] at data'
    cases data'
    exact Setoid.refl _
  · obtain ⟨-, dname, mem, -, -, -, -, type, below⟩ := synthesizes'.spec
    exact absurd holds (below_not_holds (wf.zone _ zone_mem) (wf.below _ zone_mem) mem type below rr)
  · obtain ⟨-, dname, mem, -, -, -, -, type, below⟩ := synthesizes.spec
    exact absurd holds' (below_not_holds (wf.zone _ zone_mem) (wf.below _ zone_mem) mem type below rr')
  · obtain ⟨at_name, dname, mem, target, redirected, cname, -, type, below⟩ := synthesizes.spec
    obtain ⟨at_name', dname', mem', target', redirected', cname', -, type', below'⟩ := synthesizes'.spec
    have same : dname = dname' := by
      rcases IsBelow.total below.1 below'.1 with eq | under | over
      · exact wf.dname _ zone_mem dname mem dname' mem' type type' eq
      · exact absurd under (wf.below _ zone_mem dname' mem' type' dname mem)
      · exact absurd over (wf.below _ zone_mem dname mem type dname' mem')
    subst same
    rw [data] at cname
    cases cname
    rw [data'] at cname'
    cases cname'
    obtain ⟨other, again, eq⟩ := redirected_congr (Setoid.trans at_name (Setoid.symm at_name')) redirected
    rw [redirected'] at again
    cases again
    exact eq

/-- An alias has the addresses of its canonical name. -/
theorem Database.WellFormed.hasAddress_of_alias {db : Database} (wf : db.WellFormed) {name target : Name}
    (isAlias : db.IsAlias name target) (address : Address) :
    db.HasAddress name address ↔ db.HasAddress target address := by
  constructor
  · intro has
    cases has with
    | address _ _ _ none => exact absurd ⟨target, isAlias⟩ none
    | alias isAlias' has => exact has.congr (wf.alias_unique isAlias' isAlias)
  · exact .alias isAlias

/--
A name for which the authoritative zone gives no CNAME record has the addresses in the records that this zone gives
for it.
-/
theorem Database.WellFormed.hasAddress_iff_gives {db : Database} (wf : db.WellFormed) {name : Name} {zone : Zone}
    (authority : db.IsAuthority name zone) (none : ∀ rr, Zone.Gives zone name rr → rr.TYPE ≠ .CNAME)
    (address : Address) :
    db.HasAddress name address ↔ ∃ rr, Zone.Gives zone name rr ∧ rr.address? = some address := by
  have no_alias : ¬ ∃ target, db.IsAlias name target := by
    rintro ⟨target, zone', rr, authority', gives, data⟩
    obtain rfl := wf.authority_unique authority authority'
    exact none rr gives (type_of_rdata_cname data)
  constructor
  · intro has
    cases has with
    | address authority' gives eq _ =>
      obtain rfl := wf.authority_unique authority authority'
      exact ⟨_, gives, eq⟩
    | alias isAlias _ => exact absurd ⟨_, isAlias⟩ no_alias
  · rintro ⟨rr, gives, eq⟩
    exact .address authority gives eq no_alias

end DNS
