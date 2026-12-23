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

theorem Zone.Gives.congr {zone : Zone} {a b : Name} {rr : RR} (h : a ≈ b) (gives : Zone.Gives zone a rr) :
    Zone.Gives zone b rr := by
  refine ⟨gives.1, gives.2.imp (Setoid.trans · h) ?_⟩
  rintro ⟨missing, encloser, closest, source⟩
  exact ⟨fun present => missing ((Zone.exists_congr h).2 present), encloser,
    (Zone.isClosestEncloser_congr h).1 closest, source⟩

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

/-! ## The addresses of a name, from its authoritative zone -/

theorem Zone.IsClosestEncloser.unique {zone : Zone} {name a b : Name} (ha : Zone.IsClosestEncloser zone name a)
    (hb : Zone.IsClosestEncloser zone name b) : a ≈ b :=
  IsSubdomain.antisymm (ha.2.2 b hb.1 hb.2.1) (hb.2.2 a ha.1 ha.2.1)

/-- The records that a zone gives for a name are all at one name: the name itself, or its source of synthesis. -/
theorem Zone.Gives.same_owner {zone : Zone} {name : Name} {a b : RR} (sub : IsSubdomain name zone.origin)
    (ha : Zone.Gives zone name a) (hb : Zone.Gives zone name b) : a.NAME ≈ b.NAME := by
  obtain ⟨mem_a, at_a | ⟨missing_a, encloser_a, closest_a, source_a⟩⟩ := ha <;>
    obtain ⟨mem_b, at_b | ⟨missing_b, encloser_b, closest_b, source_b⟩⟩ := hb
  · exact Setoid.trans at_a (Setoid.symm at_b)
  · exact absurd ⟨sub, a, mem_a, IsSubdomain.of_equiv at_a⟩ missing_b
  · exact absurd ⟨sub, b, mem_b, IsSubdomain.of_equiv at_b⟩ missing_a
  · rw [equiv_iff, source_a, source_b, equiv_iff.1 (Zone.IsClosestEncloser.unique closest_a closest_b)]

/-- A CNAME record that a zone gives for a name is the only record that it gives for the name. -/
theorem Zone.Gives.cname_alone {zone : Zone} {name : Name} {a b : RR} (alone : CNAMEIsAlone zone.RRs)
    (sub : IsSubdomain name zone.origin) (ha : Zone.Gives zone name a) (type : a.TYPE = .CNAME)
    (hb : Zone.Gives zone name b) : b = a := by
  have mem : b ∈ zone.RRs.filter (·.NAME ≈ a.NAME) := by
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨hb.1, hb.same_owner sub ha⟩
  rw [alone a ha.1 type] at mem
  simpa using mem

theorem type_of_rdata_cname {rr : RR} {target : Name} (h : rr.RDATA = .CNAME target) : rr.TYPE = .CNAME := by
  simp [RR.TYPE, h, RDATA.TYPE]

/-- A name is an alias for at most one name. -/
theorem Database.WellFormed.alias_unique {db : Database} (wf : db.WellFormed) {name a b : Name}
    (ha : db.IsAlias name a) (hb : db.IsAlias name b) : a = b := by
  obtain ⟨zone, rr, authority, gives, data⟩ := ha
  obtain ⟨zone', rr', authority', gives', data'⟩ := hb
  obtain rfl := wf.authority_unique authority authority'
  obtain rfl := gives.cname_alone (wf.cname _ authority.1.mem) authority.2.1 (type_of_rdata_cname data) gives'
  rw [data] at data'
  cases data'
  rfl

/-- An alias has the addresses of its canonical name. -/
theorem Database.WellFormed.hasAddress_of_alias {db : Database} (wf : db.WellFormed) {name target : Name}
    (isAlias : db.IsAlias name target) (address : Address) :
    db.HasAddress name address ↔ db.HasAddress target address := by
  constructor
  · intro has
    cases has with
    | address _ _ _ none => exact absurd ⟨target, isAlias⟩ none
    | alias isAlias' has =>
      obtain rfl := wf.alias_unique isAlias isAlias'
      exact has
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
