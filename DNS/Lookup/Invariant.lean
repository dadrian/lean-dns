import DNS.Lookup.Cached
import DNS.Lookup.Levels

/-!
# What stays true of the cache, for the proof of the lookup theorem

This file is ours. It states what holds of the resolver's cache throughout a lookup (`Inv`), beyond the truth of
its answers, and shows that `request` and `ask` (RFC 1034, 5.3.3) keep it, for every limit on the work and every
choice. The proof that a lookup does not fail draws on it for the name servers that the cache gives.
`PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-! ## Small facts on records -/

theorem nsdname_of_rdata {rr : RR} {host : Name} (h : rr.RDATA = .NS host) : NSDNAME? rr = some host := by
  obtain ⟨_, _, _, data⟩ := rr
  simp only at h
  subst h
  rfl

theorem rdata_of_nsdname {rr : RR} {host : Name} (h : NSDNAME? rr = some host) : rr.RDATA = .NS host := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> simp_all [NSDNAME?]

theorem type_of_rdata_ns {rr : RR} {host : Name} (h : rr.RDATA = .NS host) : rr.TYPE = .NS := by
  simp [RR.TYPE, h, RDATA.TYPE]

theorem not_ns_of_address {rr : RR} (h : rr.address?.isSome) : rr.TYPE ≠ .NS := by
  obtain ⟨a, eq⟩ := Option.isSome_iff_exists.1 h
  rw [(type_of_address eq).1]
  cases a <;> simp [Address.TYPE]

theorem address_of_cname {rr : RR} (h : rr.TYPE = .CNAME) : rr.address? = none := by
  cases eq : rr.address? with
  | none => rfl
  | some a =>
    have := (type_of_address eq).1
    rw [h] at this
    cases a <;> simp [Address.TYPE] at this

/-- The name is that of a name server, in an NS record of the zones. -/
def Database.IsServer (db : Database) (host : Name) : Prop :=
  ∃ zone ∈ db.zones, ∃ ns ∈ zone.RRs, ns.RDATA = .NS host

theorem Database.IsServer.spelled {db : Database} {host : Name} (h : db.IsServer host) (top : Name) :
    host ∈ db.spellings top := by
  obtain ⟨zone, zone_mem, ns, ns_mem, rdata⟩ := h
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_filterMap.2 ⟨ns, db.mem_records zone_mem ns_mem, nsdname_of_rdata rdata⟩))

theorem Database.IsServer.not_alias {db : Database} (wf : db.WellFormed) {host : Name} (h : db.IsServer host) :
    ¬ ∃ target, db.IsAlias host target := by
  obtain ⟨zone, zone_mem, ns, ns_mem, rdata⟩ := h
  exact wf.server zone zone_mem ns ns_mem host rdata

/-! ## Names for which the cache has some addresses and not all -/

/-- The answers of the cache have every address of the name. -/
def Complete (db : Database) (answers : List RR) (host : Name) : Prop :=
  ∀ a, db.HasAddress host a → ∃ rr ∈ answers, rr.NAME ≈ host ∧ rr.address? = some a

/--
The answers of the cache have an address record for the name, and lack one of its addresses. This is so while a
request for the addresses of one type has succeeded and that for the other has not ended.
-/
def Half (db : Database) (answers : List RR) (host : Name) : Prop :=
  (∃ rr ∈ answers, rr.NAME ≈ host ∧ rr.address?.isSome) ∧ ¬ Complete db answers host

theorem Complete.mono {db : Database} {old new : List RR} {host : Name} (sub : ∀ rr ∈ old, rr ∈ new)
    (h : Complete db old host) : Complete db new host := fun a has =>
  let ⟨rr, mem, rest⟩ := h a has
  ⟨rr, sub rr mem, rest⟩

theorem Complete.congr {db : Database} {answers : List RR} {a b : Name} (eq : a ≈ b)
    (h : Complete db answers a) : Complete db answers b := fun address has =>
  let ⟨rr, mem, at_name, rest⟩ := h address (has.congr (Setoid.symm eq))
  ⟨rr, mem, Setoid.trans at_name eq, rest⟩

/-- A name for which more records leave the cache with some addresses and not all was so, or is in the records. -/
theorem Half.of_add {db : Database} {old more : List RR} {host : Name} (h : Half db (CACHE.add old more) host) :
    Half db old host ∨ ∃ rr ∈ more, rr.NAME ≈ host ∧ rr.address?.isSome := by
  obtain ⟨⟨rr, mem, at_name, address⟩, incomplete⟩ := h
  rcases mem_add.1 mem with mem | mem
  · exact .inl ⟨⟨rr, mem, at_name, address⟩, fun complete =>
      incomplete (complete.mono fun x x_mem => mem_add.2 (.inl x_mem))⟩
  · exact .inr ⟨rr, mem, at_name, address⟩

/-! ## The invariant -/

/--
What holds of the cache throughout a lookup of the addresses of `top`:
- its answers are true (`CacheOK`), and none is an NS record;
- neither part has a record twice, and each record is one that the zones can give;
- an NS record among the delegations is one of a cut of a zone, the delegations have all the NS records of that
  cut, and an address for each of its name servers for which the zone has one;
- if the delegations have an address for a name server, they have each address that the resolver is sure to
  learn (`Database.Offers`).
-/
structure Inv (db : Database) (top : Name) (cache : CACHE) : Prop where
  ok : CacheOK db cache.answers
  plain : ∀ rr ∈ cache.answers, rr.TYPE ≠ .NS
  nodup : cache.answers.Nodup ∧ cache.delegations.Nodup
  spelled : (∀ rr ∈ cache.answers, rr ∈ db.universe top) ∧ ∀ rr ∈ cache.delegations, rr ∈ db.universe top
  cuts : ∀ ns ∈ cache.delegations, ns.TYPE = .NS → ∃ parent ∈ db.zones, ns ∈ parent.RRs ∧
    Zone.IsCut parent ns.NAME ∧
    (∀ r ∈ parent.RRs, r.TYPE = .NS → r.NAME ≈ ns.NAME → r ∈ cache.delegations) ∧
    ∀ r ∈ parent.RRs, r.TYPE = .NS → r.NAME ≈ ns.NAME → ∀ host, r.RDATA = .NS host →
      ∀ glue ∈ parent.RRs, glue.NAME ≈ host → glue.address?.isSome →
        ∃ rr ∈ cache.delegations, rr.NAME ≈ host ∧ rr.address?.isSome
  offers : ∀ host a, db.Offers host a → (∃ rr ∈ cache.delegations, rr.NAME ≈ host ∧ rr.address?.isSome) →
    ∃ rr ∈ cache.delegations, rr.NAME ≈ host ∧ rr.address? = some a

theorem Inv.empty (db : Database) (top : Name) : Inv db top {} where
  ok := fun _ mem => absurd mem List.not_mem_nil
  plain := fun _ mem => absurd mem List.not_mem_nil
  nodup := ⟨List.nodup_nil, List.nodup_nil⟩
  spelled := ⟨fun _ mem => absurd mem List.not_mem_nil, fun _ mem => absurd mem List.not_mem_nil⟩
  cuts := fun _ mem => absurd mem List.not_mem_nil
  offers := fun _ _ _ ⟨_, mem, _⟩ => absurd mem List.not_mem_nil

/-- Steps 4a and 4c keep the invariant. -/
theorem Inv.answers {db : Database} {top : Name} {cache : CACHE} (inv : Inv db top cache) {more : List RR}
    (ok : CacheOK db more) (plain : ∀ rr ∈ more, rr.TYPE ≠ .NS) (spelled : ∀ rr ∈ more, rr ∈ db.universe top) :
    Inv db top { answers := CACHE.add cache.answers more, delegations := cache.delegations } where
  ok := inv.ok.add ok
  plain := fun rr mem => (mem_add.1 mem).elim (inv.plain rr) (plain rr)
  nodup := ⟨nodup_add inv.nodup.1, inv.nodup.2⟩
  spelled := ⟨fun rr mem => (mem_add.1 mem).elim (inv.spelled.1 rr) (spelled rr), inv.spelled.2⟩
  cuts := inv.cuts
  offers := inv.offers

/-- Step 4b keeps the invariant. -/
theorem Inv.delegation {db : Database} (wf : db.WellFormed) {top : Name} {cache : CACHE} (inv : Inv db top cache)
    {zones : List Zone} (held : ∀ zone ∈ zones, zone ∈ db.zones) {SNAME : Name} {count : Int} {rrs : List RR}
    (h : DelegationOK zones SNAME count rrs) :
    Inv db top { answers := cache.answers, delegations := CACHE.add cache.delegations rrs } := by
  obtain ⟨zone, zone_mem, cut, is_cut, -, -, members⟩ := h
  have internet : ∀ z ∈ zones, z.CLASS = .IN := fun z mem => wf.internet z (held z mem)
  refine ⟨inv.ok, inv.plain, ⟨inv.nodup.1, nodup_add inv.nodup.2⟩, ⟨inv.spelled.1, fun rr mem => ?_⟩,
    fun ns mem type => ?_, fun host a offers ⟨rr, mem, at_name, address⟩ => ?_⟩
  · rcases mem_add.1 mem with mem | mem
    · exact inv.spelled.2 rr mem
    · refine Database.mem_universe.2 (.inl ?_)
      rcases (members rr).1 mem with ⟨rr_mem, -, -⟩ | ⟨ns, -, -, -, host, -, added⟩
      · exact db.mem_records (held zone zone_mem) rr_mem
      · obtain ⟨other, other_mem, in_other⟩ := mem_addresses added
        exact db.mem_records (held other other_mem) (mem_heldBy.1 in_other).1
  · rcases mem_add.1 mem with mem | mem
    · obtain ⟨parent, parent_mem, ns_mem, parent_cut, all, glue⟩ := inv.cuts ns mem type
      refine ⟨parent, parent_mem, ns_mem, parent_cut, fun r r_mem r_type at_cut =>
        mem_add.2 (.inl (all r r_mem r_type at_cut)), fun r r_mem r_type at_cut host rdata g g_mem g_at g_address => ?_⟩
      obtain ⟨x, x_mem, rest⟩ := glue r r_mem r_type at_cut host rdata g g_mem g_at g_address
      exact ⟨x, mem_add.2 (.inl x_mem), rest⟩
    · rcases (members ns).1 mem with ⟨ns_mem, -, at_cut⟩ | ⟨_, -, -, -, host, -, added⟩
      · refine ⟨zone, held zone zone_mem, ns_mem, is_cut.congr (Setoid.symm at_cut), fun r r_mem r_type r_at =>
          mem_add.2 (.inr ((members r).2 (.inl ⟨r_mem, r_type, Setoid.trans r_at at_cut⟩))),
          fun r r_mem r_type r_at host rdata g g_mem g_at g_address => ?_⟩
        have g_held : g ∈ heldBy .IN host zone := mem_heldBy.2 ⟨g_mem, internet zone zone_mem, g_at, g_address⟩
        obtain ⟨x, x_mem⟩ := List.exists_mem_of_ne_nil _ (addresses_ne_nil zone_mem g_held)
        obtain ⟨other, -, in_other⟩ := mem_addresses x_mem
        have x_held := mem_heldBy.1 in_other
        exact ⟨x, mem_add.2 (.inr ((members x).2 (.inr ⟨r, r_mem, r_type, Setoid.trans r_at at_cut, host,
          nsdname_of_rdata rdata, x_mem⟩))), x_held.2.2.1, x_held.2.2.2⟩
      · obtain ⟨other, -, in_other⟩ := mem_addresses added
        exact absurd type (not_ns_of_address (mem_heldBy.1 in_other).2.2.2)
  · rcases mem_add.1 mem with mem | mem
    · obtain ⟨x, x_mem, rest⟩ := inv.offers host a offers ⟨rr, mem, at_name, address⟩
      exact ⟨x, mem_add.2 (.inl x_mem), rest⟩
    · rcases (members rr).1 mem with ⟨-, type, -⟩ | ⟨ns, ns_mem, ns_type, ns_at, server, nsdname, added⟩
      · exact absurd type (not_ns_of_address address)
      · obtain ⟨other, other_mem, in_other, whole⟩ := addresses_whole added
        have rr_held := mem_heldBy.1 in_other
        obtain ⟨x, x_mem, x_at, x_address⟩ :=
          offers.2 other (held other other_mem) ⟨rr, rr_held.1, at_name, address⟩
        have x_held : x ∈ heldBy .IN server other := mem_heldBy.2 ⟨x_mem, rr_held.2.1,
          Setoid.trans x_at (Setoid.trans (Setoid.symm at_name) rr_held.2.2.1), by rw [x_address]; rfl⟩
        obtain ⟨kept, kept_mem, kept_at, kept_address⟩ := whole x x_held
        exact ⟨kept, mem_add.2 (.inr ((members kept).2 (.inr ⟨ns, ns_mem, ns_type, ns_at, server, nsdname,
          kept_mem⟩))), Setoid.trans kept_at x_at, kept_address.trans x_address⟩

/-! ## The name servers that the cache gives -/

/-- The records of the Internet class that step 2 of the resolver's algorithm looks through. -/
def known (cache : CACHE) : List RR := (cache.answers ++ cache.delegations).filter (·.CLASS = .IN)

/-- The entries of SLIST for a name server: its addresses if any are known, and its name if not. -/
def entriesFor (cache : CACHE) (host : Name) : List SLIST.Entry :=
  if (((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?).isEmpty then [.server host]
  else (((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?).map .address

/--
Step 2 of the resolver's algorithm gives the name servers of SBELT, or those of the NS records that the cache has
at an ancestor of the name.
-/
theorem bestServers_spec (SBELT : List Address) (cache : CACHE) (SNAME : Name) :
    bestServers SBELT cache SNAME = { count := -1, entries := SBELT.map .address } ∨
    ∃ zone ∈ ancestors SNAME, ((known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone) ≠ [] ∧
      bestServers SBELT cache SNAME =
        { count := zone.labels.length
          entries := (((known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone).filterMap NSDNAME?).flatMap
            (entriesFor cache) } := by
  unfold bestServers
  dsimp only
  split
  · next zone NS found =>
    obtain ⟨name, mem, eq⟩ := List.exists_of_findSome?_eq_some found
    split at eq
    · cases eq
    · next some =>
      cases eq
      exact .inr ⟨zone, mem, fun nil => some (List.isEmpty_iff.2 nil), rfl⟩
  · exact .inl rfl

/-- An NS record that step 2 finds in a cache with the invariant is among the delegations. -/
theorem Inv.ns_mem {db : Database} {top : Name} {cache : CACHE} (inv : Inv db top cache) {zone : Name} {ns : RR}
    (mem : ns ∈ (known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone) :
    ns ∈ cache.delegations ∧ ns.TYPE = .NS ∧ ns.NAME ≈ zone := by
  simp only [known, List.mem_filter, List.mem_append, decide_eq_true_eq] at mem
  rcases mem.1.1 with answer | delegation
  · exact absurd mem.2.1 (inv.plain ns answer)
  · exact ⟨delegation, mem.2⟩

/-- The name servers without a known address, in the SLIST that step 2 gives, are name servers of the zones. -/
theorem Inv.servers {db : Database} {top : Name} {cache : CACHE} (inv : Inv db top cache) (SBELT : List Address)
    (SNAME : Name) (host : Name) (mem : .server host ∈ (bestServers SBELT cache SNAME).entries) :
    db.IsServer host := by
  rcases bestServers_spec SBELT cache SNAME with eq | ⟨zone, -, -, eq⟩
  · rw [eq] at mem
    obtain ⟨_, -, eq⟩ := List.mem_map.1 mem
    cases eq
  · rw [eq] at mem
    obtain ⟨server, server_mem, in_entries⟩ := List.mem_flatMap.1 mem
    obtain ⟨ns, ns_mem, nsdname⟩ := List.mem_filterMap.1 server_mem
    unfold entriesFor at in_entries
    split at in_entries
    · cases List.mem_singleton.1 in_entries
      obtain ⟨delegation, type, -⟩ := inv.ns_mem ns_mem
      obtain ⟨parent, parent_mem, in_parent, -⟩ := inv.cuts ns delegation type
      exact ⟨parent, parent_mem, ns, in_parent, rdata_of_nsdname nsdname⟩
    · obtain ⟨_, -, eq⟩ := List.mem_map.1 in_entries
      cases eq

/-! ## Requests keep the invariant -/

/-- A response is the answer of a name server that holds zones and does not fail, or carries a failure. -/
theorem send_cases {net : Network} {address : Address} {query response : Message}
    (sent : net.send address query = some response) :
    ∃ zones, net.server address = some zones ∧
      ((net.fault address query = none ∧ response = NameServer.algorithm zones query) ∨
        ∃ code : Rfc1035.Failure, net.fault address query = some (.failure code) ∧
          response = code.response query) := by
  unfold Network.send at sent
  obtain ⟨zones, server, sent⟩ := Option.bind_eq_some_iff.1 sent
  refine ⟨zones, server, ?_⟩
  split at sent
  · next none =>
    cases sent
    exact .inl ⟨none, rfl⟩
  · cases sent
  · next code fault =>
    cases sent
    exact .inr ⟨code, fault, rfl⟩

theorem not_ns_of_type {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) {rr : RR}
    (h : rr.TYPE = STYPE ∨ rr.TYPE = .CNAME) : rr.TYPE ≠ .NS := by
  rcases h with h | h <;> rw [h] <;> rcases type with rfl | rfl <;> decide

/-- No request returns more records than this, for a name that is no alias. -/
def Database.resultBound (db : Database) (top : Name) : Nat := (db.universe top).length + db.records.length + 1

/--
What a request for a name leaves, from a cache `before` with the invariant: a cache with the invariant, which has
the answers that it had. If the name is no alias, a name for which the cache now has some addresses and not all
was so before or is the name itself, and data that the request returns are in the cache, at the name.
-/
def Kept (db : Database) (top SNAME : Name) (before : CACHE) (out : Result × State) : Prop :=
  Inv db top out.2.CACHE ∧ (∀ rr ∈ before.answers, rr ∈ out.2.CACHE.answers) ∧
    ((¬ ∃ target, db.IsAlias SNAME target) →
      (∀ host, Half db out.2.CACHE.answers host → Half db before.answers host ∨ host ≈ SNAME) ∧
      ∀ rrs, out.1 = .data rrs →
        rrs.length ≤ db.resultBound top ∧ ∀ rr ∈ rrs, rr ∈ out.2.CACHE.answers ∧ rr.NAME ≈ SNAME)

theorem Kept.of_later {db : Database} {top SNAME : Name} {before later : CACHE} {out : Result × State}
    (h : Kept db top SNAME later out) (sub : ∀ rr ∈ before.answers, rr ∈ later.answers)
    (halves : (¬ ∃ target, db.IsAlias SNAME target) →
      ∀ host, Half db later.answers host → Half db before.answers host ∨ host ≈ SNAME) :
    Kept db top SNAME before out :=
  ⟨h.1, fun rr mem => h.2.1 rr (sub rr mem), fun plain =>
    ⟨fun host half => ((h.2.2 plain).1 host half).elim (halves plain host) .inr, (h.2.2 plain).2⟩⟩

/-- After requests for both types of address that did not fail, the cache has every address of the name. -/
theorem complete_of_pair {db : Database} {host : Name} {A AAAA : Result} {first second : List RR}
    (okA : ResultOK db host .A A) (okAAAA : ResultOK db host .AAAA AAAA) (notA : A ≠ .failure)
    (notAAAA : AAAA ≠ .failure) (sub : ∀ rr ∈ first, rr ∈ second)
    (inA : ∀ rrs, A = .data rrs → ∀ rr ∈ rrs, rr ∈ first ∧ rr.NAME ≈ host)
    (inAAAA : ∀ rrs, AAAA = .data rrs → ∀ rr ∈ rrs, rr ∈ second ∧ rr.NAME ≈ host) :
    Complete db second host := by
  intro a has
  have key : ∀ (STYPE : TYPE) (result : Result) (answers : List RR), ResultOK db host STYPE result →
      result ≠ .failure → a.TYPE = STYPE → (∀ rrs, result = .data rrs → ∀ rr ∈ rrs, rr ∈ answers ∧ rr.NAME ≈ host) →
      ∃ rr ∈ answers, rr.NAME ≈ host ∧ rr.address? = some a := by
    intro STYPE result answers ok ne type inside
    cases result with
    | data rrs =>
      obtain ⟨rr, mem, address⟩ := (ok a).2 ⟨has, type⟩
      exact ⟨rr, (inside rrs rfl rr mem).1, (inside rrs rfl rr mem).2, address⟩
    | nameError => exact absurd has (ok a)
    | failure => exact absurd rfl ne
  cases a with
  | IPv4 _ =>
    obtain ⟨rr, mem, rest⟩ := key .A A first okA notA rfl inA
    exact ⟨rr, sub rr mem, rest⟩
  | IPv6 _ => exact key .AAAA AAAA second okAAAA notAAAA rfl inAAAA

/--
**Requests keep the invariant.** From a cache with the invariant, `request` and `ask` leave what `Kept` says, for
every limit on the work and every choice, if SLIST names only name servers of the zones.
-/
theorem request_keeps {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (top : Name) (ids : IDs) (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state, STYPE = .A ∨ STYPE = .AAAA → SNAME ∈ db.spellings top → Inv db top state.CACHE →
      Kept db top SNAME state.CACHE (request net.SBELT net.send ids choice counter SNAME STYPE state)) ∧
    (∀ SNAME STYPE SLIST state, STYPE = .A ∨ STYPE = .AAAA → SNAME ∈ db.spellings top → Inv db top state.CACHE →
      (∀ host, .server host ∈ SLIST.entries → db.IsServer host) →
      Kept db top SNAME state.CACHE (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state)) := by
  have same : ∀ SNAME (state : State), Inv db top state.CACHE →
      Kept db top SNAME state.CACHE (.failure, state) :=
    fun SNAME state inv => ⟨inv, fun _ mem => mem, fun _ => ⟨fun _ half => .inl half, nofun⟩⟩
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state _ _ inv
      rw [request.eq_1]
      exact same SNAME state inv
    · intro SNAME STYPE SLIST state _ _ inv _
      rw [ask.eq_1]
      exact same SNAME state inv
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state type spelled inv
      rw [request.eq_2]
      dsimp only
      split
      · refine ⟨inv, fun _ mem => mem, fun _ => ⟨fun _ half => .inl half, ?_⟩⟩
        rintro rrs ⟨⟩
        refine ⟨?_, fun rr mem => ?_⟩
        · have := length_le_of_nodup inv.nodup.1 inv.spelled.1
          have := List.length_filter_le (fun rr : RR => decide (rr.CLASS = .IN ∧ rr.NAME ≈ SNAME)) state.CACHE.answers
          have := List.length_filter_le (fun rr : RR => decide (rr.TYPE = STYPE))
            (state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME)
          unfold Database.resultBound
          omega
        · simp only [List.mem_filter, decide_eq_true_eq] at mem
          exact ⟨mem.1.1, mem.1.2.2⟩
      · split
        · next target found =>
          obtain ⟨rr, mem, cname⟩ := List.exists_of_findSome?_eq_some found
          have h := ih_request target STYPE state type
            (Database.cname_spelled (inv.spelled.1 rr (List.mem_filter.1 mem).1) cname) inv
          exact ⟨h.1, h.2.1, fun plain => absurd ⟨target, cache_alias inv.ok found⟩ plain⟩
        · split
          · exact same SNAME state inv
          · exact ih_ask _ _ _ _ type spelled inv (inv.servers net.SBELT SNAME)
    · intro SNAME STYPE SLIST state type spelled inv servers
      have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
      have rest_servers : ∀ index host, .server host ∈ SLIST.entries.eraseIdx index → db.IsServer host :=
        fun index host mem => servers host (List.mem_of_mem_eraseIdx mem)
      rw [ask.eq_2]
      dsimp only
      split
      · exact same SNAME state inv
      · next host at_index =>
        have server : db.IsServer host := servers host (List.mem_of_getElem? at_index)
        have plain := server.not_alias wf
        split
        · exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
        have h1 := ih_request host .A { state with choices := state.choices + 1, ranOut := false } (.inl rfl)
          (server.spelled top) inv
        have s1 := (request_safe wf only ids choice counter).1 host .A
          { state with choices := state.choices + 1, ranOut := false } (.inl rfl) inv.ok
        have h2 := ih_request host .AAAA _ (.inr rfl) (server.spelled top) h1.1
        have s2 := (request_safe wf only ids choice counter).1 host .AAAA _ (.inr rfl) s1.2
        generalize request net.SBELT net.send ids choice counter host .A
          { state with choices := state.choices + 1, ranOut := false } = first at h1 s1 h2 s2 ⊢
        generalize request net.SBELT net.send ids choice counter host .AAAA first.2 = second at h2 s2 ⊢
        obtain ⟨A, found1⟩ := first
        obtain ⟨AAAA, found⟩ := second
        dsimp only at h1 s1 h2 s2 ⊢
        split
        · exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
        · exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
        · next notA notAAAA =>
          have complete : Complete db found.CACHE.answers host :=
            complete_of_pair s1.1 s2.1 (fun eq => notA eq) (fun eq => notAAAA eq) h2.2.1
              (fun rrs eq => ((h1.2.2 plain).2 rrs eq).2) (fun rrs eq => ((h2.2.2 plain).2 rrs eq).2)
          refine Kept.of_later (ih_ask SNAME STYPE _ { found with ranOut := state.ranOut || found.ranOut, cut := state.cut }
              type spelled h2.1 ?_)
            (fun rr mem => h2.2.1 rr (h1.2.1 rr mem)) (fun _ other half => ?_)
          · intro other mem
            rcases List.mem_append.1 mem with mem | mem
            · exact rest_servers _ other mem
            · obtain ⟨_, -, eq⟩ := List.mem_map.1 mem
              cases eq
          · rcases (h2.2.2 plain).1 other half with half1 | eq
            · rcases (h1.2.2 plain).1 other half1 with half0 | eq
              · exact .inl half0
              · exact absurd (complete.congr (Setoid.symm eq)) half.2
            · exact absurd (complete.congr (Setoid.symm eq)) half.2
      · next address at_index =>
        split
        · exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
        · next response sent =>
          rcases question_cases SNAME STYPE SLIST.count.toNat SLIST.added with whole | ⟨child, longer, ne, -, -⟩
          case inr =>
            -- A query for a part of SNAME (RFC 9156): only a delegation is cached.
            rw [longer] at sent ⊢
            dsimp only at sent ⊢
            obtain ⟨zones, running, ⟨-, rfl⟩ | ⟨code, -, rfl⟩⟩ := send_cases (of_asked sent)
            · have held : ∀ zone ∈ zones, zone ∈ db.zones := fun zone mem => only address zone ⟨zones, running, mem⟩
              have full := analyze_algorithm wf held (.inl rfl) child SLIST.count (ids state.choices)
              generalize analyze child .A SLIST.count (query child .A (ids state.choices))
                (NameServer.algorithm zones (query child .A (ids state.choices))) = analysis at full ⊢
              cases analysis with
              | answer result answers =>
                simp only [ne, ne_eq, not_false_eq_true, ↓reduceIte]
                exact ih_ask _ _ _ _ type spelled inv servers
              | delegation rrs =>
                have inv' := inv.delegation wf held full
                exact ih_ask _ _ _ _ type spelled inv' (inv'.servers net.SBELT SNAME)
              | «alias» target answers =>
                simp only [ne, ne_eq, not_false_eq_true, ↓reduceIte]
                exact ih_ask _ _ _ _ type spelled inv servers
              | bizarre => exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
            · rw [analyze_failure]
              exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
          rw [whole] at sent ⊢
          dsimp only at sent ⊢
          simp only [ite_whole]
          obtain ⟨zones, running, ⟨-, rfl⟩ | ⟨code, -, rfl⟩⟩ := send_cases (of_asked sent)
          · have held : ∀ zone ∈ zones, zone ∈ db.zones := fun zone mem => only address zone ⟨zones, running, mem⟩
            have full := analyze_algorithm wf held type SNAME SLIST.count (ids state.choices)
            have records := search_universe held top STYPE ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME))
              SNAME spelled
            rw [← algorithm_answer zones SNAME STYPE (ids state.choices)] at records
            generalize eq : analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices))
              (NameServer.algorithm zones (query SNAME STYPE (ids state.choices))) = analysis at full ⊢
            cases analysis with
            | answer result answers =>
              obtain ⟨-, inside, data⟩ := analyze_answer eq
              have inv' := inv.answers full.2 (fun rr mem => not_ns_of_type type (records rr (inside rr mem).1).2)
                (fun rr mem => (records rr (inside rr mem).1).1)
              refine ⟨inv', fun rr mem => mem_add.2 (.inl mem), fun plain => ?_⟩
              have names := search_plain wf held ne ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) plain
              rw [← algorithm_answer zones SNAME STYPE (ids state.choices)] at names
              refine ⟨fun host half => ?_, fun rrs is_data => ?_⟩
              · rcases half.of_add with old | ⟨rr, mem, at_name, -⟩
                · exact .inl old
                · exact .inr (Setoid.trans (Setoid.symm at_name) (names.2 rr (inside rr mem).1))
              · obtain ⟨len, members⟩ := data rrs is_data
                refine ⟨?_, fun rr mem => ⟨mem_add.2 (.inr (members rr mem).1), (members rr mem).2⟩⟩
                have := names.1
                unfold Database.resultBound
                omega
            | delegation rrs =>
              have inv' := inv.delegation wf held full
              exact ih_ask _ _ _ _ type spelled inv' (inv'.servers net.SBELT SNAME)
            | «alias» target answers =>
              obtain ⟨kept, rr, mem, cname⟩ := analyze_alias eq
              have inside : ∀ x ∈ answers,
                  x ∈ (NameServer.algorithm zones (query SNAME STYPE (ids state.choices))).Answer :=
                fun x x_mem => (kept x x_mem).1
              have inv' := inv.answers full.2 (fun x x_mem => not_ns_of_type type (records x (inside x x_mem)).2)
                (fun x x_mem => (records x (inside x x_mem)).1)
              have h := ih_request target STYPE
                { CACHE := { answers := CACHE.add state.CACHE.answers answers,
                             delegations := state.CACHE.delegations },
                  choices := state.choices + 1, silent := state.silent, ranOut := state.ranOut,
                  dead := state.dead, cut := state.cut } type
                (Database.cname_spelled (records rr (inside rr mem)).1 cname) inv'
              exact ⟨h.1, fun x x_mem => h.2.1 x (mem_add.2 (.inl x_mem)), fun plain => absurd ⟨target, full.1⟩ plain⟩
            | bizarre => exact ih_ask _ _ _ _ type spelled inv (rest_servers _)
          · rw [analyze_failure]
            exact ih_ask _ _ _ _ type spelled inv (rest_servers _)

end DNS
