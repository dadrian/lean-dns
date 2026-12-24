import DNS.Lookup.Invariant

/-!
# The name servers that the cache gives, for the proof of the lookup theorem

This file is ours. It shows that the SLIST which step 2 of the resolver's algorithm (RFC 1034, 5.3.3) draws from
a cache with the invariant is a good one (`Good`): it is for a zone on the way to the name, and has an address at
which a name server works for that zone, or the name of a name server whose addresses the resolver is sure to
find. It also bounds the size of that SLIST. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-! ## One parent for each cut -/

theorem Zone.IsCut.not_root {zone : Zone} {cut : Name} (h : Zone.IsCut zone cut) : ¬ cut ≈ Name.root := fun top =>
  h.2.1 (Setoid.trans top (Setoid.symm (equiv_root_of_isSubdomain (h.1.congr_left top))))

theorem Database.WellFormed.cut_parent_of_le {db : Database} (wf : db.WellFormed) {lower upper : Zone}
    (lower_mem : lower ∈ db.zones) (upper_mem : upper ∈ db.zones) (sub : IsSubdomain lower.origin upper.origin)
    {a b : Name} (ca : Zone.IsCut lower a) (cb : Zone.IsCut upper b) (eq : a ≈ b) : lower = upper := by
  by_cases same : lower.origin ≈ upper.origin
  · exact wf.unique lower lower_mem upper upper_mem same
  · obtain ⟨cut, is_cut, below⟩ := wf.cut_above (wf.delegated lower lower_mem) upper_mem sub same
    have b_below : IsSubdomain b cut := ((IsSubdomain.of_equiv (Setoid.symm eq)).trans ca.1).trans below
    have b_cut := (wf.zone upper upper_mem).cut_top cb is_cut b_below
    exact absurd (IsSubdomain.antisymm ca.1 ((below.congr_right (Setoid.symm b_cut)).congr_right (Setoid.symm eq)))
      ca.2.1

/-- Two zones of a well-formed database with a cut at the same name are one zone. -/
theorem Database.WellFormed.cut_parent {db : Database} (wf : db.WellFormed) {x y : Zone} (x_mem : x ∈ db.zones)
    (y_mem : y ∈ db.zones) {a b : Name} (ca : Zone.IsCut x a) (cb : Zone.IsCut y b) (eq : a ≈ b) : x = y := by
  rcases IsSubdomain.total ca.1 ((IsSubdomain.of_equiv eq).trans cb.1) with sub | sub
  · exact wf.cut_parent_of_le x_mem y_mem sub ca cb eq
  · exact (wf.cut_parent_of_le y_mem x_mem sub cb ca (Setoid.symm eq)).symm

/-! ## The addresses that the cache has for a name server -/

theorem address_of_type {rr : RR} (type : rr.TYPE = .A ∨ rr.TYPE = .AAAA) (internet : rr.CLASS = .IN) :
    rr.address?.isSome := by
  obtain ⟨_, cls, _, data⟩ := rr
  simp only at internet
  subst internet
  cases data <;> simp_all [RR.TYPE, RDATA.TYPE, RR.address?]

theorem mem_known {cache : CACHE} {rr : RR} :
    rr ∈ known cache ↔ (rr ∈ cache.answers ∨ rr ∈ cache.delegations) ∧ rr.CLASS = .IN := by
  simp only [known, List.mem_filter, List.mem_append, decide_eq_true_eq]

theorem mem_known_addresses {cache : CACHE} {host : Name} {a : Address} :
    a ∈ ((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address? ↔
      ∃ rr, (rr ∈ cache.answers ∨ rr ∈ cache.delegations) ∧ rr.NAME ≈ host ∧ rr.address? = some a := by
  simp only [List.mem_filterMap, List.mem_filter, mem_known, decide_eq_true_eq]
  constructor
  · rintro ⟨rr, ⟨⟨mem, -⟩, at_name⟩, address⟩
    exact ⟨rr, mem, at_name, address⟩
  · rintro ⟨rr, mem, at_name, address⟩
    exact ⟨rr, ⟨⟨mem, (type_of_address address).2⟩, at_name⟩, address⟩

theorem address_mem_entriesFor {cache : CACHE} {host : Name} {a : Address}
    (h : a ∈ ((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?) :
    .address a ∈ entriesFor cache host := by
  unfold entriesFor
  split
  · next empty =>
    rw [List.isEmpty_iff.1 empty] at h
    cases h
  · exact List.mem_map.2 ⟨a, h, rfl⟩

theorem server_mem_entriesFor {cache : CACHE} {host : Name}
    (h : ∀ a, a ∉ ((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?) :
    .server host ∈ entriesFor cache host := by
  unfold entriesFor
  split
  · exact List.mem_singleton.2 rfl
  · next some =>
    exact absurd (List.isEmpty_iff.2 (List.eq_nil_iff_forall_not_mem.2 h)) some

/-! ## A good SLIST -/

/--
No name for which the cache has some addresses and not all has all the zones on its way within a lower level.
-/
def Cond (net : Network) (db : Database) (level : Nat) (answers : List RR) : Prop :=
  ∀ host, Half db answers host → ∀ k, k < level → ¬ net.WayWithin db k host

/--
SLIST is good for a request for a name, at a level: its match count is that of a zone of the database at or above
the name, or it is that of SBELT and the zone is the root, and it has an address at which a name server works for that zone, or the name of a name server
that works for it at an address which the resolver is sure to learn, the zones on the way to that name being
within a lower level. The names of name servers in it are all names of name servers of the zones.
-/
def Good (net : Network) (db : Database) (level : Nat) (SNAME : Name) (SLIST : SLIST) : Prop :=
  -1 ≤ SLIST.count ∧ SLIST.count ≤ SNAME.labels.length ∧
    (∀ host, .server host ∈ SLIST.entries → db.IsServer host) ∧
    ∃ zone ∈ db.zones, IsSubdomain SNAME zone.origin ∧ SLIST.count ≤ zone.origin.labels.length ∧
      zone.origin.labels.length ≤ SLIST.count.toNat ∧
      ((∃ a, .address a ∈ SLIST.entries ∧ net.Works a zone) ∨
        ∃ host a n, n < level ∧ .server host ∈ SLIST.entries ∧ db.Offers host a ∧ net.Works a zone ∧
          net.WayWithin db n host)

/--
**Step 2 gives a good SLIST**, from a cache with the invariant, for a name whose way is within the level, if no
name with some addresses and not all in the cache is within a lower level.
-/
theorem bestServers_good {db : Database} {net : Network} (wf : db.WellFormed) {top : Name} {cache : CACHE}
    (inv : Inv db top cache) {level : Nat} (cond : Cond net db level cache.answers) {SNAME : Name}
    (way : net.WayWithin db level SNAME) : Good net db level SNAME (bestServers net.SBELT cache SNAME) := by
  have servers := inv.servers net.SBELT SNAME
  rcases bestServers_spec net.SBELT cache SNAME with eq | ⟨zname, ancestor, nonempty, eq⟩
  · rw [eq] at servers ⊢
    obtain ⟨zone, zone_mem, top⟩ := wf.root
    refine ⟨Int.le_refl _, by dsimp only; omega, servers, zone, zone_mem,
      (IsSubdomain.root SNAME).congr_right (Setoid.symm top), by dsimp only; omega,
      by have := length_eq_of_equiv top; simp only [Name.root, List.length_nil] at this; omega, .inl ?_⟩
    cases way zone (.root zone_mem top) with
    | root _ _ in_belt works => exact ⟨_, List.mem_map.2 ⟨_, in_belt, rfl⟩, works⟩
    | delegated _ _ is_cut => exact absurd top (Zone.IsCut.not_root is_cut)
  · rw [eq] at servers ⊢
    obtain ⟨ns0, ns0_mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨ns0_deleg, ns0_type, ns0_at⟩ := inv.ns_mem ns0_mem
    obtain ⟨parent, parent_mem, -, parent_cut, all, glue⟩ := inv.cuts ns0 ns0_deleg ns0_type
    obtain ⟨zone, zone_mem, origin⟩ := wf.delegation parent parent_mem ns0.NAME parent_cut
    have below : IsSubdomain SNAME zname := isSubdomain_of_mem_ancestors ancestor
    have origin' : zone.origin ≈ zname := Setoid.trans origin ns0_at
    have sub : IsSubdomain SNAME zone.origin := below.congr_right (Setoid.symm origin')
    have := below.length_le
    have := length_eq_of_equiv origin'
    refine ⟨by dsimp only; omega, by dsimp only; omega, servers, zone, zone_mem, sub, by dsimp only; omega,
      by dsimp only; omega, ?_⟩
    cases way zone (wf.reaches zone_mem sub) with
    | root _ top => exact absurd top (Zone.IsCut.not_root (parent_cut.congr (Setoid.symm origin)))
    | @delegated n parent' _ ns host a parent_at _ is_cut ns_in ns_at rdata offers works glueless =>
      obtain rfl : parent = parent' := (wf.cut_parent parent_at.mem parent_mem is_cut parent_cut origin).symm
      have ns_type := type_of_rdata_ns rdata
      have ns_cut : ns.NAME ≈ ns0.NAME := Setoid.trans ns_at origin
      have ns_class : ns.CLASS = .IN := ((wf.zone _ parent_mem).CLASS ns ns_in).trans (wf.internet _ parent_mem)
      have ns_found : ns ∈ (known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zname := by
        simp only [List.mem_filter, mem_known, decide_eq_true_eq]
        exact ⟨⟨.inr (all ns ns_in ns_type ns_cut), ns_class⟩, ns_type, Setoid.trans ns_cut ns0_at⟩
      have host_entries : ∀ e ∈ entriesFor cache host,
          e ∈ (((known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zname).filterMap NSDNAME?).flatMap
            (entriesFor cache) :=
        fun e mem => List.mem_flatMap.2 ⟨host, List.mem_filterMap.2 ⟨ns, ns_found, nsdname_of_rdata rdata⟩, mem⟩
      have glued : (∃ rr ∈ parent.RRs, IsAddressFor rr ns) →
          ∃ rr ∈ cache.delegations, rr.NAME ≈ host ∧ rr.address?.isSome := by
        rintro ⟨g, g_mem, g_type, host', rdata', g_at⟩
        rw [rdata] at rdata'
        cases rdata'
        exact glue ns ns_in ns_type ns_cut host rdata g g_mem g_at (address_of_type g_type
          (((wf.zone _ parent_mem).CLASS g g_mem).trans (wf.internet _ parent_mem)))
      by_cases any : ∃ b, b ∈ ((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?
      · refine .inl ⟨a, host_entries _ (address_mem_entriesFor (mem_known_addresses.2 ?_)), works⟩
        by_cases deleg : ∃ rr ∈ cache.delegations, rr.NAME ≈ host ∧ rr.address?.isSome
        · obtain ⟨x, x_mem, x_at, x_address⟩ := inv.offers host a offers deleg
          exact ⟨x, .inr x_mem, x_at, x_address⟩
        · have way_host : net.WayWithin db n host := glueless fun g => deleg (glued g)
          obtain ⟨b, b_mem⟩ := any
          obtain ⟨x, x_mem, x_at, x_address⟩ := mem_known_addresses.1 b_mem
          have x_some : x.address?.isSome := by rw [x_address]; rfl
          have x_answer : x ∈ cache.answers := x_mem.resolve_right fun d => deleg ⟨x, d, x_at, x_some⟩
          have complete : Complete db cache.answers host := Classical.byContradiction fun incomplete =>
            cond host ⟨⟨x, x_answer, x_at, x_some⟩, incomplete⟩ n (Nat.lt_succ_self n) way_host
          obtain ⟨y, y_mem, y_at, y_address⟩ := complete a offers.1
          exact ⟨y, .inl y_mem, y_at, y_address⟩
      · have none : ∀ b, b ∉ ((known cache).filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address? :=
          fun b mem => any ⟨b, mem⟩
        refine .inr ⟨host, a, n, Nat.lt_succ_self n, host_entries _ (server_mem_entriesFor none), offers, works,
          glueless fun g => ?_⟩
        obtain ⟨x, x_mem, x_at, x_some⟩ := glued g
        obtain ⟨b, x_address⟩ := Option.isSome_iff_exists.1 x_some
        exact none b (mem_known_addresses.2 ⟨x, .inr x_mem, x_at, x_address⟩)

/-! ## The match count and the size of the SLIST that step 2 gives -/

/-- The SLIST that step 2 gives is for a zone whose name servers have not answered a query yet. -/
theorem bestServers_added (SBELT : List Address) (cache : CACHE) (SNAME : Name) :
    (bestServers SBELT cache SNAME).added = 0 := by
  unfold bestServers
  dsimp only
  split <;> rfl

/-- Step 2 gives name servers that are at least as close to the name as a cut for which the cache has NS records. -/
theorem bestServers_count {SBELT : List Address} {cache : CACHE} {SNAME cut : Name}
    (ns : ∃ rr ∈ known cache, rr.TYPE = .NS ∧ rr.NAME ≈ cut) (below : IsSubdomain SNAME cut) :
    (cut.labels.length : Int) ≤ (bestServers SBELT cache SNAME).count := by
  obtain ⟨rr, rr_mem, type, at_cut⟩ := ns
  obtain ⟨c, c_mem, c_eq⟩ := exists_mem_ancestors below
  have has : ((known cache).filter fun r => r.TYPE = .NS ∧ r.NAME ≈ c).isEmpty = false :=
    isEmpty_false_of_mem (x := rr) (by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨rr_mem, type, Setoid.trans at_cut (Setoid.symm c_eq)⟩)
  have := length_eq_of_equiv c_eq
  unfold bestServers
  dsimp only
  split
  · next zone NS found =>
    obtain ⟨before, a, after, split, found_a, none⟩ := List.findSome?_eq_some_iff.1 found
    have same : a = zone := by
      split at found_a
      · cases found_a
      · cases found_a
        rfl
    subst same
    rw [split, List.mem_append, List.mem_cons] at c_mem
    rcases c_mem with early | rfl | late
    · have := none c early
      split at this
      · next empty => exact absurd (empty.symm.trans has) (by decide)
      · cases this
    · dsimp only
      omega
    · have := ((ancestors_split split).2 c late).length_le
      dsimp only
      omega
  · next none =>
    have := List.findSome?_eq_none_iff.1 none c c_mem
    split at this
    · next empty => exact absurd (empty.symm.trans has) (by decide)
    · cases this

theorem length_flatMap_le {α β : Type} {l : List α} {f : α → List β} {c : Nat} (h : ∀ x ∈ l, (f x).length ≤ c) :
    (l.flatMap f).length ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have := h x List.mem_cons_self
    have := ih fun y mem => h y (List.mem_cons_of_mem _ mem)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

/-- No SLIST that step 2 gives has more entries than this. -/
def Network.listBound (net : Network) (db : Database) (top : Name) : Nat :=
  net.SBELT.length + 2 * (db.universe top).length * (2 * (db.universe top).length + 1)

theorem bestServers_length {db : Database} {top : Name} {cache : CACHE} (inv : Inv db top cache) (net : Network)
    (SNAME : Name) : (bestServers net.SBELT cache SNAME).entries.length ≤ net.listBound db top := by
  have known_le : (known cache).length ≤ 2 * (db.universe top).length := by
    have := List.length_filter_le (fun rr : RR => decide (rr.CLASS = .IN)) (cache.answers ++ cache.delegations)
    have := length_le_of_nodup inv.nodup.1 inv.spelled.1
    have := length_le_of_nodup inv.nodup.2 inv.spelled.2
    unfold known
    rw [List.length_append] at *
    omega
  unfold Network.listBound
  rcases bestServers_spec net.SBELT cache SNAME with eq | ⟨zone, -, -, eq⟩
  · rw [eq]
    dsimp only
    rw [List.length_map]
    omega
  · rw [eq]
    dsimp only
    have each : ∀ host ∈ ((known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone).filterMap NSDNAME?,
        (entriesFor cache host).length ≤ 2 * (db.universe top).length + 1 := by
      intro host _
      unfold entriesFor
      split
      · rw [List.length_singleton]
        omega
      · rw [List.length_map]
        have := List.length_filterMap_le RR.address? ((known cache).filter fun (rr : RR) => rr.NAME ≈ host)
        have := List.length_filter_le (fun rr : RR => decide (rr.NAME ≈ host)) (known cache)
        omega
    have hosts := List.length_filterMap_le NSDNAME? ((known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone)
    have := List.length_filter_le (fun rr : RR => decide (rr.TYPE = .NS ∧ rr.NAME ≈ zone)) (known cache)
    have := length_flatMap_le each
    have := Nat.mul_le_mul_right (2 * (db.universe top).length + 1)
      (show (((known cache).filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone).filterMap NSDNAME?).length ≤
        2 * (db.universe top).length by omega)
    omega

end DNS
