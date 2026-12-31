import DNS.Lookup.Response

/-!
# Safety of the resolver, for the proof of the lookup theorem

This file is ours. It shows that a request of the resolver's algorithm (RFC 1034, 5.3.3) that does not fail
returns the truth, for every limit on its work and every choice, when every name server is honest and holds zones
of a well-formed database. Which name servers work plays no part here. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-- What is true of a canonical name is true of its alias. -/
theorem ResultOK.of_alias {db : Database} (wf : db.WellFormed) {SNAME target : Name} {STYPE : TYPE}
    (isAlias : db.IsAlias SNAME target) {result : Result} (h : ResultOK db target STYPE result) :
    ResultOK db SNAME STYPE result := by
  cases result with
  | data rrs => exact fun a => by rw [h a, wf.hasAddress_of_alias isAlias]
  | nameError => exact fun a => by rw [wf.hasAddress_of_alias isAlias]; exact h a
  | failure => trivial

/-- Step 1: the records of the type that the cache has for a name are the truth. -/
theorem cache_data {db : Database} (wf : db.WellFormed) {answers : List RR} (ok : CacheOK db answers)
    {SNAME : Name} {STYPE : TYPE} (type : STYPE ≠ .CNAME) (type' : STYPE ≠ .DNAME)
    (some : ¬ ((answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).filter (·.TYPE = STYPE)).isEmpty) :
    ResultOK db SNAME STYPE
      (.data ((answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).filter (·.TYPE = STYPE))) := by
  have mem_data : ∀ rr,
      rr ∈ (answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).filter (·.TYPE = STYPE) ↔
      rr ∈ answers ∧ rr.CLASS = .IN ∧ rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE := by
    intro rr
    simp only [List.mem_filter, decide_eq_true_eq, and_assoc]
  have plain : ∀ rr ∈ answers, rr.TYPE = STYPE → ∃ zone, db.IsAuthority rr.NAME zone ∧
      (∀ rr0, Zone.Gives zone rr.NAME rr0 → rr0.TYPE ≠ .CNAME) ∧
      (∃ rr0, Zone.Gives zone rr.NAME rr0 ∧ rr = renamed rr0 rr.NAME) ∧
      ∀ rr0, Zone.Gives zone rr.NAME rr0 → rr0.TYPE = rr.TYPE →
        ∃ rr' ∈ answers, rr'.NAME ≈ rr.NAME ∧ rr' = renamed rr0 rr'.NAME := by
    intro rr mem eq
    rcases ok rr mem with ⟨target, cname, -⟩ | ⟨-, h⟩ | ⟨is_dname, -⟩
    · exact absurd ((type_of_cname? cname).symm.trans eq).symm type
    · exact h
    · exact absurd (is_dname.symm.trans eq).symm type'
  intro a
  constructor
  · rintro ⟨rr, mem, address⟩
    obtain ⟨mem, -, at_name, eq⟩ := (mem_data rr).1 mem
    obtain ⟨zone, authority, none, ⟨rr0, gives, renamed_eq⟩, -⟩ := plain rr mem eq
    rw [renamed_eq, renamed_address] at address
    exact ⟨((wf.hasAddress_iff_gives authority none a).2 ⟨rr0, gives, address⟩).congr at_name,
      ((type_of_address address).1.symm.trans (congrArg RR.TYPE renamed_eq).symm).trans eq⟩
  · rintro ⟨has, eq_a⟩
    obtain ⟨rr, mem⟩ := List.exists_mem_of_ne_nil _ fun h => some (List.isEmpty_iff.2 h)
    obtain ⟨mem, -, at_name, eq⟩ := (mem_data rr).1 mem
    obtain ⟨zone, authority, none, -, complete⟩ := plain rr mem eq
    obtain ⟨rr0, gives, address⟩ := (wf.hasAddress_iff_gives authority none a).1 (has.congr (Setoid.symm at_name))
    obtain ⟨rr', mem', at_name', renamed_eq⟩ :=
      complete rr0 gives (((type_of_address address).1.trans eq_a).trans eq.symm)
    have address' : rr'.address? = .some a := by rw [renamed_eq, renamed_address, address]
    exact ⟨rr', (mem_data rr').2 ⟨mem', (type_of_address address').2, Setoid.trans at_name' at_name,
      (type_of_address address').1.trans eq_a⟩, address'⟩

/--
Step 1: a CNAME record that the cache has for a name shows an alias of the database, and so does a DNAME record
that it has above the name (RFC 6672, 3.4.1).
-/
theorem cache_alias {db : Database} (wf : db.WellFormed) {cache : CACHE} (ok : CacheOK db cache.answers)
    {SNAME target : Name}
    (found : ((cache.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME).findSome? CNAME?).or
      (cachedRedirection cache SNAME) = some target) :
    db.IsAlias SNAME target := by
  rcases Option.or_eq_some_iff.1 found with found | ⟨-, found⟩
  · obtain ⟨rr, mem, cname⟩ := List.exists_of_findSome?_eq_some found
    simp only [List.mem_filter, decide_eq_true_eq] at mem
    rcases ok rr mem.1 with ⟨target', cname', isAlias⟩ | ⟨-, zone, -, none, ⟨rr0, gives, eq⟩, -⟩ | ⟨is_dname, -⟩
    · rw [cname] at cname'
      cases cname'
      exact isAlias.congr mem.2.2
    · exact absurd ((congrArg RR.TYPE eq).symm.trans (type_of_cname? cname)) (none rr0 gives)
    · exact absurd ((type_of_cname? cname).symm.trans is_dname) (by decide)
  · obtain ⟨rr, mem, redirected⟩ := List.exists_of_findSome?_eq_some found
    have is_dname := (Rfc6672.redirected_eq_some redirected).1
    rcases ok rr (List.mem_filter.1 mem).1 with ⟨target', cname', -⟩ | ⟨no, -⟩ | ⟨-, zone, zone_mem, in_zone⟩
    · exact absurd ((type_of_cname? cname').symm.trans is_dname) (by decide)
    · exact absurd is_dname no
    · exact wf.isAlias_of_redirected zone_mem in_zone redirected

/-- What step 4 makes of whatever a name server sends is the truth: each name server is honest. -/
theorem analyze_send {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA)
    (SNAME : Name) (count : Int) (n : BitVec 16) {address : Address} {response : Message}
    (sent : net.send address (query SNAME STYPE n) = some response) :
    AnalysisOK db SNAME STYPE (analyze SNAME STYPE count (query SNAME STYPE n) response) := by
  unfold Network.send at sent
  obtain ⟨zones, server, sent⟩ := Option.bind_eq_some_iff.1 sent
  split at sent
  · cases sent
    exact (analyze_honest wf (fun zone mem => only address zone ⟨zones, server, mem⟩) type SNAME count n).ok
  · cases sent
  · cases sent
    rw [analyze_failure]
    trivial

/--
**Safety.** From a cache whose answers are true, a request leaves a cache whose answers are true, and what it
returns is the truth unless it is a failure. This holds for every limit on the work and every choice, for
`request` and for `ask` with any SLIST.
-/
theorem request_safe {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (ids : IDs) (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state, STYPE = .A ∨ STYPE = .AAAA → CacheOK db state.CACHE.answers →
      ResultOK db SNAME STYPE (request net.SBELT net.send ids choice counter SNAME STYPE state).1 ∧
        CacheOK db (request net.SBELT net.send ids choice counter SNAME STYPE state).2.CACHE.answers) ∧
    (∀ SNAME STYPE SLIST state, STYPE = .A ∨ STYPE = .AAAA → CacheOK db state.CACHE.answers →
      ResultOK db SNAME STYPE (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state).1 ∧
        CacheOK db (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state).2.CACHE.answers) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state _ ok
      rw [request.eq_1]
      exact ⟨trivial, ok⟩
    · intro SNAME STYPE SLIST state _ ok
      rw [ask.eq_1]
      exact ⟨trivial, ok⟩
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state type ok
      have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
      have ne' : STYPE ≠ .DNAME := by rcases type with rfl | rfl <;> decide
      rw [request.eq_2]
      dsimp only
      split
      · next some => exact ⟨cache_data wf ok ne ne' some, ok⟩
      · split
        · next target found =>
          have h := ih_request target STYPE state type ok
          exact ⟨h.1.of_alias wf (cache_alias wf ok found), h.2⟩
        · split
          · exact ⟨trivial, ok⟩
          · exact ih_ask _ _ _ _ type ok
    · intro SNAME STYPE SLIST state type ok
      rw [ask.eq_2]
      dsimp only
      split
      · exact ⟨trivial, ok⟩
      · next host _ =>
        split
        · exact ih_ask _ _ _ _ type ok
        have h1 := ih_request host .A { state with choices := state.choices + 1, ranOut := false } (.inl rfl) ok
        have h2 := ih_request host .AAAA _ (.inr rfl) h1.2
        split <;> first | exact ih_ask _ _ _ _ type ok | exact ih_ask _ _ _ _ type h2.2
      · next address _ =>
        split
        · exact ih_ask _ _ _ _ type ok
        · next response sent =>
          rcases question_cases SNAME STYPE SLIST.count.toNat SLIST.added with whole | ⟨child, longer, ne, -, -⟩
          case inr =>
            -- A query for a part of SNAME (RFC 9156): nothing of the response is returned or cached.
            rw [longer]
            dsimp only
            generalize analyze _ _ SLIST.count _ response = analysis
            cases analysis <;> simp only [ne, ne_eq, not_false_eq_true, ↓reduceIte] <;> exact ih_ask _ _ _ _ type ok
          rw [whole] at sent ⊢
          dsimp only at sent ⊢
          simp only [ite_whole]
          have h := analyze_send wf only type SNAME SLIST.count (ids state.choices) (of_asked sent)
          generalize analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response = analysis at h ⊢
          cases analysis with
          | answer result answers => exact ⟨h.1, ok.add h.2⟩
          | delegation rrs => exact ih_ask _ _ _ _ type ok
          | «alias» target answers =>
            have h' := ih_request target STYPE
              { CACHE := { answers := CACHE.add state.CACHE.answers answers, delegations := state.CACHE.delegations },
                choices := state.choices + 1, silent := state.silent, ranOut := state.ranOut,
                dead := state.dead, cut := state.cut } type (ok.add h.2)
            exact ⟨h'.1.of_alias wf h.1, h'.2⟩
          | bizarre => exact ih_ask _ _ _ _ type ok

/-- The records that the resolver's algorithm returns for a name and a type hold exactly its addresses of the type. -/
theorem algorithm_sound {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (limit : Nat) (ids : IDs) (choice : Choice) (SNAME : Name)
    {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) {rrs : List RR}
    (h : Resolver.algorithm net.SBELT net.send limit ids choice SNAME STYPE = some rrs) (a : Address) :
    (∃ rr ∈ rrs, rr.address? = some a) ↔ db.HasAddress SNAME a ∧ a.TYPE = STYPE := by
  have safe := ((request_safe wf only ids choice limit).1 SNAME STYPE {} type
    (fun _ mem => absurd mem List.not_mem_nil)).1
  unfold Resolver.algorithm Resolver.result at h
  generalize (request net.SBELT net.send ids choice limit SNAME STYPE {}).1 = result at safe h
  cases result with
  | data found =>
    cases h
    refine Iff.trans ⟨fun ⟨rr, mem, address⟩ => ⟨rr, Rfc2181.mem_of_mem_distinct mem, address⟩, ?_⟩ (safe a)
    rintro ⟨rr, mem, address⟩
    obtain ⟨kept, kept_mem, same⟩ := Rfc2181.exists_mem_distinct mem
    refine ⟨kept, kept_mem, ?_⟩
    rcases same with rfl | ⟨-, -, -, same⟩
    · exact address
    · obtain ⟨_, c1, _, d1⟩ := kept
      obtain ⟨_, c2, _, d2⟩ := rr
      cases d1 <;> cases d2 <;> simp_all [RR.address?, Rfc2181.SameData]
  | nameError =>
    cases h
    exact ⟨fun ⟨_, mem, _⟩ => absurd mem List.not_mem_nil, fun ⟨has, _⟩ => absurd has (safe a)⟩
  | failure => cases h

/--
**A lookup that does not fail finds exactly the addresses that the zones give**, for every limit on the work and
every choice. It is enough that the zones are well formed and that no name server holds a zone that is not in
the database: which name servers work plays no part. What the top-level statement adds is that the lookup does
not fail when the limit is large enough.
-/
theorem lookup_sound {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (limit : Nat) (ids : IDs) (choice : Choice) (host : Name)
    {found : List Address} (h : lookup net limit ids choice host = some found) (a : Address) :
    a ∈ found ↔ db.HasAddress host a := by
  unfold lookup at h
  obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨AAAA, hAAAA, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  have fromA := algorithm_sound wf only limit ids choice host (.inl rfl) hA a
  have fromAAAA := algorithm_sound wf only limit ids choice host (.inr rfl) hAAAA a
  simp only [List.mem_filterMap, List.mem_append]
  constructor
  · rintro ⟨rr, mem | mem, address⟩
    · exact (fromA.1 ⟨rr, mem, address⟩).1
    · exact (fromAAAA.1 ⟨rr, mem, address⟩).1
  · intro has
    cases a with
    | IPv4 _ =>
      obtain ⟨rr, mem, address⟩ := fromA.2 ⟨has, rfl⟩
      exact ⟨rr, .inl mem, address⟩
    | IPv6 _ =>
      obtain ⟨rr, mem, address⟩ := fromAAAA.2 ⟨has, rfl⟩
      exact ⟨rr, .inr mem, address⟩

end DNS
