import DNS.Lookup.Liveness

/-!
# A lookup of a name that does not exist gives a name error

This file is ours. It shows that the resolver's algorithm (RFC 1034, 5.3.3) returns a name error for a name that
does not exist, also when aliases lead to that name (RFC 1034, 5.2.2), if the limit on its work is large enough.
A request for such a name never returns records, whatever the limit and the choices are (`request_noName`), and it
does not fail when the limit is large enough (`algorithm_live`).
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/--
The name does not exist: the zone that is authoritative for it has no record at the name or below it, none at
or below the source of synthesis for it (RFC 4592, 2.2.2 and 3.3.1), and no DNAME record that leads from it to
another name (RFC 6672, 2.2), or the name is an alias for a name that does not exist. A name that owns no record
and has a name below it that does, an empty non-terminal, exists. A name below the owner of a DNAME record that
the substitution would make too long does not exist: a name server answers YXDOMAIN for it, which the resolver
returns as a name error.
-/
inductive Database.NoName (db : Database) : Name → Prop
  | here {name zone} : db.IsAuthority name zone → ¬ Zone.Exists zone name →
      (∀ source, Zone.IsSourceOfSynthesis zone name source → ¬ Zone.Exists zone source) →
      (∀ dname ∈ zone.RRs, Rfc6672.redirected name dname = none) → db.NoName name
  | alias {name target} : db.IsAlias name target → db.NoName target → db.NoName name

/-- No CNAME record is synthesized for a name from which no DNAME record of the zone leads to another. -/
theorem not_synthesizes_of_redirected {zone : Zone} {name : Name}
    (plain : ∀ dname ∈ zone.RRs, Rfc6672.redirected name dname = none) (rr : RR) :
    ¬ Zone.Synthesizes zone name rr := by
  intro synthesizes
  obtain ⟨at_name, dname, mem, target, redirected, -⟩ := synthesizes.spec
  obtain ⟨other, eq, -⟩ := Rfc6672.redirected_congr at_name redirected
  rw [plain dname mem] at eq
  cases eq

/-- Whether a name exists does not depend on its case. -/
theorem Database.NoName.congr {db : Database} {a b : Name} (absent : db.NoName a) (h : a ≈ b) : db.NoName b := by
  cases absent with
  | here authority absent source plain =>
    refine .here (authority.congr h) (fun present => absent ((Zone.exists_congr h).2 present))
      (fun s is => source s ?_) (fun dname mem => ?_)
    · obtain ⟨encloser, closest, eq⟩ := is
      exact ⟨encloser, (Zone.isClosestEncloser_congr h).2 closest, eq⟩
    · cases eq : Rfc6672.redirected b dname with
      | none => rfl
      | some result =>
        obtain ⟨other, eq', -⟩ := Rfc6672.redirected_congr (Setoid.symm h) eq
        rw [plain dname mem] at eq'
        cases eq'
  | «alias» isAlias absent => exact .alias (isAlias.congr h) absent

/--
Step 3 of the name server has no data for a name, which is where part c gives a name error, exactly when the name
does not exist in the zone and its source of synthesis does not either.
-/
theorem dataFor_eq_none_iff {zone : Zone} {QNAME : Name} :
    dataFor zone QNAME = none ↔ ¬ Zone.Exists zone QNAME ∧
      ∀ source, Zone.IsSourceOfSynthesis zone QNAME source → ¬ Zone.Exists zone source := by
  unfold dataFor
  by_cases present : Zone.Exists zone QNAME
  · simp [present]
  · simp only [present, ite_false, not_false_eq_true, true_and]
    cases h : sourceOfSynthesis zone QNAME with
    | none =>
      simp only [Option.bind_none, true_iff]
      exact fun source is => absurd is (sourceOfSynthesis_eq_none h source)
    | some labels =>
      simp only [Option.bind_some]
      constructor
      · intro eq source is ⟨_, rr, mem, sub⟩
        have fold := (sourceOfSynthesis_eq_some h source).1 is
        have found : (zone.RRs.any fun rr => labels <:+ Rfc4343.foldName rr.NAME) = true :=
          List.any_eq_true.2 ⟨rr, mem, by rw [← fold]; exact decide_eq_true sub⟩
        simp [found] at eq
      · intro all
        split
        · rename_i found
          exfalso
          obtain ⟨rr, mem, suffix⟩ := List.any_eq_true.1 found
          simp only [decide_eq_true_eq] at suffix
          obtain ⟨front, eq⟩ := suffix
          obtain ⟨l₁, l₂, split, -, fold⟩ := List.map_eq_append_iff.1 eq.symm
          obtain ⟨source, ancestor, same⟩ := mem_ancestorsOf (h := rr.NAME.length_le) ⟨l₁, split.symm⟩
          have is : Zone.IsSourceOfSynthesis zone QNAME source :=
            (sourceOfSynthesis_eq_some h source).2 (by simpa [Rfc4343.foldName, same] using fold)
          refine all source is ⟨?_, rr, mem, isSubdomain_of_mem_ancestors ancestor⟩
          obtain ⟨encloser, closest, eq'⟩ := is
          show _ <:+ Rfc4343.foldName source
          rw [eq']
          exact List.IsSuffix.trans closest.2.1.1 (List.suffix_cons _ _)
        · rfl

/-- The authoritative zone gives no record for a name that does not exist and is no alias. -/
theorem Database.NoName.no_record {db : Database} (wf : db.WellFormed) {name other : Name}
    (absent : db.NoName name) (eq : other ≈ name) {zone : Zone} (authority : db.IsAuthority other zone)
    (plain : ∀ rr0, Zone.Gives zone other rr0 → rr0.TYPE ≠ .CNAME) {rr0 : RR} (gives : Zone.Gives zone other rr0) :
    False := by
  cases absent with
  | here authority' absent source redirected =>
    have none := dataFor_eq_none_iff.2 ⟨absent, source⟩
    obtain rfl := wf.authority_unique (authority.congr eq) authority'
    exact no_gives_of_dataFor_none (Zone.isAuthoritativeFor_iff.1 authority'.2).1
      (not_synthesizes_of_redirected redirected) none rr0 (gives.congr eq)
  | «alias» isAlias _ =>
    obtain ⟨zone', rr, authority', gives', data⟩ := isAlias
    obtain rfl := wf.authority_unique (authority.congr eq) authority'
    exact plain rr (gives'.congr (Setoid.symm eq)) (type_of_rdata_cname data)

/-- The canonical name of an alias that does not exist does not exist. -/
theorem Database.NoName.next {db : Database} (wf : db.WellFormed) {name target : Name}
    (absent : db.NoName name) (isAlias : db.IsAlias name target) : db.NoName target := by
  cases absent with
  | here authority absent source redirected =>
    have none := dataFor_eq_none_iff.2 ⟨absent, source⟩
    obtain ⟨zone', rr, authority', gives, -⟩ := isAlias
    obtain rfl := wf.authority_unique authority authority'
    exact absurd gives (no_gives_of_dataFor_none (Zone.isAuthoritativeFor_iff.1 authority.2).1
      (not_synthesizes_of_redirected redirected) none rr)
  | «alias» isAlias' absent' =>
    exact absent'.congr (wf.alias_unique isAlias' isAlias)

/-- A name that does not exist and is no alias has no data in its zone, and no DNAME record leads from it. -/
theorem Database.NoName.dataFor {db : Database} (wf : db.WellFormed) {name : Name} (absent : db.NoName name)
    {zone : Zone} (authority : db.IsAuthority name zone)
    (plain : ∀ rr0, Zone.Gives zone name rr0 → rr0.TYPE ≠ .CNAME) :
    dataFor zone name = none ∧ ∀ dname ∈ zone.RRs, Rfc6672.redirected name dname = none := by
  cases absent with
  | here authority' absent source redirected =>
    obtain rfl := wf.authority_unique authority authority'
    exact ⟨dataFor_eq_none_iff.2 ⟨absent, source⟩, redirected⟩
  | «alias» isAlias _ =>
    obtain ⟨zone', rr, authority', gives, data⟩ := isAlias
    obtain rfl := wf.authority_unique authority authority'
    exact absurd (type_of_rdata_cname data) (plain rr gives)

/--
For a name with no data in its zone, from which no DNAME record leads, steps 2 to 4 of a name server find a name
error, or that a DNAME record makes the name too long, or nothing with authority.
-/
theorem search_noName {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) (QTYPE : TYPE) (aliases : Nat) {QNAME : Name} {zone : Zone}
    (authority : db.IsAuthority QNAME zone) (none : dataFor zone QNAME = none)
    (plain : ∀ dname ∈ zone.RRs, Rfc6672.redirected QNAME dname = .none) :
    (search zones QTYPE .IN aliases QNAME).authoritative = false ∨
      (search zones QTYPE .IN aliases QNAME).nameError = true ∨
      (search zones QTYPE .IN aliases QNAME).tooLong = true := by
  cases aliases <;>
  · unfold search
    split
    · next z nearest =>
      obtain ⟨mem, -, sub, -⟩ := nearestZone_eq_some nearest
      split
      · exact .inl rfl
      · next no_cut =>
        obtain rfl := wf.authority_unique authority (wf.isAuthority (held z mem) (cut_eq_none sub no_cut))
        split
        · next dname redirection =>
          rw [plain dname (redirection_eq_some redirection).1]
          exact .inr (.inr rfl)
        generalize data_eq : ite (Zone.Exists zone QNAME) _ _ = data
        replace data_eq : DNS.dataFor zone QNAME = data := data_eq
        rw [none] at data_eq
        subst data_eq
        exact .inr (.inl rfl)
    · exact .inl rfl

/--
Step 4 takes records from a response only if they are of the type asked for, and takes it as the answer that there
is no data only if it is authoritative, without error, and empty.
-/
theorem analyze_data {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {rrs answers : List RR}
    (h : analyze SNAME STYPE count query response = .answer (.data rrs) answers) :
    (∀ rr ∈ rrs, rr.TYPE = STYPE) ∧
      (rrs = [] → response.Header.AA = true ∧ response.Header.RCODE = .NoError ∧ response.Answer.isEmpty = true) := by
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · next aa =>
      split at h
      · split at h <;> cases h
      · split at h <;> cases h
      · next code =>
        split at h
        · next some =>
          simp only [Analysis.answer.injEq, Result.data.injEq] at h
          refine ⟨fun rr mem => ?_, fun nil => absurd (by rw [h.1, nil]; rfl) some⟩
          rw [← h.1] at mem
          simp only [List.mem_filter, decide_eq_true_eq] at mem
          exact mem.2.2
        · split at h
          · cases h
          · split at h
            · next empty =>
              simp only [Analysis.answer.injEq, Result.data.injEq] at h
              exact ⟨fun rr mem => (by rw [← h.1] at mem; cases mem), fun _ => ⟨aa, code, empty⟩⟩
            · cases h
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

/--
Step 4 does not take records, or that there is no data, from the response of an honest name server to a query for
a name that does not exist.
-/
theorem analyze_noName {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) {SNAME : Name}
    (absent : db.NoName SNAME) (count : Int) (n : BitVec 16) (rrs answers : List RR) :
    analyze SNAME STYPE count (query SNAME STYPE n) (NameServer.algorithm zones (query SNAME STYPE n)) ≠
      .answer (.data rrs) answers := by
  intro eq
  have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
  have good := analyze_honest wf held type SNAME count n
  rw [eq] at good
  cases rrs with
  | cons rr rest =>
    obtain ⟨mem, at_name⟩ := ((analyze_answer eq).2.2 _ rfl).2 rr List.mem_cons_self
    rcases good.2 rr mem with ⟨target, cname, -⟩ | ⟨-, zone, authority, plain, ⟨rr0, gives, -⟩, -⟩ | ⟨dname, -⟩
    · exact ne (((analyze_data eq).1 rr List.mem_cons_self).symm.trans (type_of_cname? cname))
    · exact absent.no_record wf at_name authority plain gives
    · have := ((analyze_data eq).1 rr List.mem_cons_self).symm.trans dname
      rcases type with rfl | rfl <;> cases this
  | nil =>
    obtain ⟨aa, code, empty⟩ := (analyze_data eq).2 rfl
    have spec := search_spec wf held ne (aliasLimit zones) SNAME
    have here := fun zone (authority : db.IsAuthority SNAME zone)
        (plain : ∀ rr0, Zone.Gives zone SNAME rr0 → rr0.TYPE ≠ .CNAME) =>
      search_noName wf held STYPE (aliasLimit zones) authority
        (absent.dataFor wf authority plain).1 (absent.dataFor wf authority plain).2
    have form : NameServer.algorithm zones (query SNAME STYPE n) =
        respond (query SNAME STYPE n)
          (search zones STYPE .IN (aliasLimit zones) SNAME)
          ((search zones STYPE .IN (aliasLimit zones) SNAME).Additional ++
            ((search zones STYPE .IN (aliasLimit zones) SNAME).Answer.filterMap
              NSDNAME?).flatMap (addresses zones .IN)) := rfl
    rw [form] at aa code empty
    dsimp only [respond] at aa code empty spec
    generalize search zones STYPE .IN (aliasLimit zones) SNAME = found
      at spec aa code empty here
    have no_error : found.nameError = false := by
      cases error : found.nameError with
      | false => rfl
      | true => rw [error] at code; cases code
    have not_long : found.tooLong = false := by
      cases long : found.tooLong with
      | false => rfl
      | true =>
        rw [long, no_error] at code
        cases code
    rcases spec with ⟨no, -⟩ | ⟨-, error, -⟩ | ⟨-, -, pre, rr, target, rest, answer, -⟩ |
      ⟨-, -, -, zone, authority, plain, -⟩ | ⟨-, -, long, -⟩
    · rw [no] at aa; cases aa
    · rw [error] at no_error; cases no_error
    · rw [answer] at empty
      cases pre <;> cases empty
    · rcases here zone authority plain with no | error | long
      · rw [no] at aa; cases aa
      · rw [error] at no_error; cases no_error
      · rw [long] at not_long; cases not_long
    · rw [long] at not_long; cases not_long

/--
A request for a name that does not exist returns no records: it returns a name error or fails, for every limit on
the work and every choice, from a cache whose answers are true.
-/
theorem request_noName {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (ids : IDs) (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state, STYPE = .A ∨ STYPE = .AAAA → CacheOK db state.CACHE.answers → db.NoName SNAME →
      ∀ rrs, (request net.SBELT net.send ids choice counter SNAME STYPE state).1 ≠ .data rrs) ∧
    (∀ SNAME STYPE SLIST state, STYPE = .A ∨ STYPE = .AAAA → CacheOK db state.CACHE.answers → db.NoName SNAME →
      ∀ rrs, (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state).1 ≠ .data rrs) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state _ _ _ rrs
      rw [request.eq_1]
      nofun
    · intro SNAME STYPE SLIST state _ _ _ rrs
      rw [ask.eq_1]
      nofun
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    have safe := request_safe wf only ids choice counter
    constructor
    · intro SNAME STYPE state type ok absent rrs
      have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
      rw [request.eq_2]
      dsimp only
      split
      · next some =>
        obtain ⟨rr, mem⟩ := List.exists_mem_of_ne_nil _ fun nil => some (List.isEmpty_iff.2 nil)
        simp only [List.mem_filter, decide_eq_true_eq] at mem
        obtain ⟨⟨in_cache, -, at_name⟩, rr_type⟩ := mem
        rcases ok rr in_cache with ⟨target, cname, -⟩ | ⟨-, zone, authority, plain, ⟨rr0, gives, -⟩, -⟩ | ⟨dname, -⟩
        · exact absurd (rr_type.symm.trans (type_of_cname? cname)) ne
        · exact (absent.no_record wf at_name authority plain gives).elim
        · have := rr_type.symm.trans dname
          rcases type with rfl | rfl <;> cases this
      · split
        · next target found =>
          exact ih_request target STYPE state type ok (absent.next wf (cache_alias wf ok found)) rrs
        · split
          · nofun
          · exact ih_ask _ _ _ _ type (by exact ok) absent rrs
    · intro SNAME STYPE SLIST state type ok absent rrs
      rw [ask.eq_2]
      dsimp only
      split
      · nofun
      · next host _ =>
        split
        · exact ih_ask _ _ _ _ type (by exact ok) absent rrs
        have h1 := safe.1 host .A { state with choices := state.choices + 1, ranOut := false } (.inl rfl) ok
        have h2 := safe.1 host .AAAA _ (.inr rfl) h1.2
        split <;> first | exact ih_ask _ _ _ _ type (by exact ok) absent rrs | exact ih_ask _ _ _ _ type (by exact h2.2) absent rrs
      · next address _ =>
        split
        · exact ih_ask _ _ _ _ type (by exact ok) absent rrs
        · next response sent =>
          rcases question_cases SNAME STYPE SLIST.count.toNat SLIST.added with whole | ⟨child, longer, ne, -, -⟩
          case inr =>
            -- A query for a part of SNAME (RFC 9156): nothing of the response is returned or cached.
            rw [longer]
            dsimp only
            generalize analyze _ _ SLIST.count _ response = analysis
            cases analysis <;> simp only [ne, ne_eq, not_false_eq_true, ↓reduceIte] <;>
              exact ih_ask _ _ _ _ type (by exact ok) absent rrs
          rw [whole] at sent ⊢
          dsimp only at sent ⊢
          simp only [ite_whole]
          have h := analyze_send wf only type SNAME SLIST.count (ids state.choices) (of_asked sent)
          obtain ⟨zones, running, ⟨-, rfl⟩ | ⟨code, fault, rfl⟩⟩ := send_cases (of_asked sent)
          · have held : ∀ z ∈ zones, z ∈ db.zones := fun z mem => only address z ⟨zones, running, mem⟩
            have honest := analyze_noName wf held type absent SLIST.count (ids state.choices)
            generalize analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices))
              (NameServer.algorithm zones (query SNAME STYPE (ids state.choices))) = analysis at h honest ⊢
            cases analysis with
            | answer result answers =>
              intro eq
              exact honest rrs answers (by rw [show result = .data rrs from eq])
            | delegation records => exact ih_ask _ _ _ _ type (by exact ok) absent rrs
            | «alias» target answers =>
              exact ih_request target STYPE _ type (ok.add h.2) (absent.next wf h.1) rrs
            | bizarre => exact ih_ask _ _ _ _ type (by exact ok) absent rrs
          · rw [analyze_failure]
            exact ih_ask _ _ _ _ type (by exact ok) absent rrs

/--
**A lookup of a name that does not exist gives a name error** (RFC 1034, 5.2.2), also when the name is an alias
whose chain of canonical names ends at a name that does not exist. If the zones are well formed and the name
servers serve them as far as a lookup of the name needs, the resolver's algorithm returns a name error for the
addresses of the name, whatever it chooses on the way, provided that the limit on its work is large enough. With
any limit it returns a name error or fails, and never records.
-/
theorem result_nameError (db : Database) (net : Network) (wf : db.WellFormed) (host : Name)
    (serves : net.ServesFor db host) (absent : db.NoName host) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : IDs) (choice : Choice) (STYPE : TYPE), STYPE = .A ∨ STYPE = .AAAA →
      Resolver.result net.SBELT net.send limit ids choice host STYPE = .nameError := by
  obtain ⟨enough, live⟩ := algorithm_live wf serves
  refine ⟨enough, fun limit ge ids choice STYPE type => ?_⟩
  have alive := live limit ge ids choice STYPE type
  have no_data := (request_noName wf serves.only ids choice limit).1 host STYPE {} type
    (fun _ mem => absurd mem List.not_mem_nil) absent
  unfold Resolver.algorithm at alive
  unfold Resolver.result at alive no_data ⊢
  generalize (request net.SBELT net.send ids choice limit host STYPE {}).1 = result at alive no_data ⊢
  cases result with
  | data rrs => exact absurd rfl (no_data rrs)
  | nameError => rfl
  | failure => exact absurd rfl alive

end DNS
