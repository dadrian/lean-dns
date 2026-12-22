import DNS.Lookup.Bounds
import DNS.Lookup.Safety

/-!
# What a response adds to the cache, for the proof of the lookup theorem

This file is ours. It has what the proof that a lookup does not fail needs to know of the records that step 4 of
the resolver's algorithm (RFC 1034, 5.3.3) caches: how their owners are spelt, which types they have, how many
there are, and that the answer to a request is in the cache once an alias chain was received whole.
`PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-! ## How the owners of the records are spelt -/

theorem renamed_nsdname (rr : RR) (name : Name) : NSDNAME? (renamed rr name) = NSDNAME? rr := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> rfl

/--
The names that a request can be for, in a lookup of the addresses of `top`: that name, the canonical names in
the CNAME records of the zones, and the names of name servers in their NS records.
-/
def Database.spellings (db : Database) (top : Name) : List Name :=
  top :: (db.records.filterMap CNAME? ++ db.records.filterMap NSDNAME?)

/--
The records that a cache can hold, in a lookup of the addresses of `top`: the records of the zones, with their
owners or with one of the names that a request can be for (steps 3a and 3c of RFC 1034, 4.3.2).
-/
def Database.universe (db : Database) (top : Name) : List RR :=
  db.records ++ db.records.flatMap fun rr => (db.spellings top).map (renamed rr)

theorem Database.mem_universe {db : Database} {top : Name} {rr : RR} :
    rr ∈ db.universe top ↔ rr ∈ db.records ∨ ∃ r ∈ db.records, ∃ name ∈ db.spellings top, rr = renamed r name := by
  simp only [Database.universe, List.mem_append, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | ⟨r, mem, name, spelled, rfl⟩)
    · exact .inl h
    · exact .inr ⟨r, mem, name, spelled, rfl⟩
  · rintro (h | ⟨r, mem, name, spelled, rfl⟩)
    · exact .inl h
    · exact .inr ⟨r, mem, name, spelled, rfl⟩

theorem Database.cname_spelled {db : Database} {top : Name} {rr : RR} {target : Name}
    (mem : rr ∈ db.universe top) (cname : CNAME? rr = some target) : target ∈ db.spellings top := by
  have : target ∈ db.records.filterMap CNAME? := by
    rcases Database.mem_universe.1 mem with mem | ⟨r, r_mem, name, -, rfl⟩
    · exact List.mem_filterMap.2 ⟨rr, mem, cname⟩
    · exact List.mem_filterMap.2 ⟨r, r_mem, (renamed_cname r name).symm.trans cname⟩
  exact List.mem_cons_of_mem _ (List.mem_append_left _ this)

theorem Database.nsdname_spelled {db : Database} {top : Name} {rr : RR} {host : Name}
    (mem : rr ∈ db.universe top) (ns : NSDNAME? rr = some host) : host ∈ db.spellings top := by
  have : host ∈ db.records.filterMap NSDNAME? := by
    rcases Database.mem_universe.1 mem with mem | ⟨r, r_mem, name, -, rfl⟩
    · exact List.mem_filterMap.2 ⟨rr, mem, ns⟩
    · exact List.mem_filterMap.2 ⟨r, r_mem, (renamed_nsdname r name).symm.trans ns⟩
  exact List.mem_cons_of_mem _ (List.mem_append_right _ this)

/-- A record that steps 3a and 3c take is a record of the zone, with its owner or with the name of the query. -/
theorem mem_dataFor {zone : Zone} {QNAME : Name} {data : List RR} (h : dataFor zone QNAME = some data) {rr : RR}
    (mem : rr ∈ data) : rr ∈ zone.RRs ∨ ∃ r ∈ zone.RRs, rr = renamed r QNAME := by
  unfold dataFor at h
  split at h
  · cases h
    exact .inl (List.mem_filter.1 mem).1
  · obtain ⟨source, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      obtain ⟨r, r_mem, rfl⟩ := List.mem_map.1 mem
      exact .inr ⟨r, (List.mem_filter.1 r_mem).1, rfl⟩
    · cases h

theorem dataFor_universe {db : Database} {top : Name} {zone : Zone} (zone_mem : zone ∈ db.zones) {QNAME : Name}
    (spelled : QNAME ∈ db.spellings top) {data : List RR} (h : dataFor zone QNAME = some data) {rr : RR}
    (mem : rr ∈ data) : rr ∈ db.universe top := by
  rcases mem_dataFor h mem with mem | ⟨r, r_mem, rfl⟩
  · exact Database.mem_universe.2 (.inl (db.mem_records zone_mem mem))
  · exact Database.mem_universe.2 (.inr ⟨r, db.mem_records zone_mem r_mem, QNAME, spelled, rfl⟩)

/--
The records of an answer section are records of the zones, with their owners or with a name that a request can be
for, and each is of the type of the query or a CNAME record.
-/
theorem search_universe {db : Database} {zones : List Zone} (held : ∀ zone ∈ zones, zone ∈ db.zones) (top : Name)
    (QTYPE : TYPE) (aliases : Nat) :
    ∀ (original : Bool) (QNAME : Name), QNAME ∈ db.spellings top →
      ∀ rr ∈ (search zones QTYPE .IN aliases original QNAME).Answer,
        rr ∈ db.universe top ∧ (rr.TYPE = QTYPE ∨ rr.TYPE = .CNAME) := by
  induction aliases with
  | zero =>
    intro original QNAME spelled rr mem
    rcases search_answer zones QTYPE 0 original QNAME with
      empty | ⟨zone, zone_mem, data, data_eq, plain | ⟨r, r_mem, type, one | ⟨less, _, eq, -⟩⟩⟩
    · rw [empty] at mem
      cases mem
    · rw [plain] at mem
      simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq mem.1, .inl mem.2⟩
    · rw [one] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq r_mem, .inr type⟩
    · omega
  | succ aliases ih =>
    intro original QNAME spelled rr mem
    rcases search_answer zones QTYPE (aliases + 1) original QNAME with
      empty | ⟨zone, zone_mem, data, data_eq, plain | ⟨r, r_mem, type, one | ⟨less, target, eq, cname, more⟩⟩⟩
    · rw [empty] at mem
      cases mem
    · rw [plain] at mem
      simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq mem.1, .inl mem.2⟩
    · rw [one] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq r_mem, .inr type⟩
    · obtain rfl : less = aliases := by omega
      have first := dataFor_universe (held zone zone_mem) spelled data_eq r_mem
      rw [more] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨first, .inr type⟩
      · exact ih false target (Database.cname_spelled first cname) rr mem

/-! ## The answer for a name that is no alias -/

/--
The answer section for a name that is no alias has only records at the name, and no more than the zones hold.
A name server may hold a zone many times over, so the bound is not on what it holds.
-/
theorem search_plain {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {QTYPE : TYPE} (type : QTYPE ≠ .CNAME) (aliases : Nat)
    (original : Bool) {QNAME : Name} (plain : ¬ ∃ target, db.IsAlias QNAME target) :
    (search zones QTYPE .IN aliases original QNAME).Answer.length ≤ db.records.length + 1 ∧
      ∀ rr ∈ (search zones QTYPE .IN aliases original QNAME).Answer, rr.NAME ≈ QNAME := by
  rcases search_spec wf held type aliases original QNAME with
    ⟨-, -, empty⟩ | ⟨-, -, empty, -⟩ | ⟨-, -, rr, target, rest, -, -, -, -, isAlias, -⟩ |
    ⟨-, -, zone, authority, none, data⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
  · exact absurd ⟨target, isAlias⟩ plain
  · refine ⟨?_, fun rr mem => (data.1 rr mem).1⟩
    rcases search_answer zones QTYPE aliases original QNAME with
      empty | ⟨zone', zone_mem, found, found_eq, all | ⟨r, r_mem, cname, one | ⟨less, target, eq, -, more⟩⟩⟩
    · rw [empty]
      exact Nat.zero_le _
    · rw [all]
      have := List.length_filter_le (fun rr : RR => decide (rr.TYPE = QTYPE)) found
      have := dataFor_length found_eq
      have : zone'.RRs.length ≤ db.records.length := length_le_flatMap (held zone' zone_mem)
      omega
    · rw [one, List.length_singleton]
      omega
    · have : r ∈ (search zones QTYPE .IN aliases original QNAME).Answer := by
        rw [more]
        exact List.mem_cons_self
      exact absurd ((data.1 r this).2.1.symm.trans cname) type

/-! ## What step 4 keeps of a response -/

/--
An answer of step 4a is no failure, its records to cache are records of the answer section in the Internet class,
and the data that it returns are among them, at the name.
-/
theorem analyze_answer {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {result : Result}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .answer result answers) :
    result ≠ .failure ∧ (∀ rr ∈ answers, rr ∈ response.Answer ∧ rr.CLASS = .IN) ∧
      ∀ rrs, result = .data rrs →
        rrs.length ≤ response.Answer.length ∧ ∀ rr ∈ rrs, rr ∈ answers ∧ rr.NAME ≈ SNAME := by
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
        exact ⟨nofun, fun _ mem => absurd mem List.not_mem_nil, nofun⟩
      · split at h
        · cases h
          refine ⟨nofun, fun rr mem => ?_, ?_⟩
          · simpa using mem
          · rintro rrs ⟨⟩
            refine ⟨?_, fun rr mem => ?_⟩
            · exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
            · simp only [List.mem_filter, decide_eq_true_eq] at mem
              exact ⟨by simpa using mem.1, mem.2.1⟩
        · split at h
          · cases h
          · split at h
            · cases h
              refine ⟨nofun, fun _ mem => absurd mem List.not_mem_nil, ?_⟩
              rintro rrs ⟨⟩
              exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
            · cases h
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

/-- Step 4c keeps the answer section, and takes the alias from a CNAME record of it. -/
theorem analyze_alias {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {target : Name}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .alias target answers) :
    answers = response.Answer.filter (·.CLASS = .IN) ∧ ∃ rr ∈ answers, CNAME? rr = some target := by
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next found =>
            cases h
            obtain ⟨rr, mem, cname⟩ := List.exists_of_findSome?_eq_some found
            exact ⟨rfl, rr, (List.mem_filter.1 mem).1, cname⟩
          · split at h <;> cases h
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

/-- What steps 2 to 4 of the name server find for the query that the resolver sends. -/
theorem algorithm_answer (zones : List Zone) (SNAME : Name) (STYPE : TYPE) (n : Nat) :
    (NameServer.algorithm zones (query SNAME STYPE n)).Answer =
      (search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) true SNAME).Answer :=
  rfl

/-! ## An alias chain that was received whole -/

/--
Step 1 of the resolver's algorithm finds the answer for the name in the cache, after following so many CNAME
records of the cache.
-/
inductive Leads (answers : List RR) (STYPE : TYPE) : Name → Nat → Prop
  | data {name} :
      ((answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).filter (·.TYPE = STYPE)).isEmpty = false →
      Leads answers STYPE name 0
  | «alias» {name target steps} :
      ((answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).filter (·.TYPE = STYPE)).isEmpty = true →
      (answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).findSome? CNAME? = some target →
      Leads answers STYPE target steps → Leads answers STYPE name (steps + 1)

theorem Leads.congr {answers : List RR} {STYPE : TYPE} {a b : Name} {steps : Nat} (eq : a ≈ b)
    (h : Leads answers STYPE a steps) : Leads answers STYPE b steps := by
  have same : (fun rr : RR => decide (rr.CLASS = .IN ∧ rr.NAME ≈ a)) =
      fun rr : RR => decide (rr.CLASS = .IN ∧ rr.NAME ≈ b) := by
    funext rr
    exact decide_eq_decide.2 ⟨fun h => ⟨h.1, Setoid.trans h.2 eq⟩, fun h => ⟨h.1, Setoid.trans h.2 (Setoid.symm eq)⟩⟩
  cases h with
  | data some => exact .data (same ▸ some)
  | «alias» none found rest => exact .alias (same ▸ none) (same ▸ found) rest

/-- Such a request returns data, whatever else is in the state, if its counter allows the steps. -/
theorem request_leads (SBELT : List Address) (send : Address → Message → Option Message) (choice : Choice)
    {STYPE : TYPE} {name : Name} {steps : Nat} {state : State} (h : Leads state.CACHE.answers STYPE name steps) :
    ∀ counter, steps < counter → (request SBELT send choice counter name STYPE state).1 ≠ .failure := by
  induction h with
  | data some =>
    intro counter lt
    obtain ⟨counter, rfl⟩ : ∃ c, counter = c + 1 := ⟨counter - 1, by omega⟩
    rw [request.eq_2]
    dsimp only
    split
    · nofun
    · next none => exact absurd ((Decidable.not_not.1 none).symm.trans some) (by decide)
  | «alias» none found rest ih =>
    intro counter lt
    obtain ⟨counter, rfl⟩ : ∃ c, counter = c + 1 := ⟨counter - 1, by omega⟩
    rw [request.eq_2]
    dsimp only
    split
    · next some => exact absurd none some
    · rw [found]
      exact ih counter (by omega)

/-- The steps of a request that step 1 answers from the cache are steps along the aliases of the zones. -/
theorem Leads.steps_le {db : Database} {answers : List RR} (ok : CacheOK db answers) {STYPE : TYPE} {name : Name}
    {steps : Nat} (h : Leads answers STYPE name steps) : ∀ depth, AliasDepth db name depth → steps ≤ depth := by
  induction h with
  | data some => exact fun _ _ => Nat.zero_le _
  | «alias» none found rest ih =>
    intro depth has
    have isAlias := cache_alias ok found
    cases has with
    | none no => exact absurd isAlias (no _)
    | step all =>
      have := ih _ (all _ isAlias)
      omega

/-- A record that is not a CNAME record, among true answers, is at a name that is no alias. -/
theorem Rec.not_alias {db : Database} (wf : db.WellFormed) {answers : List RR} {rr : RR} (h : Rec db answers rr)
    (type : rr.TYPE ≠ .CNAME) : ¬ ∃ target, db.IsAlias rr.NAME target := by
  rintro ⟨target, zone', rr', authority', gives', rdata⟩
  rcases h with ⟨_, cname, -⟩ | ⟨zone, authority, none, -, -⟩
  · exact type (type_of_cname? cname)
  · obtain rfl := wf.authority_unique authority authority'
    exact none rr' gives' (type_of_rdata_cname rdata)

theorem isEmpty_false_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) : l.isEmpty = false := by
  cases l with
  | nil => cases h
  | cons => rfl

/--
An answer section that an alias led to has only CNAME records, or step 1 finds the answer in any true cache that
holds its records.
-/
theorem Chain.leads {db : Database} (wf : db.WellFormed) {STYPE : TYPE} (ne : STYPE ≠ .CNAME) {name : Name}
    {rrs : List RR} (chain : Chain db STYPE name rrs) :
    (∀ rr ∈ rrs, rr.TYPE = .CNAME) ∨
      ∀ cached, CacheOK db cached → (∀ rr ∈ rrs, rr.CLASS = .IN → rr ∈ cached) →
        ∃ steps, Leads cached STYPE name steps := by
  induction chain with
  | nil => exact .inl fun _ mem => absurd mem List.not_mem_nil
  | @data name zone rrs authority none data =>
    cases rrs with
    | nil => exact .inl fun _ mem => absurd mem List.not_mem_nil
    | cons rr rest =>
      refine .inr fun cached _ sub => ⟨0, .data (isEmpty_false_of_mem (x := rr) ?_)⟩
      obtain ⟨at_name, type, rr0, gives, eq⟩ := data.1 rr List.mem_cons_self
      have internet : rr.CLASS = .IN := by
        rw [eq]
        exact ((wf.zone _ authority.1.mem).CLASS rr0 gives.1).trans (wf.internet _ authority.1.mem)
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨⟨sub rr List.mem_cons_self internet, internet, at_name⟩, type⟩
  | @«alias» name rr target rest at_name internet cname isAlias _ ih =>
    rcases ih with all | leads
    · refine .inl fun x mem => ?_
      rcases List.mem_cons.1 mem with rfl | mem
      · exact type_of_cname? cname
      · exact all x mem
    · refine .inr fun cached ok sub => ?_
      obtain ⟨steps, rest_leads⟩ := leads cached ok fun x mem => sub x (List.mem_cons_of_mem _ mem)
      have none : ((cached.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).filter (·.TYPE = STYPE)).isEmpty
          = true := by
        rw [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem]
        intro x mem
        simp only [List.mem_filter, decide_eq_true_eq] at mem
        exact Rec.not_alias wf (ok x mem.1.1) (mem.2 ▸ ne) ⟨target, isAlias.congr (Setoid.symm mem.1.2.2)⟩
      cases found : (cached.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ name).findSome? CNAME? with
      | none =>
        have := List.findSome?_eq_none_iff.1 found rr (by
          simp only [List.mem_filter, decide_eq_true_eq]
          exact ⟨sub rr List.mem_cons_self internet, internet, at_name⟩)
        rw [cname] at this
        cases this
      | some other =>
        have same := wf.alias_unique isAlias (cache_alias ok found)
        exact ⟨steps + 1, .alias none found (same ▸ rest_leads)⟩

/--
After step 4c, for the response of a name server that holds zones of a well-formed database: the records to cache
are all CNAME records, or step 1 finds the answer for the canonical name in any true cache that holds them.
-/
theorem analyze_alias_leads {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) (SNAME : Name)
    (count : Int) (n : Nat) {target : Name} {answers : List RR}
    (h : analyze SNAME STYPE count (query SNAME STYPE n) (NameServer.algorithm zones (query SNAME STYPE n)) =
      .alias target answers) :
    (∀ rr ∈ answers, rr.TYPE = .CNAME) ∨
      ∀ cached, CacheOK db cached → (∀ rr ∈ answers, rr ∈ cached) → ∃ steps, Leads cached STYPE target steps := by
  have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
  have full := analyze_algorithm wf held type SNAME count n
  rw [h] at full
  obtain ⟨answers_eq, first, first_mem, first_cname⟩ := analyze_alias h
  rw [algorithm_answer] at answers_eq
  rcases search_spec wf held ne ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) true SNAME with
    ⟨-, -, empty⟩ | ⟨-, -, empty, -⟩ | ⟨-, -, rr, target', rest, eq, -, -, cname, isAlias, chain⟩ |
    ⟨-, -, zone, -, -, data⟩
  · rw [empty] at answers_eq
    subst answers_eq
    cases first_mem
  · rw [empty] at answers_eq
    subst answers_eq
    cases first_mem
  · rw [eq] at answers_eq
    have sub : ∀ x ∈ answers, x = rr ∨ x ∈ rest := fun x mem => by
      rw [answers_eq] at mem
      exact List.mem_cons.1 (List.mem_filter.1 mem).1
    rcases chain.leads wf ne with all | leads
    · refine .inl fun x mem => ?_
      rcases sub x mem with rfl | mem
      · exact type_of_cname? cname
      · exact all x mem
    · refine .inr fun cached ok has => ?_
      obtain ⟨steps, found⟩ := leads cached ok fun x mem internet => has x (by
        rw [answers_eq]
        simp only [List.mem_filter, decide_eq_true_eq]
        exact ⟨List.mem_cons_of_mem _ mem, internet⟩)
      exact ⟨steps, wf.alias_unique isAlias full.1 ▸ found⟩
  · rw [answers_eq] at first_mem
    exact absurd ((data.1 first (List.mem_filter.1 first_mem).1).2.1.symm.trans (type_of_cname? first_cname)) ne

end DNS
