import DNS.Lookup.Bounds
import DNS.Lookup.Safety

/-!
# What a response adds to the cache, for the proof of the lookup theorem

This file is ours. It has what the proof that a lookup does not fail needs to know of the records that step 4 of
the resolver's algorithm (RFC 1034, 5.3.3) caches: how their owners are spelt, which types they have, how many
there are, and that step 4c keeps CNAME records alone.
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
The names that a request can be for, in a lookup of the addresses of `top`: all the names. Before DNAME these were
`top`, the canonical names in the CNAME records of the zones and the names of name servers in their NS records. A
DNAME record leads from each name below its owner to another name (RFC 6672, 2.2), so the proof takes them all:
it needs only that they are finitely many.
-/
def Database.spellings (_db : Database) (_top : Name) : List Name := Name.all

theorem Database.mem_spellings (db : Database) (top name : Name) : name ∈ db.spellings top := name.mem_all

/--
The records that a response can hold, in a lookup of the addresses of `top`: the records of the zones, with their
owners or with one of the names that a request can be for (steps 3a and 3c of RFC 1034, 4.3.2), and the CNAME
records synthesized from their DNAME records (RFC 6672, 3.1).
-/
def Database.universe (db : Database) (top : Name) : List RR :=
  db.records ++ (db.records.flatMap fun rr => (db.spellings top).map (renamed rr)) ++
    db.records.flatMap fun rr => (db.spellings top).filterMap (Rfc6672.synthesized rr)

theorem Database.mem_universe {db : Database} {top : Name} {rr : RR} :
    rr ∈ db.universe top ↔ rr ∈ db.records ∨ (∃ r ∈ db.records, ∃ name, rr = renamed r name) ∨
      ∃ r ∈ db.records, ∃ name, Rfc6672.synthesized r name = some rr := by
  simp only [Database.universe, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filterMap]
  constructor
  · rintro ((h | ⟨r, mem, name, -, rfl⟩) | ⟨r, mem, name, -, eq⟩)
    · exact .inl h
    · exact .inr (.inl ⟨r, mem, name, rfl⟩)
    · exact .inr (.inr ⟨r, mem, name, eq⟩)
  · rintro (h | ⟨r, mem, name, rfl⟩ | ⟨r, mem, name, eq⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨r, mem, name, db.mem_spellings top name, rfl⟩)
    · exact .inr ⟨r, mem, name, db.mem_spellings top name, eq⟩

theorem Database.cname_spelled {db : Database} {top : Name} {rr : RR} {target : Name}
    (_mem : rr ∈ db.universe top) (_cname : CNAME? rr = some target) : target ∈ db.spellings top :=
  db.mem_spellings top target

theorem Database.nsdname_spelled {db : Database} {top : Name} {rr : RR} {host : Name}
    (_mem : rr ∈ db.universe top) (_ns : NSDNAME? rr = some host) : host ∈ db.spellings top :=
  db.mem_spellings top host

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
    (_spelled : QNAME ∈ db.spellings top) {data : List RR} (h : dataFor zone QNAME = some data) {rr : RR}
    (mem : rr ∈ data) : rr ∈ db.universe top := by
  rcases mem_dataFor h mem with mem | ⟨r, r_mem, rfl⟩
  · exact Database.mem_universe.2 (.inl (db.mem_records zone_mem mem))
  · exact Database.mem_universe.2 (.inr (.inl ⟨r, db.mem_records zone_mem r_mem, QNAME, rfl⟩))

/--
The records of an answer section are records of the zones, with their owners or with a name that a request can be
for, or CNAME records synthesized from their DNAME records, and each is of the type of the query, a CNAME record
or a DNAME record.
-/
theorem search_universe {db : Database} {zones : List Zone} (held : ∀ zone ∈ zones, zone ∈ db.zones) (top : Name)
    (QTYPE : TYPE) (aliases : Nat) :
    ∀ (QNAME : Name), QNAME ∈ db.spellings top →
      ∀ rr ∈ (search zones QTYPE .IN aliases QNAME).Answer,
        rr ∈ db.universe top ∧ (rr.TYPE = QTYPE ∨ rr.TYPE = .CNAME ∨ rr.TYPE = .DNAME) := by
  have made {dname : RR} {QNAME target : Name} {zone : Zone} (zone_mem : zone ∈ zones) (mem : dname ∈ zone.RRs)
      (eq : Rfc6672.redirected QNAME dname = some target) :
      Rfc6672.synthesize dname QNAME target ∈ db.universe top :=
    Database.mem_universe.2 (.inr (.inr ⟨dname, db.mem_records (held zone zone_mem) mem, QNAME, by
      simp only [Rfc6672.synthesized, eq, Option.map_some]⟩))
  induction aliases with
  | zero =>
    intro QNAME spelled rr mem
    rcases search_answer zones QTYPE 0 QNAME with
      empty | ⟨zone, zone_mem, data, data_eq, plain | ⟨r, r_mem, type, one | ⟨less, _, eq, -⟩⟩⟩ |
      ⟨zone, zone_mem, dname, dname_mem, type, -, one | ⟨target, eq, two | ⟨less, eq', -⟩⟩⟩
    · rw [empty] at mem
      cases mem
    · rw [plain] at mem
      simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq mem.1, .inl mem.2⟩
    · rw [one] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq r_mem, .inr (.inl type)⟩
    · omega
    · rw [one] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨Database.mem_universe.2 (.inl (db.mem_records (held zone zone_mem) dname_mem)), .inr (.inr type)⟩
    · rw [two] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨Database.mem_universe.2 (.inl (db.mem_records (held zone zone_mem) dname_mem)), .inr (.inr type)⟩
      · exact ⟨made zone_mem dname_mem eq, .inr (.inl rfl)⟩
    · omega
  | succ aliases ih =>
    intro QNAME spelled rr mem
    rcases search_answer zones QTYPE (aliases + 1) QNAME with
      empty | ⟨zone, zone_mem, data, data_eq, plain | ⟨r, r_mem, type, one | ⟨less, target, eq, cname, kept, pre, more⟩⟩⟩ |
      ⟨zone, zone_mem, dname, dname_mem, type, -, one | ⟨target, eq, two | ⟨less, eq', kept, pre, more⟩⟩⟩
    · rw [empty] at mem
      cases mem
    · rw [plain] at mem
      simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq mem.1, .inl mem.2⟩
    · rw [one] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨dataFor_universe (held zone zone_mem) spelled data_eq r_mem, .inr (.inl type)⟩
    · obtain rfl : less = aliases := by omega
      have first := dataFor_universe (held zone zone_mem) spelled data_eq r_mem
      rw [more] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨first, .inr (.inl type)⟩
      · exact ih target (db.mem_spellings top target) rr (pre.subset mem)
    · rw [one] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact ⟨Database.mem_universe.2 (.inl (db.mem_records (held zone zone_mem) dname_mem)), .inr (.inr type)⟩
    · rw [two] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · exact ⟨Database.mem_universe.2 (.inl (db.mem_records (held zone zone_mem) dname_mem)), .inr (.inr type)⟩
      · exact ⟨made zone_mem dname_mem eq, .inr (.inl rfl)⟩
    · obtain rfl : less = aliases := by omega
      rw [more] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨Database.mem_universe.2 (.inl (db.mem_records (held zone zone_mem) dname_mem)), .inr (.inr type)⟩
      · rcases List.mem_cons.1 mem with rfl | mem
        · exact ⟨made zone_mem dname_mem eq, .inr (.inl rfl)⟩
        · exact ih target (db.mem_spellings top target) rr (pre.subset mem)

/-! ## The answer for a name that is no alias -/

/--
The answer section for a name that is no alias is no longer than what the zones hold, and has only records at the
name, or one DNAME record, with which the name would become too long (RFC 6672, 2.2).
A name server may hold a zone many times over, so the bound is not on what it holds.
-/
theorem search_plain {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {QTYPE : TYPE} (type : QTYPE ≠ .CNAME) (aliases : Nat)
    {QNAME : Name} (plain : ¬ ∃ target, db.IsAlias QNAME target) :
    (search zones QTYPE .IN aliases QNAME).Answer.length ≤ db.records.length + 1 ∧
      ∀ rr ∈ (search zones QTYPE .IN aliases QNAME).Answer, rr.NAME ≈ QNAME ∨ rr.TYPE = .DNAME := by
  rcases search_spec wf held type aliases QNAME with
    ⟨-, -, -, empty⟩ | ⟨-, -, empty, -⟩ | ⟨-, -, pre, rr, target, rest, -, -, -, -, -, isAlias, -⟩ |
    ⟨-, -, -, zone, authority, none, data⟩ | ⟨-, -, -, ⟨d, one, dname, -⟩, -⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
  · exact absurd ⟨target, isAlias⟩ plain
  · refine ⟨?_, fun rr mem => .inl (data.1 rr mem).1⟩
    rcases search_answer zones QTYPE aliases QNAME with
      empty | ⟨zone', zone_mem, found, found_eq, all | ⟨r, r_mem, cname, one | ⟨less, target, eq, -, kept, -, more⟩⟩⟩ |
      ⟨_, _, d, _, dname, below, one | ⟨_, _, two | ⟨_, _, _, _, more⟩⟩⟩
    · rw [empty]
      exact Nat.zero_le _
    · rw [all]
      have := List.length_filter_le (fun rr : RR => decide (rr.TYPE = QTYPE)) found
      have := dataFor_length found_eq
      have : zone'.RRs.length ≤ db.records.length := length_le_flatMap (held zone' zone_mem)
      omega
    · rw [one, List.length_singleton]
      omega
    · have : r ∈ (search zones QTYPE .IN aliases QNAME).Answer := by
        rw [more]
        exact List.mem_cons_self
      exact absurd ((data.1 r this).2.1.symm.trans cname) type
    · rw [one, List.length_singleton]
      omega
    · have : d ∈ (search zones QTYPE .IN aliases QNAME).Answer := by
        rw [two]
        exact List.mem_cons_self
      exact absurd (Setoid.symm (data.1 d this).1) below.2
    · have : d ∈ (search zones QTYPE .IN aliases QNAME).Answer := by
        rw [more]
        exact List.mem_cons_self
      exact absurd (Setoid.symm (data.1 d this).1) below.2
  · rw [one]
    refine ⟨by simp, fun rr mem => ?_⟩
    obtain rfl := List.mem_singleton.1 mem
    exact .inr dname

/-! ## What step 4 keeps of a response -/

/--
An answer of step 4a is no failure, its records to cache are records of the answer section at the name, in the
Internet class, and the data that it returns are among them.
-/
theorem analyze_answer {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {result : Result}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .answer result answers) :
    result ≠ .failure ∧ (∀ rr ∈ answers, rr ∈ response.Answer ∧ rr.CLASS = .IN ∧ rr.NAME ≈ SNAME) ∧
      ∀ rrs, result = .data rrs →
        rrs.length ≤ response.Answer.length ∧ ∀ rr ∈ rrs, rr ∈ answers ∧ rr.NAME ≈ SNAME := by
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · cases h
          exact ⟨nofun, fun _ mem => absurd mem List.not_mem_nil, nofun⟩
      · split at h
        · cases h
        · cases h
          exact ⟨nofun, fun _ mem => absurd mem List.not_mem_nil, nofun⟩
      · split at h
        · cases h
          refine ⟨nofun, fun rr mem => ?_, ?_⟩
          · simp only [List.mem_filter, decide_eq_true_eq] at mem
            exact ⟨mem.1.1, mem.1.2, mem.2.1⟩
          · rintro rrs ⟨⟩
            refine ⟨?_, fun rr mem => ?_⟩
            · exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
            · exact ⟨mem, by simp only [List.mem_filter, decide_eq_true_eq] at mem; exact mem.2.1⟩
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

/--
Steps 4c and 4d keep only records of the answer section in the Internet class: the CNAME records at the name
(RFC 2181, 5.4.1), or the DNAME records above it (RFC 6672, 3.4.1).
-/
theorem analyze_alias {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {target : Name}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .alias target answers) :
    ∀ rr ∈ answers, rr ∈ response.Answer ∧ rr.CLASS = .IN ∧
      ((rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME) ∨ (rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME)) := by
  have key : ∀ rr ∈ (if (List.filter (fun rr => decide (rr.TYPE = TYPE.DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME))
          (List.filter (fun x => decide (x.CLASS = CLASS.IN)) response.Answer)).isEmpty then
        List.filter (fun rr => decide (rr.NAME ≈ SNAME ∧ rr.TYPE = TYPE.CNAME))
          (List.filter (fun x => decide (x.CLASS = CLASS.IN)) response.Answer)
        else List.filter (fun rr => decide (rr.TYPE = TYPE.DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME))
          (List.filter (fun x => decide (x.CLASS = CLASS.IN)) response.Answer)),
      rr ∈ response.Answer ∧ rr.CLASS = .IN ∧
        ((rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME) ∨ (rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME)) := by
    intro rr mem
    split at mem
    · simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨mem.1.1, mem.1.2, .inl mem.2⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨mem.1.1, mem.1.2, .inr mem.2⟩
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h; exact key
        · cases h
      · split at h
        · cases h; exact key
        · cases h
      · split at h
        · cases h
        · split at h
          · cases h; exact key
          · split at h <;> cases h
      · cases h
    · split at h
      · split at h
        · split at h <;> cases h
        · cases h
      · cases h

/-- What steps 2 to 4 of the name server find for the query that the resolver sends. -/
theorem algorithm_answer (zones : List Zone) (SNAME : Name) (STYPE : TYPE) (n : BitVec 16) :
    (NameServer.algorithm zones (query SNAME STYPE n)).Answer =
      (search zones STYPE .IN (aliasLimit zones) SNAME).Answer :=
  rfl

theorem isEmpty_false_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) : l.isEmpty = false := by
  cases l with
  | nil => cases h
  | cons => rfl

end DNS
