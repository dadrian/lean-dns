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
    ∀ (QNAME : Name), QNAME ∈ db.spellings top →
      ∀ rr ∈ (search zones QTYPE .IN aliases QNAME).Answer,
        rr ∈ db.universe top ∧ (rr.TYPE = QTYPE ∨ rr.TYPE = .CNAME) := by
  induction aliases with
  | zero =>
    intro QNAME spelled rr mem
    rcases search_answer zones QTYPE 0 QNAME with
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
    intro QNAME spelled rr mem
    rcases search_answer zones QTYPE (aliases + 1) QNAME with
      empty | ⟨zone, zone_mem, data, data_eq, plain | ⟨r, r_mem, type, one | ⟨less, target, eq, cname, kept, pre, more⟩⟩⟩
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
      · exact ih target (Database.cname_spelled first cname) rr (pre.subset mem)

/-! ## The answer for a name that is no alias -/

/--
The answer section for a name that is no alias has only records at the name, and no more than the zones hold.
A name server may hold a zone many times over, so the bound is not on what it holds.
-/
theorem search_plain {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {QTYPE : TYPE} (type : QTYPE ≠ .CNAME) (aliases : Nat)
    {QNAME : Name} (plain : ¬ ∃ target, db.IsAlias QNAME target) :
    (search zones QTYPE .IN aliases QNAME).Answer.length ≤ db.records.length + 1 ∧
      ∀ rr ∈ (search zones QTYPE .IN aliases QNAME).Answer, rr.NAME ≈ QNAME := by
  rcases search_spec wf held type aliases QNAME with
    ⟨-, -, empty⟩ | ⟨-, -, empty, -⟩ | ⟨-, -, rr, target, rest, -, -, -, -, isAlias, -⟩ |
    ⟨-, -, zone, authority, none, data⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
  · rw [empty]
    exact ⟨Nat.zero_le _, fun _ mem => absurd mem List.not_mem_nil⟩
  · exact absurd ⟨target, isAlias⟩ plain
  · refine ⟨?_, fun rr mem => (data.1 rr mem).1⟩
    rcases search_answer zones QTYPE aliases QNAME with
      empty | ⟨zone', zone_mem, found, found_eq, all | ⟨r, r_mem, cname, one | ⟨less, target, eq, -, kept, -, more⟩⟩⟩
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
          refine ⟨nofun, fun rr mem => ?_, ?_⟩
          · simp only [List.mem_filter, decide_eq_true_eq] at mem
            exact ⟨mem.1.1, mem.1.2⟩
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
Step 4c keeps only CNAME records of the answer section at the name, in the Internet class (RFC 2181, 5.4.1), and
takes the alias from one of them.
-/
theorem analyze_alias {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message} {target : Name}
    {answers : List RR} (h : analyze SNAME STYPE count query response = .alias target answers) :
    (∀ rr ∈ answers, rr ∈ response.Answer ∧ rr.CLASS = .IN ∧ rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME) ∧
      ∃ rr ∈ answers, CNAME? rr = some target := by
  have key : ∀ {target : Name}, List.findSome? CNAME? (List.filter (fun rr => decide (rr.NAME ≈ SNAME))
        (List.filter (fun x => decide (x.CLASS = CLASS.IN)) response.Answer)) = some target →
      (∀ rr ∈ List.filter (fun rr => decide (rr.NAME ≈ SNAME ∧ rr.TYPE = TYPE.CNAME))
          (List.filter (fun x => decide (x.CLASS = CLASS.IN)) response.Answer),
        rr ∈ response.Answer ∧ rr.CLASS = .IN ∧ rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME) ∧
      ∃ rr ∈ List.filter (fun rr => decide (rr.NAME ≈ SNAME ∧ rr.TYPE = TYPE.CNAME))
          (List.filter (fun x => decide (x.CLASS = CLASS.IN)) response.Answer), CNAME? rr = some target := by
    intro target found
    refine ⟨fun rr mem => ?_, ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at mem
      exact ⟨mem.1.1, mem.1.2, mem.2⟩
    · obtain ⟨rr, mem, cname⟩ := List.exists_of_findSome?_eq_some found
      simp only [List.mem_filter, decide_eq_true_eq] at mem
      refine ⟨rr, ?_, cname⟩
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨mem.1, mem.2, type_of_cname? cname⟩
  unfold analyze at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · next found => cases h; exact key found
        · cases h
      · split at h
        · cases h
        · split at h
          · next found => cases h; exact key found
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
      (search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME).Answer :=
  rfl

theorem isEmpty_false_of_mem {α : Type} {l : List α} {x : α} (h : x ∈ l) : l.isEmpty = false := by
  cases l with
  | nil => cases h
  | cons => rfl

end DNS
