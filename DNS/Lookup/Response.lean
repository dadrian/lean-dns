import DNS.Lookup.NameServer

/-!
# What the resolver makes of a response, for the proof of the lookup theorem

This file is ours. It states what a resolver may keep in its cache (`CacheOK`) and what a request may return
(`ResultOK`), and shows that step 4 of the resolver's algorithm (RFC 1034, 5.3.3) draws only this from the
response of a name server that holds zones of a well-formed database. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-- The type of the record that holds an address. -/
def Address.TYPE : Address → DNS.TYPE
  | .IPv4 _ => .A
  | .IPv6 _ => .AAAA

theorem type_of_address {rr : RR} {a : Address} (h : rr.address? = some a) : rr.TYPE = a.TYPE ∧ rr.CLASS = .IN := by
  obtain ⟨_, cls, _, data⟩ := rr
  cases cls <;> cases data <;> simp_all [RR.address?, RR.TYPE, RDATA.TYPE, Address.TYPE] <;> subst h <;> rfl

theorem type_of_cname? {rr : RR} {target : Name} (h : CNAME? rr = some target) : rr.TYPE = .CNAME := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> first | rfl | cases h

/--
A record that the resolver may keep among the answers of its cache `answers`: a CNAME record whose owner is an
alias for its target, or one of the records that the authoritative zone gives for its owner, which is no alias,
when the cache has all the records of that type that the zone gives for the owner.
-/
def Rec (db : Database) (answers : List RR) (rr : RR) : Prop :=
  (∃ target, CNAME? rr = some target ∧ db.IsAlias rr.NAME target) ∨
  ∃ zone, db.IsAuthority rr.NAME zone ∧ (∀ rr0, Zone.Gives zone rr.NAME rr0 → rr0.TYPE ≠ .CNAME) ∧
    (∃ rr0, Zone.Gives zone rr.NAME rr0 ∧ rr = renamed rr0 rr.NAME) ∧
    ∀ rr0, Zone.Gives zone rr.NAME rr0 → rr0.TYPE = rr.TYPE →
      ∃ rr' ∈ answers, rr'.NAME ≈ rr.NAME ∧ rr' = renamed rr0 rr'.NAME

/-- The answers of a cache are all true, and complete for each name and type that they have. -/
def CacheOK (db : Database) (answers : List RR) : Prop := ∀ rr ∈ answers, Rec db answers rr

theorem Rec.mono {db : Database} {a b : List RR} {rr : RR} (sub : ∀ x ∈ a, x ∈ b) (h : Rec db a rr) :
    Rec db b rr :=
  h.imp id fun ⟨zone, authority, plain, sound, complete⟩ =>
    ⟨zone, authority, plain, sound, fun rr0 gives type =>
      let ⟨rr', mem, eq⟩ := complete rr0 gives type
      ⟨rr', sub rr' mem, eq⟩⟩

/-- The records of the other classes can be left out. -/
theorem Rec.filter {db : Database} (wf : db.WellFormed) {answers : List RR} {rr : RR} (h : Rec db answers rr) :
    Rec db (answers.filter (·.CLASS = .IN)) rr := by
  refine h.imp id fun ⟨zone, authority, plain, sound, complete⟩ =>
    ⟨zone, authority, plain, sound, fun rr0 gives type => ?_⟩
  obtain ⟨rr', mem, eq⟩ := complete rr0 gives type
  refine ⟨rr', ?_, eq⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨mem, (congrArg RR.CLASS eq.2).trans
    (((wf.zone _ authority.1.mem).CLASS rr0 gives.1).trans (wf.internet _ authority.1.mem))⟩

/-- A CNAME record that may be kept is an alias of the database, whatever else the cache has. -/
theorem Rec.of_cname {db : Database} {a : List RR} {rr : RR} (h : Rec db a rr) (type : rr.TYPE = .CNAME)
    (b : List RR) : Rec db b rr := by
  rcases h with alias | ⟨zone, -, plain, ⟨rr0, gives, eq⟩, -⟩
  · exact .inl alias
  · exact absurd (by rw [eq, renamed_type] at type; exact type) (plain rr0 gives)

theorem CacheOK.filter {db : Database} (wf : db.WellFormed) {answers : List RR} (h : CacheOK db answers) :
    CacheOK db (answers.filter (·.CLASS = .IN)) :=
  fun rr mem => (h rr (List.mem_filter.1 mem).1).filter wf

theorem mem_add {cached more : List RR} {rr : RR} : rr ∈ CACHE.add cached more ↔ rr ∈ cached ∨ rr ∈ more := by
  unfold CACHE.add
  induction more generalizing cached with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : x ∈ cached <;>
      simp only [h, ↓reduceIte, List.mem_append, List.mem_cons] <;> grind

/-- The cache stays true when the resolver adds records that are true together. -/
theorem CacheOK.add {db : Database} {cached more : List RR} (h : CacheOK db cached) (h' : CacheOK db more) :
    CacheOK db (CACHE.add cached more) := by
  intro rr mem
  rcases mem_add.1 mem with old | new
  · exact (h rr old).mono fun x mem' => mem_add.2 (.inl mem')
  · exact (h' rr new).mono fun x mem' => mem_add.2 (.inr mem')

/-- An answer section that the name server builds for a name is true. -/
theorem Chain.cacheOK {db : Database} {type : TYPE} {name : Name} {rrs : List RR} (chain : Chain db type name rrs) :
    CacheOK db rrs := by
  induction chain with
  | nil => exact fun _ mem => absurd mem List.not_mem_nil
  | @data name zone rrs authority plain data =>
    intro rr mem
    obtain ⟨at_name, type, rr0, gives, eq⟩ := data.1 rr mem
    have back := Setoid.symm at_name
    refine .inr ⟨zone, authority.congr back, fun rr0 gives => plain rr0 (gives.congr at_name),
      ⟨rr0, gives.congr back, eq⟩, fun rr0' gives' type' => ?_⟩
    obtain ⟨rr', mem', eq'⟩ := data.2 rr0' (gives'.congr at_name) (type'.trans type)
    exact ⟨rr', mem', Setoid.trans (data.1 rr' mem').1 back, eq'⟩
  | alias at_name _ cname isAlias _ ih =>
    intro rr mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl ⟨_, cname, isAlias.congr (Setoid.symm at_name)⟩
    · exact (ih rr mem).mono fun x mem' => List.mem_cons_of_mem _ mem'

/-- The records of an answer section for a name are at the name, or at a name that it is an alias for. -/
theorem Chain.names {db : Database} {type : TYPE} {name : Name} {rrs : List RR} (chain : Chain db type name rrs) :
    ∀ rr ∈ rrs, rr.NAME ≈ name ∨ ∃ other, Relation.TransGen db.IsAlias name other ∧ rr.NAME ≈ other := by
  induction chain with
  | nil => exact fun _ mem => absurd mem List.not_mem_nil
  | data _ _ data => exact fun rr mem => .inl (data.1 rr mem).1
  | alias at_name _ _ isAlias _ ih =>
    intro rr mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl at_name
    · rcases ih rr mem with at_target | ⟨other, chain, at_other⟩
      · exact .inr ⟨_, .single isAlias, at_target⟩
      · exact .inr ⟨other, .trans (.single isAlias) chain, at_other⟩

/-- A request may return this for a name and a type: the truth, or a failure. -/
def ResultOK (db : Database) (SNAME : Name) (STYPE : TYPE) : Result → Prop
  | .data rrs => ∀ a, (∃ rr ∈ rrs, rr.address? = some a) ↔ db.HasAddress SNAME a ∧ a.TYPE = STYPE
  | .nameError => ∀ a, ¬ db.HasAddress SNAME a
  | .failure => True

/-- What step 4 may make of a response: an answer that is the truth, an alias of the database, true records. -/
def AnalysisOK (db : Database) (SNAME : Name) (STYPE : TYPE) : Analysis → Prop
  | .answer result answers => ResultOK db SNAME STYPE result ∧ CacheOK db answers
  | .alias target answers => db.IsAlias SNAME target ∧ CacheOK db answers
  | _ => True

/--
What step 4 may make of the response of a name server that is honest and does not fail: as `AnalysisOK`, and if
the response has authority, an answer or an alias.
-/
def AnalysisGood (db : Database) (SNAME : Name) (STYPE : TYPE) (authoritative : Bool) : Analysis → Prop
  | .answer result answers => ResultOK db SNAME STYPE result ∧ CacheOK db answers
  | .alias target answers => db.IsAlias SNAME target ∧ CacheOK db answers
  | _ => authoritative = false

theorem AnalysisGood.ok {db : Database} {SNAME : Name} {STYPE : TYPE} {authoritative : Bool}
    {analysis : Analysis} (h : AnalysisGood db SNAME STYPE authoritative analysis) :
    AnalysisOK db SNAME STYPE analysis := by
  cases analysis <;> first | exact h | trivial

/-- The response that the name server makes of what steps 2 to 4 found, with any additional section. -/
def respond (query : Message) (found : Found) (Additional : List RR) : Message where
  Header := { query.Header with
    QR := true, AA := found.authoritative, TC := false, RA := false
    RCODE := if found.nameError then .NameError else .NoError }
  Question := query.Question
  Answer := found.Answer
  Authority := found.Authority
  Additional := Additional

theorem analyze_respond {db : Database} (wf : db.WellFormed) {STYPE : TYPE} (ne : STYPE ≠ .CNAME) (SNAME : Name)
    (count : Int) (n : BitVec 16) (found : Found) (Additional : List RR)
    (spec : (found.authoritative = false ∧ found.nameError = false ∧ found.Answer = []) ∨
      (found.authoritative = true ∧ found.nameError = true ∧ found.Answer = [] ∧
        ∃ zone, db.IsAuthority SNAME zone ∧ ∀ rr0, ¬ Zone.Gives zone SNAME rr0) ∨
      (found.authoritative = true ∧
        (found.nameError = true → ∃ target, db.IsAlias SNAME target ∧ Missing db target) ∧
        ∃ rr target rest, found.Answer = rr :: rest ∧
        rr.NAME ≈ SNAME ∧ rr.CLASS = .IN ∧ CNAME? rr = some target ∧ db.IsAlias SNAME target ∧
        Chain db STYPE target rest) ∨
      (found.authoritative = true ∧ found.nameError = false ∧ ∃ zone, db.IsAuthority SNAME zone ∧
        (∀ rr0, Zone.Gives zone SNAME rr0 → rr0.TYPE ≠ .CNAME) ∧ DataAt zone SNAME STYPE found.Answer)) :
    AnalysisGood db SNAME STYPE found.authoritative
      (analyze SNAME STYPE count (query SNAME STYPE n) (respond (query SNAME STYPE n) found Additional)) := by
  obtain ⟨authoritative, nameError, Answer, Authority, Additional'⟩ := found
  dsimp only at spec
  rcases spec with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, zone, authority, nothing⟩ |
    ⟨rfl, missing, rr, target, rest, rfl, at_name, cls, cname, isAlias, chain⟩ |
    ⟨rfl, rfl, zone, authority, plain, data⟩
  · simp [analyze, respond, query]
    split
    · split <;> rfl
    · rfl
  · simp [analyze, respond, query]
    refine ⟨fun a has => ?_, fun _ mem => absurd mem List.not_mem_nil⟩
    obtain ⟨rr, gives, -⟩ :=
      (wf.hasAddress_iff_gives authority (fun rr0 gives => absurd gives (nothing rr0)) a).1 has
    exact nothing rr gives
  · have no_rest : ∀ x ∈ rest, ¬ x.NAME ≈ SNAME := by
      intro x mem at_s
      rcases chain.names x mem with at_target | ⟨other, trans, at_other⟩
      · exact wf.noLoop _ _ (.single isAlias) (Setoid.trans (Setoid.symm at_s) at_target)
      · exact wf.noLoop _ _ (.trans (.single isAlias) trans) (Setoid.trans (Setoid.symm at_s) at_other)
    have type_rr := type_of_cname? cname
    -- Of the answer section, the resolver keeps the CNAME record at SNAME alone (RFC 2181, 5.4.1).
    have ok : ∀ l : List RR, (∀ x ∈ l, x ∈ rr :: rest ∧ x.TYPE = .CNAME) → CacheOK db l := fun l sub x mem =>
      ((Chain.alias at_name cls cname isAlias chain).cacheOK x (sub x mem).1).of_cname (sub x mem).2 _
    have kept : ∀ x, x ∈ List.filter (fun rr => decide (rr.NAME ≈ SNAME) && decide (rr.TYPE = TYPE.CNAME))
        (rr :: List.filter (fun x => decide (x.CLASS = CLASS.IN)) rest) → x ∈ rr :: rest ∧ x.TYPE = .CNAME := by
      intro x mem
      simp only [List.mem_filter, List.mem_cons, decide_eq_true_eq, Bool.and_eq_true] at mem
      exact ⟨List.mem_cons.2 (mem.1.imp id (·.1)), mem.2.2⟩
    have first : List.findSome? CNAME? (List.filter (fun rr => decide (rr.NAME ≈ SNAME))
        (rr :: List.filter (fun x => decide (x.CLASS = CLASS.IN)) rest)) = some target := by
      simp only [List.filter_cons, at_name, decide_true, ↓reduceIte, List.findSome?_cons, cname]
    cases nameError <;> simp [analyze, respond, query, cls]
    · split
      · next h =>
        obtain ⟨x, mem, -, at_s, -⟩ := h fun _ type => ne (type.symm.trans type_rr)
        exact absurd at_s (no_rest x mem)
      · rw [first]
        exact ⟨isAlias, ok _ kept⟩
    · rw [first]
      exact ⟨isAlias, ok _ kept⟩
  · simp [analyze, respond, query]
    have key : ∀ a, (∃ rr ∈ Answer, rr.address? = some a) ↔ db.HasAddress SNAME a ∧ a.TYPE = STYPE := by
      intro a
      constructor
      · rintro ⟨rr, mem, address⟩
        obtain ⟨-, type, rr0, gives, eq⟩ := data.1 rr mem
        rw [eq, renamed_address] at address
        exact ⟨(wf.hasAddress_iff_gives authority plain a).2 ⟨rr0, gives, address⟩,
          ((type_of_address address).1.symm.trans (congrArg RR.TYPE eq).symm).trans type⟩
      · rintro ⟨has, type⟩
        obtain ⟨rr0, gives, address⟩ := (wf.hasAddress_iff_gives authority plain a).1 has
        obtain ⟨rr, mem, eq⟩ := data.2 rr0 gives ((type_of_address address).1.trans type)
        exact ⟨rr, mem, by rw [eq, renamed_address, address]⟩
    have internet : ∀ rr ∈ Answer, rr.CLASS = .IN := by
      intro rr mem
      obtain ⟨-, -, rr0, gives, eq⟩ := data.1 rr mem
      exact (congrArg RR.CLASS eq).trans
        (((wf.zone _ authority.1.mem).CLASS rr0 gives.1).trans (wf.internet _ authority.1.mem))
    have ok : CacheOK db (Answer.filter (·.CLASS = .IN)) := (Chain.data authority plain data).cacheOK.filter wf
    have same : List.filter (fun a => decide (a.NAME ≈ SNAME) && decide (a.TYPE = STYPE) && decide (a.CLASS = .IN))
        Answer = Answer.filter (·.CLASS = .IN) :=
      List.filter_congr fun x mem => by simp [(data.1 x mem).1, (data.1 x mem).2.1]
    split
    · refine ⟨fun a => ?_, same ▸ ok⟩
      rw [← key a]
      constructor
      · rintro ⟨rr, mem, address⟩
        exact ⟨rr, (List.mem_filter.1 mem).1, address⟩
      · rintro ⟨rr, mem, address⟩
        refine ⟨rr, List.mem_filter.2 ⟨mem, ?_⟩, address⟩
        simp [(data.1 rr mem).1, (data.1 rr mem).2.1, internet rr mem]
    · have none : List.findSome? CNAME?
          (List.filter (fun a => decide (a.NAME ≈ SNAME) && decide (a.CLASS = CLASS.IN)) Answer) = none := by
        refine List.findSome?_eq_none_iff.2 fun x mem => ?_
        cases cname : CNAME? x with
        | none => rfl
        | some target =>
          exact absurd ((type_of_cname? cname).symm.trans (data.1 x (List.mem_filter.1 mem).1).2.1).symm ne
      next no_data =>
      have empty : Answer = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun rr mem => no_data ⟨rr, mem, ?_⟩
        exact ⟨(data.1 rr mem).1, (data.1 rr mem).2.1, internet rr mem⟩
      subst empty
      simp only [none, ↓reduceIte]
      exact ⟨fun a => by simpa using key a, fun _ mem => absurd mem List.not_mem_nil⟩

/--
What step 4 of the resolver's algorithm makes of the response of a name server that holds zones of a well-formed
database, to a query for the addresses of a name: an answer is the truth, an alias is one of the database, and
the records to cache are true.
-/
theorem analyze_honest {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) (SNAME : Name)
    (count : Int) (n : BitVec 16) :
    AnalysisGood db SNAME STYPE
      (search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME).authoritative
      (analyze SNAME STYPE count (query SNAME STYPE n) (NameServer.algorithm zones (query SNAME STYPE n))) := by
  have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
  have spec := search_spec wf held ne ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME
  have eq : NameServer.algorithm zones (query SNAME STYPE n) =
      respond (query SNAME STYPE n)
        (search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME)
        ((search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME).Additional ++
          ((search zones STYPE .IN ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) SNAME).Answer.filterMap
            NSDNAME?).flatMap (addresses zones .IN)) := by
    rfl
  rw [eq]
  exact analyze_respond wf ne SNAME count n _ _ spec

/-- A response that carries a failure is of no use to step 4. -/
theorem analyze_failure (SNAME : Name) (STYPE : TYPE) (count : Int) (query : Message) (code : Rfc1035.Failure) :
    analyze SNAME STYPE count query (code.response query) = .bizarre := by
  cases code <;> simp [analyze, Rfc1035.Failure.response]

end DNS
