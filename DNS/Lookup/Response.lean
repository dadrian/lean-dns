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
when the cache has all the records of that type that the zone gives for the owner, or a DNAME record of a zone
(RFC 6672, 3.4.1), with the owner that it has there.
-/
def Rec (db : Database) (answers : List RR) (rr : RR) : Prop :=
  (∃ target, CNAME? rr = some target ∧ db.IsAlias rr.NAME target) ∨
  (rr.TYPE ≠ .DNAME ∧ ∃ zone, db.IsAuthority rr.NAME zone ∧ (∀ rr0, Zone.Gives zone rr.NAME rr0 → rr0.TYPE ≠ .CNAME) ∧
    (∃ rr0, Zone.Gives zone rr.NAME rr0 ∧ rr = renamed rr0 rr.NAME) ∧
    ∀ rr0, Zone.Gives zone rr.NAME rr0 → rr0.TYPE = rr.TYPE →
      ∃ rr' ∈ answers, rr'.NAME ≈ rr.NAME ∧ rr' = renamed rr0 rr'.NAME) ∨
  (rr.TYPE = .DNAME ∧ ∃ zone ∈ db.zones, rr ∈ zone.RRs)

/-- The answers of a cache are all true, and complete for each name and type that they have. -/
def CacheOK (db : Database) (answers : List RR) : Prop := ∀ rr ∈ answers, Rec db answers rr

theorem Rec.mono {db : Database} {a b : List RR} {rr : RR} (sub : ∀ x ∈ a, x ∈ b) (h : Rec db a rr) :
    Rec db b rr :=
  h.imp id (Or.imp_left fun ⟨type, zone, authority, plain, sound, complete⟩ =>
    ⟨type, zone, authority, plain, sound, fun rr0 gives type =>
      let ⟨rr', mem, eq⟩ := complete rr0 gives type
      ⟨rr', sub rr' mem, eq⟩⟩)

/-- The records of the other classes can be left out. -/
theorem Rec.filter {db : Database} (wf : db.WellFormed) {answers : List RR} {rr : RR} (h : Rec db answers rr) :
    Rec db (answers.filter (·.CLASS = .IN)) rr := by
  refine h.imp id (Or.imp_left fun ⟨type, zone, authority, plain, sound, complete⟩ =>
    ⟨type, zone, authority, plain, sound, fun rr0 gives type => ?_⟩)
  obtain ⟨rr', mem, eq⟩ := complete rr0 gives type
  refine ⟨rr', ?_, eq⟩
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨mem, (congrArg RR.CLASS eq.2).trans
    (gives.class fun r r_mem => ((wf.zone _ authority.1.mem).CLASS r r_mem).trans (wf.internet _ authority.1.mem))⟩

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

/-- The records of a type that the authoritative zone gives for a name that is no alias are true together. -/
theorem DataAt.cacheOK {db : Database} {type : TYPE} (ne : type ≠ .DNAME) {name : Name} {zone : Zone} {rrs : List RR}
    (authority : db.IsAuthority name zone) (plain : ∀ rr0, Zone.Gives zone name rr0 → rr0.TYPE ≠ .CNAME)
    (data : DataAt zone name type rrs) : CacheOK db rrs := by
  intro rr mem
  obtain ⟨at_name, type_eq, rr0, gives, eq⟩ := data.1 rr mem
  have back := Setoid.symm at_name
  refine .inr (.inl ⟨type_eq ▸ ne, zone, authority.congr back, fun rr0 gives => plain rr0 (gives.congr at_name),
    ⟨rr0, gives.congr back, eq⟩, fun rr0' gives' type' => ?_⟩)
  obtain ⟨rr', mem', eq'⟩ := data.2 rr0' (gives'.congr at_name) (type'.trans type_eq)
  exact ⟨rr', mem', Setoid.trans (data.1 rr' mem').1 back, eq'⟩

/--
The records of an answer section for a name, other than DNAME records, are at the name, or at a name that it is
an alias for.
-/
theorem Chain.names {db : Database} {type : TYPE} {name : Name} {rrs : List RR} (chain : Chain db type name rrs) :
    ∀ rr ∈ rrs, rr.TYPE ≠ .DNAME →
      rr.NAME ≈ name ∨ ∃ other, Relation.TransGen db.IsAlias name other ∧ rr.NAME ≈ other := by
  induction chain with
  | nil => exact fun _ mem => absurd mem List.not_mem_nil
  | data _ _ data => exact fun rr mem _ => .inl (data.1 rr mem).1
  | alias at_name _ _ isAlias _ ih =>
    intro rr mem ne
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inl at_name
    · rcases ih rr mem ne with at_target | ⟨other, chain, at_other⟩
      · exact .inr ⟨_, .single isAlias, at_target⟩
      · exact .inr ⟨other, .trans (.single isAlias) chain, at_other⟩
  | dname _ _ type _ ih =>
    intro rr mem ne
    rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd type ne
    · exact ih rr mem ne

/-- The DNAME records of an answer section for another type are records of the zones. -/
theorem Chain.dnames {db : Database} {type : TYPE} (ne : type ≠ .DNAME) {name : Name} {rrs : List RR}
    (chain : Chain db type name rrs) : ∀ rr ∈ rrs, rr.TYPE = .DNAME → ∃ zone ∈ db.zones, rr ∈ zone.RRs := by
  induction chain with
  | nil => exact fun _ mem => absurd mem List.not_mem_nil
  | data _ _ data => exact fun rr mem is_dname => absurd ((data.1 rr mem).2.1.symm.trans is_dname) ne
  | alias _ _ cname _ _ ih =>
    intro rr mem is_dname
    rcases List.mem_cons.1 mem with rfl | mem
    · exact absurd ((type_of_cname? cname).symm.trans is_dname) (by decide)
    · exact ih rr mem is_dname
  | dname zone_mem in_zone _ _ ih =>
    intro rr mem is_dname
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, zone_mem, in_zone⟩
    · exact ih rr mem is_dname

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
    RCODE := if found.nameError then .NameError else if found.tooLong then .YXDomain else .NoError }
  Question := query.Question
  Answer := found.Answer
  Authority := found.Authority
  Additional := Additional

/-! ## The alias that step 4 takes from an answer section -/

/-- The DNAME records above SNAME in an answer section (RFC 6672, 3.4.1, step 4d). -/
def above (SNAME : Name) (Answer : List RR) : List RR :=
  Answer.filter fun rr => rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME

/--
The canonical name that steps 4c and 4d take from an answer section: that to which a DNAME record above SNAME
redirects it, or else that of a CNAME record at SNAME.
-/
def shown (SNAME : Name) (Answer : List RR) : Option Name :=
  ((above SNAME Answer).findSome? (Rfc6672.redirected SNAME)).or
    ((Answer.filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME?)

/-- The records that steps 4c and 4d cache: the DNAME records above SNAME, or else the CNAME records at SNAME. -/
def kept (SNAME : Name) (Answer : List RR) : List RR :=
  if (above SNAME Answer).isEmpty then Answer.filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME
  else above SNAME Answer

theorem shown_eq_some {SNAME target : Name} {Answer : List RR} (h : shown SNAME Answer = some target) :
    (∃ rr ∈ Answer, Rfc6672.redirected SNAME rr = some target) ∨
      (Answer.filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME? = some target := by
  rcases Option.or_eq_some_iff.1 h with first | ⟨-, second⟩
  · obtain ⟨rr, mem, redirected⟩ := List.exists_of_findSome?_eq_some first
    exact .inl ⟨rr, (List.mem_filter.1 mem).1, redirected⟩
  · exact .inr second

/-- If the answer section has a CNAME record at SNAME, steps 4c and 4d take a canonical name from it. -/
theorem shown_isSome {SNAME target : Name} {Answer : List RR}
    (h : (Answer.filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME? = some target) :
    ∃ other, shown SNAME Answer = some other := by
  unfold shown
  cases ((above SNAME Answer).findSome? (Rfc6672.redirected SNAME)) with
  | some other => exact ⟨other, rfl⟩
  | none => exact ⟨target, by simp [h]⟩

theorem mem_kept {SNAME : Name} {Answer : List RR} {rr : RR} (mem : rr ∈ kept SNAME Answer) :
    rr ∈ Answer ∧ (rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME ∨ rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME) := by
  unfold kept above at mem
  split at mem <;> simp only [List.mem_filter, decide_eq_true_eq] at mem
  · exact ⟨mem.1, .inr mem.2⟩
  · exact ⟨mem.1, .inl mem.2⟩

/-- What step 4 makes of an authoritative response of the name server, in terms of `shown` and `kept`. -/
theorem analyze_authoritative (SNAME : Name) (STYPE : TYPE) (count : Int) (n : BitVec 16) (found : Found)
    (Additional : List RR) (authority : found.authoritative = true) :
    analyze SNAME STYPE count (query SNAME STYPE n) (respond (query SNAME STYPE n) found Additional) =
      if found.nameError = true ∨ found.tooLong = true then
        match shown SNAME (found.Answer.filter (·.CLASS = .IN)) with
        | some target => .alias target (kept SNAME (found.Answer.filter (·.CLASS = .IN)))
        | none => .answer .nameError []
      else if ¬ ((found.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE).isEmpty then
        .answer (.data ((found.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE))
          ((found.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE)
      else match shown SNAME (found.Answer.filter (·.CLASS = .IN)) with
        | some target => .alias target (kept SNAME (found.Answer.filter (·.CLASS = .IN)))
        | none => if found.Answer.isEmpty then .answer (.data []) [] else .bizarre := by
  obtain ⟨authoritative, nameError, tooLong, Answer, Authority, Additional'⟩ := found
  subst authority
  cases nameError <;> cases tooLong <;> simp [analyze, respond, query, shown, kept, above] <;> rfl

theorem analyze_respond {db : Database} (wf : db.WellFormed) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA)
    (SNAME : Name) (count : Int) (n : BitVec 16) (found : Found) (Additional : List RR)
    (spec : Spec db STYPE SNAME found) :
    AnalysisGood db SNAME STYPE found.authoritative
      (analyze SNAME STYPE count (query SNAME STYPE n) (respond (query SNAME STYPE n) found Additional)) := by
  have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
  have ne' : STYPE ≠ .DNAME := by rcases type with rfl | rfl <;> decide
  have dnames := spec.chain.dnames ne'
  -- A DNAME record of the answer section that redirects SNAME shows an alias of the database.
  have redirects : ∀ rr ∈ found.Answer.filter (·.CLASS = .IN), ∀ target,
      Rfc6672.redirected SNAME rr = some target → db.IsAlias SNAME target := by
    intro rr mem target redirected
    obtain ⟨zone, zone_mem, in_zone⟩ :=
      dnames rr (List.mem_filter.1 mem).1 (Rfc6672.redirected_eq_some redirected).1
    exact wf.isAlias_of_redirected zone_mem in_zone redirected
  have nothing_shown {zone : Zone} (authority : db.IsAuthority SNAME zone)
      (nothing : ∀ rr0, ¬ Zone.Gives zone SNAME rr0) (no_cname : ∀ rr ∈ found.Answer, ¬ rr.NAME ≈ SNAME) :
      shown SNAME (found.Answer.filter (·.CLASS = .IN)) = none := by
    cases h : shown SNAME (found.Answer.filter (·.CLASS = .IN)) with
    | none => rfl
    | some target =>
      rcases shown_eq_some h with ⟨rr, mem, redirected⟩ | second
      · obtain ⟨zone', rr0, authority', gives, -⟩ := redirects rr mem target redirected
        obtain rfl := wf.authority_unique authority authority'
        exact absurd gives (nothing rr0)
      · obtain ⟨rr, mem, -⟩ := List.exists_of_findSome?_eq_some second
        simp only [List.mem_filter, decide_eq_true_eq] at mem
        exact absurd mem.2 (no_cname rr mem.1.1)
  have no_address {zone : Zone} (authority : db.IsAuthority SNAME zone)
      (nothing : ∀ rr0, ¬ Zone.Gives zone SNAME rr0) : ∀ a, ¬ db.HasAddress SNAME a := by
    intro a has
    obtain ⟨rr, gives, -⟩ :=
      (wf.hasAddress_iff_gives authority (fun rr0 gives => absurd gives (nothing rr0)) a).1 has
    exact nothing rr gives
  rcases id spec with ⟨authority, no, no', empty⟩ | ⟨authority, error, empty, zone, zone_authority, nothing⟩ |
    ⟨authority, missing, pre, rr, target, rest, answer, pre_dnames, at_name, cls, cname, isAlias, chain⟩ |
    ⟨authority, no, no', zone, zone_authority, plain, data⟩ |
    ⟨authority, no, tooLong, ⟨d, answer, d_type, below, d_cls, -⟩, zone, zone_authority, nothing⟩
  · obtain ⟨authoritative, nameError, tooLong, Answer, Authority, Additional'⟩ := found
    simp only at authority no no' empty
    subst authority no no' empty
    simp [analyze, respond, query]
    split
    · split <;> rfl
    · rfl
  · rw [authority, analyze_authoritative _ _ _ _ _ _ authority]
    simp only [error, true_or, ↓reduceIte]
    rw [nothing_shown zone_authority nothing (by simp [empty])]
    exact ⟨no_address zone_authority nothing, fun _ mem => absurd mem List.not_mem_nil⟩
  · rw [authority, analyze_authoritative _ _ _ _ _ _ authority]
    have no_rest : ∀ x ∈ rest, x.TYPE ≠ .DNAME → ¬ x.NAME ≈ SNAME := by
      intro x mem x_type at_s
      rcases chain.names x mem x_type with at_target | ⟨other, trans, at_other⟩
      · exact wf.noLoop _ _ (.single isAlias) (Setoid.trans (Setoid.symm at_s) at_target)
      · exact wf.noLoop _ _ (.trans (.single isAlias) trans) (Setoid.trans (Setoid.symm at_s) at_other)
    have type_rr := type_of_cname? cname
    have pre_none : (pre.filter (·.CLASS = .IN)).filter (fun rr => rr.NAME ≈ SNAME) = [] :=
      List.filter_eq_nil_iff.2 fun x mem => by
        simp only [decide_eq_true_eq]
        exact fun at_s => (pre_dnames x (List.mem_filter.1 mem).1).2.1.2 (Setoid.symm at_s)
    have second : ((found.Answer.filter (·.CLASS = .IN)).filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME? =
        some target := by
      rw [answer]
      simp only [List.filter_append, pre_none, List.nil_append, List.filter_cons, cls, at_name, decide_true,
        ↓reduceIte, List.findSome?_cons, cname]
    obtain ⟨other, shown_eq⟩ := shown_isSome second
    have alias_other : db.IsAlias SNAME other := by
      rcases shown_eq_some shown_eq with ⟨x, mem, redirected⟩ | second'
      · exact redirects x mem other redirected
      · rw [second] at second'
        cases second'
        exact isAlias
    have ok : CacheOK db (kept SNAME (found.Answer.filter (·.CLASS = .IN))) := by
      intro x mem
      obtain ⟨in_answer, kind⟩ := mem_kept mem
      have in_answer := (List.mem_filter.1 in_answer).1
      rcases kind with ⟨x_type, -⟩ | ⟨at_s, x_type⟩
      · exact .inr (.inr ⟨x_type, dnames x in_answer x_type⟩)
      · rw [answer] at in_answer
        rcases List.mem_append.1 in_answer with in_pre | in_rest
        · exact absurd ((pre_dnames x in_pre).1.symm.trans x_type) (by decide)
        · rcases List.mem_cons.1 in_rest with rfl | in_rest
          · exact .inl ⟨target, cname, isAlias.congr (Setoid.symm at_name)⟩
          · exact absurd at_s (no_rest x in_rest (by rw [x_type]; decide))
    have no_data : ((found.Answer.filter (·.CLASS = .IN)).filter
        fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE).isEmpty = true := by
      rw [List.isEmpty_iff, List.filter_eq_nil_iff]
      intro x mem
      simp only [decide_eq_true_eq, not_and]
      intro at_s x_type
      have in_answer := (List.mem_filter.1 mem).1
      rw [answer] at in_answer
      rcases List.mem_append.1 in_answer with in_pre | in_rest
      · exact ne' ((pre_dnames x in_pre).1.symm.trans x_type).symm
      · rcases List.mem_cons.1 in_rest with rfl | in_rest
        · exact ne (type_rr.symm.trans x_type).symm
        · exact no_rest x in_rest (x_type ▸ ne') at_s
    simp only [no_data, not_true_eq_false, ↓reduceIte, shown_eq]
    split <;> exact ⟨alias_other, ok⟩
  · rw [authority, analyze_authoritative _ _ _ _ _ _ authority]
    simp only [no, no', Bool.false_eq_true, or_self, ↓reduceIte]
    have key : ∀ a, (∃ rr ∈ found.Answer, rr.address? = some a) ↔ db.HasAddress SNAME a ∧ a.TYPE = STYPE := by
      intro a
      constructor
      · rintro ⟨rr, mem, address⟩
        obtain ⟨-, type, rr0, gives, eq⟩ := data.1 rr mem
        rw [eq, renamed_address] at address
        exact ⟨(wf.hasAddress_iff_gives zone_authority plain a).2 ⟨rr0, gives, address⟩,
          ((type_of_address address).1.symm.trans (congrArg RR.TYPE eq).symm).trans type⟩
      · rintro ⟨has, type⟩
        obtain ⟨rr0, gives, address⟩ := (wf.hasAddress_iff_gives zone_authority plain a).1 has
        obtain ⟨rr, mem, eq⟩ := data.2 rr0 gives ((type_of_address address).1.trans type)
        exact ⟨rr, mem, by rw [eq, renamed_address, address]⟩
    have internet : ∀ rr ∈ found.Answer, rr.CLASS = .IN := by
      intro rr mem
      obtain ⟨-, -, rr0, gives, eq⟩ := data.1 rr mem
      exact (congrArg RR.CLASS eq).trans (gives.class fun r r_mem =>
        ((wf.zone _ zone_authority.1.mem).CLASS r r_mem).trans (wf.internet _ zone_authority.1.mem))
    have all : found.Answer.filter (·.CLASS = .IN) = found.Answer :=
      List.filter_eq_self.2 fun x mem => by simp [internet x mem]
    have same : (found.Answer.filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE) = found.Answer :=
      List.filter_eq_self.2 fun x mem => by simp [(data.1 x mem).1, (data.1 x mem).2.1]
    rw [all, same]
    split
    · exact ⟨key, DataAt.cacheOK ne' zone_authority plain data⟩
    · next no_data =>
      have empty : found.Answer = [] := by simpa using no_data
      rw [empty]
      simp only [shown, above, List.filter_nil, List.findSome?_nil, Option.or_none, List.isEmpty_nil, ↓reduceIte]
      exact ⟨fun a => by simpa [empty] using key a, fun _ mem => absurd mem List.not_mem_nil⟩
  · rw [authority, analyze_authoritative _ _ _ _ _ _ authority]
    simp only [tooLong, or_true, ↓reduceIte]
    rw [nothing_shown zone_authority nothing (by
      intro x mem at_s
      rw [answer] at mem
      obtain rfl := List.mem_singleton.1 mem
      exact below.2 (Setoid.symm at_s))]
    exact ⟨no_address zone_authority nothing, fun _ mem => absurd mem List.not_mem_nil⟩

/--
What step 4 of the resolver's algorithm makes of the response of a name server that holds zones of a well-formed
database, to a query for the addresses of a name: an answer is the truth, an alias is one of the database, and
the records to cache are true.
-/
theorem analyze_honest {db : Database} (wf : db.WellFormed) {zones : List Zone}
    (held : ∀ zone ∈ zones, zone ∈ db.zones) {STYPE : TYPE} (type : STYPE = .A ∨ STYPE = .AAAA) (SNAME : Name)
    (count : Int) (n : BitVec 16) :
    AnalysisGood db SNAME STYPE
      (search zones STYPE .IN (aliasLimit zones) SNAME).authoritative
      (analyze SNAME STYPE count (query SNAME STYPE n) (NameServer.algorithm zones (query SNAME STYPE n))) := by
  have ne : STYPE ≠ .CNAME := by rcases type with rfl | rfl <;> decide
  have spec := search_spec wf held ne (aliasLimit zones) SNAME
  have eq : NameServer.algorithm zones (query SNAME STYPE n) =
      respond (query SNAME STYPE n)
        (search zones STYPE .IN (aliasLimit zones) SNAME)
        ((search zones STYPE .IN (aliasLimit zones) SNAME).Additional ++
          ((search zones STYPE .IN (aliasLimit zones) SNAME).Answer.filterMap
            NSDNAME?).flatMap (addresses zones .IN)) := by
    rfl
  rw [eq]
  exact analyze_respond wf type SNAME count n _ _ spec

/-- A response that carries a failure is of no use to step 4. -/
theorem analyze_failure (SNAME : Name) (STYPE : TYPE) (count : Int) (query : Message) (code : Rfc1035.Failure) :
    analyze SNAME STYPE count query (code.response query) = .bizarre := by
  cases code <;> simp [analyze, Rfc1035.Failure.response]

end DNS
