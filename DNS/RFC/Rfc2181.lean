import DNS.RFC.Rfc4343

/-!
# RFC 2181, Clarifications to the DNS Specification (July 1997)

RRSets, TTLs and the ranking of data. Zone cuts and the rule for CNAME records are in `DNS/RFC/Rfc1034.lean`, beside
the text that this document clarifies.
-/
namespace DNS.RFC.Rfc2181

/-- 5: the data of two records is equal. The names in it are compared as names, without regard to case. -/
def SameData {c d : CLASS} : RDATA c → RDATA d → Prop
  | .A a, .A b => a = b
  | .NS a, .NS b => a ≈ b
  | .CNAME a, .CNAME b => a ≈ b
  | .SOA m r s f t e n, .SOA m' r' s' f' t' e' n' =>
    m ≈ m' ∧ r ≈ r' ∧ s = s' ∧ f = f' ∧ t = t' ∧ e = e' ∧ n = n'
  | .AAAA a, .AAAA b => a = b
  | .DNAME a, .DNAME b => a ≈ b
  | _, _ => False

/-- 5: the Resource Record Set of a label, class and type: the records of `rrs` that have all three. -/
def RRSet (rrs : List RR) (NAME : Name) (CLASS : CLASS) (TYPE : TYPE) : List RR :=
  rrs.filter fun rr => rr.NAME ≈ NAME ∧ rr.CLASS = CLASS ∧ rr.TYPE = TYPE

/-- 5: the records of a set are the same for every way to write its name in upper and lower case. RFC 4343, 4.2. -/
theorem RRSet_congr (rrs : List RR) {a b : Name} (h : a ≈ b) (CLASS : CLASS) (TYPE : TYPE) :
    RRSet rrs a CLASS TYPE = RRSet rrs b CLASS TYPE := by
  have (rr : RR) : rr.NAME ≈ a ↔ rr.NAME ≈ b :=
    ⟨fun e => Setoid.trans e h, fun e => Setoid.trans e (Setoid.symm h)⟩
  simp [RRSet, this]

/-- 5: no two of the records have label, class, type and data all equal. -/
def NoDuplicates (rrs : List RR) : Prop :=
  rrs.Pairwise fun a b => ¬ (a.NAME ≈ b.NAME ∧ a.CLASS = b.CLASS ∧ a.TYPE = b.TYPE ∧ SameData a.RDATA b.RDATA)

instance {c d : CLASS} (a : RDATA c) (b : RDATA d) : Decidable (SameData a b) := by
  cases a <;> cases b <;> unfold SameData <;> infer_instance

/--
5: the records without the duplicates. Of the records with label, class, type and data all equal, the first is
kept, with its TTL. A resolver gives its client these when a response repeats a record, which 5.5 forbids the
sender to do.
-/
def distinct : List RR → List RR
  | [] => []
  | rr :: rest => rr :: (distinct rest).filter fun other =>
      ¬ (rr.NAME ≈ other.NAME ∧ rr.CLASS = other.CLASS ∧ rr.TYPE = other.TYPE ∧ SameData rr.RDATA other.RDATA)

/-- 5: every record that is left was there. -/
theorem mem_of_mem_distinct {rrs : List RR} {rr : RR} (mem : rr ∈ distinct rrs) : rr ∈ rrs := by
  induction rrs with
  | nil => exact mem
  | cons head rest ih =>
    rcases List.mem_cons.1 mem with eq | mem
    · exact eq ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (List.mem_filter.1 mem).1)

/-- 5: every record is left, or one before it with the same label, class, type and data. -/
theorem exists_mem_distinct {rrs : List RR} {rr : RR} (mem : rr ∈ rrs) :
    ∃ kept ∈ distinct rrs, kept = rr ∨
      (kept.NAME ≈ rr.NAME ∧ kept.CLASS = rr.CLASS ∧ kept.TYPE = rr.TYPE ∧ SameData kept.RDATA rr.RDATA) := by
  induction rrs with
  | nil => cases mem
  | cons head rest ih =>
    rcases List.mem_cons.1 mem with eq | mem
    · exact ⟨head, List.mem_cons_self, .inl eq.symm⟩
    · obtain ⟨kept, kept_mem, same⟩ := ih mem
      by_cases dup : head.NAME ≈ kept.NAME ∧ head.CLASS = kept.CLASS ∧ head.TYPE = kept.TYPE ∧
          SameData head.RDATA kept.RDATA
      · rcases same with rfl | same
        · exact ⟨head, List.mem_cons_self, .inr dup⟩
        · refine ⟨head, List.mem_cons_self, .inr ⟨Setoid.trans dup.1 same.1, dup.2.1.trans same.2.1,
            dup.2.2.1.trans same.2.2.1, ?_⟩⟩
          obtain ⟨_, c1, _, d1⟩ := head
          obtain ⟨_, c2, _, d2⟩ := kept
          obtain ⟨_, c3, _, d3⟩ := rr
          have h1 := dup.2.2.2
          have h2 := same.2.2.2
          cases d1 <;> cases d2 <;> simp only [SameData] at h1 <;> cases d3 <;> simp only [SameData] at h2 ⊢
          all_goals first
            | exact h1.trans h2
            | exact Setoid.trans h1 h2
            | exact ⟨Setoid.trans h1.1 h2.1, Setoid.trans h1.2.1 h2.2.1, h1.2.2.1.trans h2.2.2.1,
                h1.2.2.2.1.trans h2.2.2.2.1, h1.2.2.2.2.1.trans h2.2.2.2.2.1,
                h1.2.2.2.2.2.1.trans h2.2.2.2.2.2.1, h1.2.2.2.2.2.2.trans h2.2.2.2.2.2.2⟩
      · exact ⟨kept, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨kept_mem, decide_eq_true dup⟩), same⟩

/-- 5: no record is left twice. -/
theorem distinct_noDuplicates (rrs : List RR) : NoDuplicates (distinct rrs) := by
  induction rrs with
  | nil => exact .nil
  | cons head rest ih =>
    refine List.pairwise_cons.2 ⟨fun other mem => of_decide_eq_true (List.mem_filter.1 mem).2, ?_⟩
    exact ih.sublist List.filter_sublist

/-- 5.2: the TTLs of all the records in an RRSet are the same. -/
def SameTTL (rrs : List RR) : Prop :=
  ∀ a ∈ rrs, ∀ b ∈ RRSet rrs a.NAME a.CLASS a.TYPE, a.TTL = b.TTL

/-- 5.2: the records of an RRSet, as if each TTL had been set to the lowest TTL in the set. -/
def withLowestTTL (rrset : List RR) : List RR :=
  rrset.map fun rr => { rr with TTL := rrset.foldl (fun lowest other => min lowest other.TTL) rr.TTL }

/--
5.2: what a client keeps of an RRSet that it receives. If the TTLs differ, it ignores a set that is not from an
authoritative source, and lowers the TTLs of one that is.
-/
def received (authoritative : Bool) (rrset : List RR) : List RR :=
  if ∀ a ∈ rrset, ∀ b ∈ rrset, a.TTL = b.TTL then rrset
  else if authoritative then withLowestTTL rrset
  else []

private theorem lowest_spec (rrs : List RR) (start : TTL) :
    let lowest := rrs.foldl (fun lowest other => min lowest other.TTL) start
    lowest ≤ start ∧ (∀ rr ∈ rrs, lowest ≤ rr.TTL) ∧
      (lowest = start ∨ ∃ rr ∈ rrs, lowest = rr.TTL) := by
  induction rrs generalizing start with
  | nil => simp
  | cons rr rrs ih =>
    obtain ⟨le, all, attained⟩ := ih (min start rr.TTL)
    refine ⟨BitVec.le_trans le (Std.min_le_left), ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨BitVec.le_trans le Std.min_le_right, all⟩
    · rcases attained with h | ⟨other, mem, h⟩
      · rcases Std.min_eq_or (a := start) (b := rr.TTL) with e | e
        · exact .inl (h.trans e)
        · exact .inr ⟨rr, by simp, h.trans e⟩
      · exact .inr ⟨other, by simp [mem], h⟩

/-- 5.2: the TTL that a set is given is that of one of its records, and none of its records has a lower one. -/
theorem withLowestTTL_lowest (rrset : List RR) :
    ∀ rr ∈ withLowestTTL rrset,
      (∃ other ∈ rrset, rr.TTL = other.TTL) ∧ ∀ other ∈ rrset, rr.TTL ≤ other.TTL := by
  simp only [withLowestTTL, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  intro rr mem
  obtain ⟨_, all, attained⟩ := lowest_spec rrset rr.TTL
  exact ⟨attained.elim (fun h => ⟨rr, mem, h⟩) id, all⟩

/-- 5.2: the TTLs of what a client keeps are the same. -/
theorem received_sameTTL (authoritative : Bool) (rrset : List RR) :
    ∀ a ∈ received authoritative rrset, ∀ b ∈ received authoritative rrset, a.TTL = b.TTL := by
  unfold received
  split
  · assumption
  · split
    · intro a ha b hb
      obtain ⟨⟨a', ma, ea⟩, la⟩ := withLowestTTL_lowest rrset a ha
      obtain ⟨⟨b', mb, eb⟩, lb⟩ := withLowestTTL_lowest rrset b hb
      exact BitVec.le_antisymm (eb ▸ la b' mb) (ea ▸ lb a' ma)
    · simp

/-- 5.4.1: where data comes from. A reply is authoritative if its AA bit is set. -/
inductive Source where
  /-- A primary zone file, other than glue data. -/
  | primaryZone
  /-- A zone transfer, other than glue. -/
  | zoneTransfer
  /-- The authoritative data in the answer section of an authoritative reply. -/
  | authoritativeAnswer
  /-- The authority section of an authoritative answer. -/
  | authorityOfAuthoritative
  /-- Glue from a primary zone or from a zone transfer: any record that is not properly part of the zone. -/
  | glue
  /-- The answer section of a non-authoritative answer, or data without authority in that of an authoritative one. -/
  | nonAuthoritativeAnswer
  /-- Additional information from an authoritative answer. -/
  | additionalOfAuthoritative
  /-- The authority section of a non-authoritative answer. -/
  | authorityOfNonAuthoritative
  /-- Additional information from a non-authoritative answer. -/
  | additionalOfNonAuthoritative
deriving DecidableEq, Repr

/-- 5.4.1: the place of a source in the order of trustworthiness. A larger number is more trustworthy. -/
def Source.trust : Source → Nat
  | .primaryZone => 7
  | .zoneTransfer => 6
  | .authoritativeAnswer => 5
  | .authorityOfAuthoritative => 4
  | .glue => 3
  | .nonAuthoritativeAnswer => 2
  | .additionalOfAuthoritative | .authorityOfNonAuthoritative | .additionalOfNonAuthoritative => 1

/--
5.4.1: data that is received from the source and cached may be returned as an answer to a query. Data from the least
trustworthy group may be returned only as additional information.
-/
def Source.MayAnswer (source : Source) : Prop := 1 < source.trust

/--
5.4, 5.4.1: `kept` is what a server keeps when it has the RRSet `cached` and receives `new` for the same label, class
and type. It keeps one of the two sets whole and never merges them, and it keeps no set that is less trustworthy than
the other.
-/
def IsKept (cached new kept : Source × List RR) : Prop :=
  (kept = cached ∧ new.1.trust ≤ cached.1.trust) ∨ (kept = new ∧ cached.1.trust ≤ new.1.trust)

/--
5.5: no RRSet is more than once in the reply, whether in one section or in two. This is said of the records: no two of
them have label, class, type and data all equal.
-/
def SentOnce (reply : Message) : Prop := NoDuplicates (reply.Answer ++ reply.Authority ++ reply.Additional)

/--
9: `sent` is what is left of the response `whole` when it does not fit. RRSets of the additional section may be left
out, each in its entirety. A part of an RRSet may be left in the other two sections. By RFC 1035, 6.2, the response is
cut from its end. This does not say when the TC bit is set.
-/
structure IsPartOf (sent whole : Message) : Prop where
  Header : { sent.Header with TC := whole.Header.TC } = whole.Header
  Question : sent.Question = whole.Question
  Answer : sent.Answer <+: whole.Answer
  Authority : sent.Authority <+: whole.Authority
  Additional : sent.Additional.Sublist whole.Additional
  /-- The cut starts at the end: what follows a section that is cut is gone. -/
  fromEnd : (sent.Answer = whole.Answer ∨ sent.Authority = []) ∧
    (sent.Answer = whole.Answer ∧ sent.Authority = whole.Authority ∨ sent.Additional = [])
  /-- An RRSet of the additional section is left out in its entirety or not at all. -/
  entire : ∀ rr ∈ sent.Additional, RRSet sent.Additional rr.NAME rr.CLASS rr.TYPE =
    RRSet whole.Additional rr.NAME rr.CLASS rr.TYPE

/--
9: `sent` is a response that a server may send in place of `whole`, when `whole` does not fit. The TC bit is set
exactly if something is missing from the answer or from the authority section. RFC 9471, 3.1, asks for it in one more
case: see `Rfc9471.IsCutTo`.
-/
structure IsCutTo (whole sent : Message) : Prop extends IsPartOf sent whole where
  /-- The TC bit is set only when a required RRSet is not there in its entirety. -/
  TC : sent.Header.TC = true ↔ ¬ (sent.Answer = whole.Answer ∧ sent.Authority = whole.Authority)

/-- 9: a response that is sent whole is a part of itself. -/
theorem IsPartOf.refl (message : Message) : IsPartOf message message :=
  ⟨rfl, rfl, List.prefix_refl _, List.prefix_refl _, List.Sublist.refl _, by simp, fun _ _ => rfl⟩

/-- 9: a response that is sent whole has the TC bit clear. -/
theorem isCutTo_self (message : Message) : IsCutTo message message ↔ message.Header.TC = false := by
  constructor
  · intro h
    have := h.TC
    simpa using this
  · exact fun h => ⟨IsPartOf.refl message, by simp [h]⟩

/-- 8: the 32 bit field that transmits a TTL. Its most significant bit is zero, and the TTL is the other 31. -/
def fieldOfTTL (ttl : TTL) : BitVec 32 := 0#1 ++ ttl

/-- 8: the TTL that a received field gives, which is zero if the most significant bit is set. -/
def ttlOfField (field : BitVec 32) : TTL := if field.msb then 0 else field.extractLsb' 0 31

/-- 8: a TTL that is transmitted is received unchanged. -/
theorem ttlOfField_fieldOfTTL (ttl : BitVec 31) : ttlOfField (fieldOfTTL ttl) = ttl := by
  have value : (fieldOfTTL ttl).toNat = ttl.toNat := by simp [fieldOfTTL, BitVec.toNat_append]
  have sign : (fieldOfTTL ttl).msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt, value]
    have := ttl.isLt
    omega
  apply BitVec.eq_of_toNat_eq
  simp [ttlOfField, sign, value, BitVec.extractLsb'_toNat]
  exact ttl.isLt

end DNS.RFC.Rfc2181
