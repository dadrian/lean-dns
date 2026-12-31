import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.NameServer

/-!
# RFC 4592: what it requires of the algorithms

This file is part of the module of RFC 4592, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

It uses the lemmas on steps 2 and 3 of the name server in `DNS/Lookup/NameServer.lean`, which is ours.
-/
namespace DNS.RFC.Rfc4592
open Rfc1034 NameServer

private theorem cname_of_type {rr : RR} (h : rr.TYPE = .CNAME) : ∃ target, rr.RDATA = .CNAME target := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> first | exact ⟨_, rfl⟩ | cases h

/--
3.3.3: if the name in the question does not exist in the zone, and the data at the source of synthesis is a CNAME,
and QTYPE doesn't match CNAME, then the name server copies the CNAME record into the answer section with the owner
changed to QNAME, changes QNAME to the canonical name and goes back to step 1: the rest of the answer section is
what steps 2 to 4 find for the canonical name, with one alias less to follow, or the beginning of that, up to where
a loop of aliases comes back to QNAME (RFC 2181, 5.5).

`zone` is the zone of step 2, and it is authoritative for QNAME, so that the matching ends in part c. `plain` says
that the last label matched has no DNAME record, which step 3c would take first (RFC 6672, 3.2). `source` says
that a CNAME record is at the source of synthesis. The record that is copied is one of those: a zone should have only
one (RFC 1034, 3.6.2).
-/
theorem wildcard_cname {zones : List Zone} (query : Message) (opcode : query.Header.OPCODE = .QUERY)
    (type : query.Question.QTYPE ≠ .CNAME) {zone : Zone}
    (nearest : nearestZone zones query.Question.QCLASS query.Question.QNAME = some zone)
    (authority : Zone.IsAuthoritativeFor zone query.Question.QNAME)
    (missing : ¬ Zone.Exists zone query.Question.QNAME)
    (plain : redirection zone query.Question.QNAME = none)
    (source : ∃ rr ∈ zone.RRs, Zone.IsSourceOfSynthesis zone query.Question.QNAME rr.NAME ∧ rr.TYPE = .CNAME) :
    ∃ rr ∈ zone.RRs, ∃ target aliases rest,
      Zone.IsSourceOfSynthesis zone query.Question.QNAME rr.NAME ∧ rr.RDATA = .CNAME target ∧
      rest <+: (search zones query.Question.QTYPE query.Question.QCLASS aliases target).Answer ∧
      (algorithm zones query).Answer = { rr with NAME := query.Question.QNAME } :: rest ∧
      aliases + 1 = aliasLimit zones := by
  obtain ⟨rr0, mem0, source0, type0⟩ := source
  have answer : (algorithm zones query).Answer = (search zones query.Question.QTYPE query.Question.QCLASS
      (aliasLimit zones) query.Question.QNAME).Answer := by
    unfold algorithm
    simp [opcode]
  rw [answer]
  have zone_mem : zone ∈ zones := (nearestZone_eq_some nearest).1
  have pos : 0 < aliasLimit zones :=
    List.countP_pos_iff.2 ⟨rr0, List.mem_flatMap.2 ⟨zone, zone_mem, mem0⟩, by simp [type0]⟩
  obtain ⟨n, count_eq⟩ : ∃ n, aliasLimit zones = n + 1 :=
    ⟨aliasLimit zones - 1, by omega⟩
  have no_cut : ((ancestors query.Question.QNAME).reverse.find? fun name => Zone.IsCut zone name) = none := by
    cases h : (ancestors query.Question.QNAME).reverse.find? fun name => Zone.IsCut zone name with
    | none => rfl
    | some cut =>
      obtain ⟨is_cut, below⟩ := cut_eq_some h
      exact absurd below ((Zone.isAuthoritativeFor_iff.1 authority).2 cut is_cut)
  obtain ⟨s, source_eq⟩ : ∃ s, sourceOfSynthesis zone query.Question.QNAME = some s := by
    cases h : sourceOfSynthesis zone query.Question.QNAME with
    | none => exact absurd source0 (sourceOfSynthesis_eq_none h _)
    | some s => exact ⟨s, rfl⟩
  have at_s := (sourceOfSynthesis_eq_some source_eq rr0.NAME).1 source0
  have any : (zone.RRs.any fun rr => s <:+ Rfc4343.foldName rr.NAME) = true :=
    List.any_eq_true.2 ⟨rr0, mem0, by simp [at_s]⟩
  obtain ⟨alias, found⟩ : ∃ alias, ((zone.RRs.filter fun rr => Rfc4343.foldName rr.NAME = s).map
      ({ · with NAME := query.Question.QNAME })).find? (·.TYPE = .CNAME) = some alias :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨renamed rr0 query.Question.QNAME,
      List.mem_map.2 ⟨rr0, List.mem_filter.2 ⟨mem0, decide_eq_true at_s⟩, rfl⟩, decide_eq_true type0⟩)
  obtain ⟨rr, rr_mem, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some found)
  simp only [List.mem_filter, decide_eq_true_eq] at rr_mem
  have alias_type : rr.TYPE = .CNAME := by
    have := List.find?_some found
    exact of_decide_eq_true this
  obtain ⟨target, cname⟩ := cname_of_type alias_type
  have target_eq : CNAME? { rr with NAME := query.Question.QNAME } = some target := by
    obtain ⟨_, _, _, data⟩ := rr
    simp only at cname
    subst cname
    rfl
  have source := (sourceOfSynthesis_eq_some source_eq rr.NAME).2 rr_mem.2
  rw [count_eq, search]
  simp only [nearest, no_cut, plain, missing, ↓reduceIte, source_eq, Option.bind_some, any, type, found, target_eq]
  split
  · exact ⟨rr, rr_mem.1, target, n, _, source, cname, List.takeWhile_prefix _, rfl, rfl⟩
  · exact ⟨rr, rr_mem.1, target, n, _, source, cname, List.prefix_refl _, rfl, rfl⟩

/--
4.9: if the source of synthesis is an empty non-terminal, the response is one of no error with no data: for a QNAME
that does not exist in the zone, whose source of synthesis exists and owns no record, the name server answers with
the RCODE zero and an empty answer section, and not with a name error.

`zone` is the zone of step 2, and it is authoritative for QNAME, so that the matching ends in part c. `plain` says
that the last label matched has no DNAME record, which step 3c would take first (RFC 6672, 3.2).
-/
theorem emptyNonTerminal_noData {zones : List Zone} (query : Message) (opcode : query.Header.OPCODE = .QUERY)
    {zone : Zone} (nearest : nearestZone zones query.Question.QCLASS query.Question.QNAME = some zone)
    (authority : Zone.IsAuthoritativeFor zone query.Question.QNAME)
    (missing : ¬ Zone.Exists zone query.Question.QNAME)
    (plain : redirection zone query.Question.QNAME = none) {source : Name}
    (is_source : Zone.IsSourceOfSynthesis zone query.Question.QNAME source) (present : Zone.Exists zone source)
    (empty : ∀ rr ∈ zone.RRs, ¬ rr.NAME ≈ source) :
    (algorithm zones query).Header.RCODE = .NoError ∧ (algorithm zones query).Answer = [] := by
  have no_cut : ((ancestors query.Question.QNAME).reverse.find? fun name => Zone.IsCut zone name) = none := by
    cases h : (ancestors query.Question.QNAME).reverse.find? fun name => Zone.IsCut zone name with
    | none => rfl
    | some cut =>
      obtain ⟨is_cut, below⟩ := cut_eq_some h
      exact absurd below ((Zone.isAuthoritativeFor_iff.1 authority).2 cut is_cut)
  obtain ⟨s, source_eq⟩ : ∃ s, sourceOfSynthesis zone query.Question.QNAME = some s := by
    cases h : sourceOfSynthesis zone query.Question.QNAME with
    | none => exact absurd is_source (sourceOfSynthesis_eq_none h _)
    | some s => exact ⟨s, rfl⟩
  have at_s : Rfc4343.foldName source = s := (sourceOfSynthesis_eq_some source_eq source).1 is_source
  obtain ⟨below, below_mem, sub⟩ := present.2
  have any : (zone.RRs.any fun rr => s <:+ Rfc4343.foldName rr.NAME) = true :=
    List.any_eq_true.2 ⟨below, below_mem, decide_eq_true (at_s ▸ sub)⟩
  have ex : ∃ x, x ∈ zone.RRs ∧ s <:+ Rfc4343.foldName x.NAME := ⟨below, below_mem, at_s ▸ sub⟩
  have no_data : (zone.RRs.filter fun rr => Rfc4343.foldName rr.NAME = s) = [] :=
    List.filter_eq_nil_iff.2 fun rr mem => by
      simpa using fun eq => empty rr mem (eq.trans at_s.symm)
  unfold algorithm
  simp only [opcode, ne_eq, not_true_eq_false, ↓reduceIte]
  cases aliasLimit zones <;>
    (rw [search]
     simp [nearest, no_cut, plain, missing, source_eq, ex, no_data])

end DNS.RFC.Rfc4592
