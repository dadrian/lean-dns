import DNS.Lookup.Referral

/-!
# Bounds, for the proof of the lookup theorem

This file is ours. The proof that a lookup does not fail needs a limit on the work of a request that does not
depend on the resolver's choices. This file has what bounds it: lists without duplicates inside a finite list
are no longer than it, a chain of aliases is no longer than the number of names, and the records of a
response are no more than the zones hold and have owners spelt as in the zones or in the query. `PROOF-PLAN.md`
has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-! ## Lists without duplicates -/

/-- A list without duplicates whose members are all in another list is no longer than it. -/
theorem length_le_of_nodup {α : Type} [DecidableEq α] {l : List α} (nodup : l.Nodup) {all : List α}
    (sub : ∀ x ∈ l, x ∈ all) : l.length ≤ all.length := by
  induction all generalizing l with
  | nil =>
    cases l with
    | nil => exact Nat.le_refl _
    | cons x _ => exact absurd (sub x List.mem_cons_self) List.not_mem_nil
  | cons a all ih =>
    have step := ih (l := l.erase a) (nodup.erase a) fun x mem => by
      have in_l := List.mem_of_mem_erase mem
      rcases List.mem_cons.1 (sub x in_l) with rfl | h
      · exact absurd mem (nodup.not_mem_erase)
      · exact h
    by_cases mem : a ∈ l
    · have := List.length_erase_of_mem mem
      have := List.length_pos_of_mem mem
      simp only [List.length_cons]
      omega
    · rw [List.erase_of_not_mem mem] at step
      simp only [List.length_cons]
      omega

/-- The cache has no duplicates if it had none. -/
theorem nodup_add {cached more : List RR} (nodup : cached.Nodup) : (CACHE.add cached more).Nodup := by
  unfold CACHE.add
  induction more generalizing cached with
  | nil => exact nodup
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact nodup
    · next new =>
      simp only [List.nodup_append, nodup, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
        and_self, List.mem_cons, or_false, forall_eq, true_and]
      exact fun a mem eq => new (eq ▸ mem)

/-! ## All the names -/

/-- The lists of members of a list that are no longer than a number. -/
def listsUpTo {α : Type} (l : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => [] :: l.flatMap fun a => (listsUpTo l n).map (a :: ·)

theorem mem_listsUpTo {α : Type} {l : List α} (n : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, x ∈ l) → xs.length ≤ n → xs ∈ listsUpTo l n := by
  induction n with
  | zero =>
    intro xs _ le
    cases xs with
    | nil => exact List.mem_singleton.2 rfl
    | cons _ _ => simp at le
  | succ n ih =>
    intro xs sub le
    cases xs with
    | nil => exact List.mem_cons_self
    | cons x xs =>
      refine List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨x, sub x List.mem_cons_self, List.mem_map.2 ⟨xs, ?_, rfl⟩⟩)
      exact ih xs (fun y mem => sub y (List.mem_cons_of_mem _ mem)) (by simpa using le)

/-- All the octets. -/
def allOctets : List UInt8 := (List.range 256).map UInt8.ofNat

theorem mem_allOctets (x : UInt8) : x ∈ allOctets :=
  List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.toNat_lt, UInt8.ofNat_toNat⟩

/-- All the labels. -/
def Label.all : List Label :=
  (listsUpTo allOctets 63).filterMap fun octets =>
    if h : 0 < octets.length ∧ octets.length ≤ 63 then some ⟨octets, h.1, h.2⟩ else none

theorem Label.mem_all (label : Label) : label ∈ Label.all := by
  refine List.mem_filterMap.2 ⟨label.octets, mem_listsUpTo 63 _ (fun x _ => mem_allOctets x) label.length_le, ?_⟩
  simp only [label.length_pos, label.length_le, and_self, ↓reduceDIte]

theorem length_le_octets (labels : List Label) : labels.length ≤ (labels.map (·.octets.length + 1)).sum := by
  induction labels with
  | nil => exact Nat.le_refl _
  | cons _ _ ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/--
All the names. There are finitely many, since a name has at most 255 octets (RFC 1035, 2.3.4). The proof needs
no more of this list than that it is finite: a chain of DNAME records can lead through far more names than the
zones have records (RFC 6672, 3.1).
-/
def Name.all : List Name :=
  (listsUpTo Label.all 255).filterMap fun labels =>
    if h : (labels.map (·.octets.length + 1)).sum + 1 ≤ 255 then some ⟨labels, h⟩ else none

theorem Name.mem_all (name : Name) : name ∈ Name.all := by
  have := length_le_octets name.labels
  have := name.length_le
  refine List.mem_filterMap.2 ⟨name.labels, mem_listsUpTo 255 _ (fun x _ => Label.mem_all x) (by omega), ?_⟩
  simp only [name.length_le, ↓reduceDIte]

attribute [irreducible] Name.all

/-! ## Chains of aliases -/

/-- No chain of aliases from the name is longer than the number. -/
inductive AliasDepth (db : Database) : Name → Nat → Prop
  | none {name depth} : (∀ target, ¬ db.IsAlias name target) → AliasDepth db name depth
  | step {name depth} : (∀ target, db.IsAlias name target → AliasDepth db target depth) →
      AliasDepth db name (depth + 1)

/-- The records of all the zones. -/
def Database.records (db : Database) : List RR := db.zones.flatMap (·.RRs)

theorem Database.mem_records {db : Database} {zone : Zone} {rr : RR} (zone_mem : zone ∈ db.zones)
    (mem : rr ∈ zone.RRs) : rr ∈ db.records :=
  List.mem_flatMap.2 ⟨zone, zone_mem, mem⟩

theorem cname?_of_rdata {rr : RR} {target : Name} (h : rr.RDATA = .CNAME target) : CNAME? rr = some target := by
  obtain ⟨_, _, _, data⟩ := rr
  simp only at h
  subst h
  rfl

theorem aliasDepth_of_seen {db : Database} (wf : db.WellFormed) (depth : Nat) :
    ∀ (seen : List Name) (name : Name), seen.Nodup →
      (∀ x ∈ seen, x = name ∨ Relation.TransGen db.IsAlias x name) →
      Name.all.length - seen.length ≤ depth → AliasDepth db name depth := by
  induction depth with
  | zero =>
    intro seen name nodup chain le
    refine .none fun target isAlias => ?_
    have fresh : target ∉ seen := by
      intro mem
      rcases chain target mem with rfl | back
      · exact wf.noLoop _ _ (.single isAlias) (Setoid.refl _)
      · exact wf.noLoop _ _ (.tail back isAlias) (Setoid.refl _)
    have := length_le_of_nodup (l := target :: seen) (List.nodup_cons.2 ⟨fresh, nodup⟩)
      (all := Name.all) fun x _ => x.mem_all
    simp only [List.length_cons] at this
    omega
  | succ depth ih =>
    intro seen name nodup chain le
    refine .step fun target isAlias => ?_
    have fresh : target ∉ seen := by
      intro mem
      rcases chain target mem with rfl | back
      · exact wf.noLoop _ _ (.single isAlias) (Setoid.refl _)
      · exact wf.noLoop _ _ (.tail back isAlias) (Setoid.refl _)
    have := length_le_of_nodup (l := target :: seen) (List.nodup_cons.2 ⟨fresh, nodup⟩)
      (all := Name.all) fun x _ => x.mem_all
    refine ih (target :: seen) target (List.nodup_cons.2 ⟨fresh, nodup⟩) (fun x mem => ?_) ?_
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact .inl rfl
      · rcases chain x mem with rfl | back
        · exact .inr (.single isAlias)
        · exact .inr (.tail back isAlias)
    · simp only [List.length_cons] at this ⊢
      omega

/--
No chain of aliases is longer than the number of names: none returns to a name. The number of CNAME records does
not bound a chain, since one DNAME record gives an alias to each name below its owner.
-/
theorem Database.WellFormed.aliasDepth {db : Database} (wf : db.WellFormed) (name : Name) :
    AliasDepth db name Name.all.length :=
  aliasDepth_of_seen wf Name.all.length [] name List.nodup_nil
    (fun _ mem => absurd mem List.not_mem_nil) (Nat.sub_le _ _)

/-! ## The records of an answer -/

/--
The answer section that steps 2 to 4 build: nothing, or the records of a type among those that steps 3a and 3c
take in a zone, or a CNAME record among them, alone or followed by the answer section for its target, or by
its beginning if the aliases form a loop, or a DNAME record of a zone, alone or with the CNAME record synthesized
from it, which records of the answer section for the target may follow.
-/
theorem search_answer (zones : List Zone) (QTYPE : TYPE) (aliases : Nat) (QNAME : Name) :
    (search zones QTYPE .IN aliases QNAME).Answer = [] ∨
    (∃ zone ∈ zones, ∃ data, dataFor zone QNAME = some data ∧
      ((search zones QTYPE .IN aliases QNAME).Answer = data.filter (·.TYPE = QTYPE) ∨
        ∃ rr ∈ data, rr.TYPE = .CNAME ∧ ((search zones QTYPE .IN aliases QNAME).Answer = [rr] ∨
          ∃ less target, aliases = less + 1 ∧ CNAME? rr = some target ∧
            ∃ kept, kept <+: (search zones QTYPE .IN less target).Answer ∧
              (search zones QTYPE .IN aliases QNAME).Answer = rr :: kept))) ∨
    ∃ zone ∈ zones, ∃ dname ∈ zone.RRs, dname.TYPE = .DNAME ∧ Rfc6672.IsBelow QNAME dname.NAME ∧
      ((search zones QTYPE .IN aliases QNAME).Answer = [dname] ∨
        ∃ target, Rfc6672.redirected QNAME dname = some target ∧
          ((search zones QTYPE .IN aliases QNAME).Answer = [dname, Rfc6672.synthesize dname QNAME target] ∨
            ∃ less, aliases = less + 1 ∧ ∃ kept, kept.Sublist (search zones QTYPE .IN less target).Answer ∧
              (search zones QTYPE .IN aliases QNAME).Answer =
                dname :: Rfc6672.synthesize dname QNAME target :: kept)) := by
  generalize result_eq : search zones QTYPE .IN aliases QNAME = result
  unfold search at result_eq
  split at result_eq
  · next zone nearest =>
    split at result_eq
    · subst result_eq
      exact .inl rfl
    · split at result_eq
      · next dname redirection =>
        obtain ⟨mem, type, below⟩ := redirection_eq_some redirection
        refine .inr (.inr ⟨zone, (nearestZone_eq_some nearest).1, dname, mem, type, below, ?_⟩)
        split at result_eq
        · subst result_eq
          exact .inl rfl
        · next target less eq =>
          refine .inr ⟨target, eq, ?_⟩
          dsimp only at result_eq
          split at result_eq
          · subst result_eq
            exact .inl rfl
          · split at result_eq
            · subst result_eq
              exact .inr ⟨less, rfl, _, (once_sublist QTYPE dname _).trans (List.takeWhile_sublist _), rfl⟩
            · subst result_eq
              exact .inr ⟨less, rfl, _, once_sublist QTYPE dname _, rfl⟩
        · next target eq =>
          subst result_eq
          exact .inr ⟨target, eq, .inl rfl⟩
      · generalize data_eq : ite (Zone.Exists zone QNAME) _ _ = data at result_eq
        replace data_eq : dataFor zone QNAME = data := data_eq
        cases data with
        | none =>
          subst result_eq
          exact .inl rfl
        | some data =>
          refine .inr (.inl ⟨zone, (nearestZone_eq_some nearest).1, data, data_eq, ?_⟩)
          dsimp only at result_eq
          have found {rr : RR}
              (h : (if QTYPE = .CNAME then none else data.find? (·.TYPE = .CNAME)) = some rr) :
              rr ∈ data ∧ rr.TYPE = .CNAME := by
            split at h
            · cases h
            · exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
          split at result_eq
          · next rr less found_eq =>
            refine .inr ⟨rr, (found found_eq).1, (found found_eq).2, ?_⟩
            split at result_eq
            · next target cname =>
              split at result_eq
              · subst result_eq
                exact .inr ⟨less, target, rfl, cname, _, List.takeWhile_prefix _, rfl⟩
              · subst result_eq
                exact .inr ⟨less, target, rfl, cname, _, List.prefix_refl _, rfl⟩
            · subst result_eq
              exact .inl rfl
          · next rr found_eq =>
            subst result_eq
            exact .inr ⟨rr, (found found_eq).1, (found found_eq).2, .inl rfl⟩
          · subst result_eq
            exact .inl rfl
  · subst result_eq
    exact .inl rfl

theorem dataFor_length {zone : Zone} {QNAME : Name} {data : List RR} (h : dataFor zone QNAME = some data) :
    data.length ≤ zone.RRs.length := by
  unfold dataFor at h
  split at h
  · cases h
    exact List.length_filter_le _ _
  · obtain ⟨source, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      rw [List.length_map]
      exact List.length_filter_le _ _
    · cases h

theorem length_le_flatMap {zones : List Zone} {zone : Zone} (mem : zone ∈ zones) :
    zone.RRs.length ≤ (zones.flatMap (·.RRs)).length := by
  induction zones with
  | nil => exact absurd mem List.not_mem_nil
  | cons z zs ih =>
    simp only [List.flatMap_cons, List.length_append]
    rcases List.mem_cons.1 mem with rfl | mem
    · omega
    · have := ih mem
      omega

/-- An answer section is no longer than the records of the zones and the aliases followed. -/
theorem search_length (zones : List Zone) (QTYPE : TYPE) (aliases : Nat) (QNAME : Name) :
    (search zones QTYPE .IN aliases QNAME).Answer.length ≤
      2 * aliases + 2 + (zones.flatMap (·.RRs)).length := by
  induction aliases generalizing QNAME with
  | zero =>
    rcases search_answer zones QTYPE 0 QNAME with
      empty | ⟨zone, mem, data, data_eq, plain | ⟨rr, -, -, h⟩⟩ | ⟨_, _, _, _, _, _, one | ⟨_, _, two | ⟨_, eq, -⟩⟩⟩
    · rw [empty, List.length_nil]; omega
    · rw [plain]
      have := List.length_filter_le (fun rr : RR => decide (rr.TYPE = QTYPE)) data
      have := dataFor_length data_eq
      have := length_le_flatMap mem
      omega
    · rcases h with one | ⟨less, _, eq, -⟩
      · rw [one, List.length_singleton]; omega
      · omega
    · rw [one, List.length_singleton]; omega
    · rw [two]; simp
    · omega
  | succ aliases ih =>
    rcases search_answer zones QTYPE (aliases + 1) QNAME with
      empty | ⟨zone, mem, data, data_eq, plain | ⟨rr, -, -, h⟩⟩ |
      ⟨_, _, _, _, _, _, one | ⟨target, _, two | ⟨less, eq, kept, pre, more⟩⟩⟩
    · rw [empty, List.length_nil]; omega
    · rw [plain]
      have := List.length_filter_le (fun rr : RR => decide (rr.TYPE = QTYPE)) data
      have := dataFor_length data_eq
      have := length_le_flatMap mem
      omega
    · rcases h with one | ⟨less, target, eq, -, kept, pre, more⟩
      · rw [one, List.length_singleton]; omega
      · obtain rfl : less = aliases := by omega
        rw [more]
        have := ih target
        have := pre.length_le
        simp only [List.length_cons]
        omega
    · rw [one, List.length_singleton]; omega
    · rw [two]; simp only [List.length_cons, List.length_nil]; omega
    · obtain rfl : less = aliases := by omega
      rw [more]
      have := ih target
      have := pre.length_le
      simp only [List.length_cons]
      omega

end DNS
