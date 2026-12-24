import DNS.RFC.Rfc1034.Algorithms

/-!
# RFC 2308: what it requires of the algorithms

This file is part of the module of RFC 2308, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

The file is apart from `DNS/RFC/Rfc2308.lean` because the algorithms use the definitions of that one.
-/
namespace DNS.RFC.Rfc2308
open Rfc1034 Rfc4592 NameServer

/--
3: the authority section of the response has the SOA record of the zone that is the nearest ancestor to `name`, among
those that the name server holds. Its TTL is that of a negative answer.
-/
def CarriesSOA (zones : List Zone) (response : Message) (name : Name) : Prop :=
  ∃ zone ∈ zones, nearestZone zones response.Question.QCLASS name = some zone ∧
    ∃ soa ∈ zone.RRs, soa.TYPE = .SOA ∧ soa.NAME ≈ zone.origin ∧
      ∃ rr ∈ response.Authority, negativeSOA soa = some rr

/-! ## The parts of the name server's search -/

/-- The records that parts a and c of step 3 find for the name, if they find a node. -/
private def nodeData (zone : Zone) (QNAME : Name) : Option (List RR) :=
  if Zone.Exists zone QNAME then
    some (zone.RRs.filter fun rr => rr.NAME ≈ QNAME)
  else
    (sourceOfSynthesis zone QNAME).bind fun source =>
      if zone.RRs.any fun rr => source <:+ Rfc4343.foldName rr.NAME then
        some ((zone.RRs.filter fun rr => Rfc4343.foldName rr.NAME = source).map ({ · with NAME := QNAME }))
      else none

/-- The first cut on the way down to the name. -/
private def cut? (zone : Zone) (QNAME : Name) : Option Name :=
  (ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name

/-- The CNAME record that the search follows at the name, if there is one. -/
private def alias? (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (QNAME : Name) : Option RR :=
  if QTYPE = .CNAME then none else
    (nearestZone zones QCLASS QNAME).bind fun zone =>
      if (cut? zone QNAME).isSome then none else (nodeData zone QNAME).bind (·.find? (·.TYPE = .CNAME))

/-- The name to which the search goes from the name. -/
private def next (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (QNAME : Name) : Option Name :=
  (alias? zones QTYPE QCLASS QNAME).bind CNAME?

/-- The name that the search reaches after a number of CNAME records. -/
private def reach (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (QNAME : Name) : Nat → Option Name
  | 0 => some QNAME
  | n + 1 => (reach zones QTYPE QCLASS QNAME n).bind (next zones QTYPE QCLASS)

private theorem cname?_isSome (rr : RR) : (CNAME? rr).isSome = decide (rr.TYPE = .CNAME) := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> rfl

private theorem cname?_eq {rr : RR} {target : Name} (h : rr.RDATA = .CNAME target) : CNAME? rr = some target := by
  obtain ⟨_, _, _, data⟩ := rr
  simp only at h
  subst h
  rfl

private theorem cname?_name (rr : RR) (name : Name) : CNAME? { rr with NAME := name } = CNAME? rr := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> rfl

private theorem type_of_cname {rr : RR} {target : Name} (h : rr.RDATA = .CNAME target) : rr.TYPE = .CNAME := by
  simp [RR.TYPE, h, RDATA.TYPE]

private theorem mem_of_nearestZone {zones QCLASS QNAME zone} (h : nearestZone zones QCLASS QNAME = some zone) :
    zone ∈ zones ∧ zone.CLASS = QCLASS := by
  obtain ⟨_, _, h⟩ := List.exists_of_findSome?_eq_some h
  have := List.find?_some h
  simp only [decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1⟩

/--
The name server holds no DNAME record. The theorems of this file follow the CNAME records of an answer through the
zones, and are proved for such name servers alone: with DNAME records (RFC 6672), the names that an answer passes
are not bounded by the number of records.
-/
private class NoDNAME (zones : List Zone) : Prop where
  out : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME

private theorem redirection_none {zones : List Zone} [plain : NoDNAME zones] {zone : Zone} (mem : zone ∈ zones)
    (QNAME : Name) : redirection zone QNAME = none := by
  cases h : redirection zone QNAME with
  | none => rfl
  | some dname =>
    unfold redirection at h
    split at h
    · cases h
    · obtain ⟨encloser, -, h⟩ := Option.bind_eq_some_iff.1 h
      have := List.find?_some h
      simp only [decide_eq_true_eq] at this
      exact absurd this.1 (plain.out zone mem dname (List.mem_of_find?_eq_some h))

private theorem countP_le_aliasLimit (zones : List Zone) :
    (zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME) ≤ aliasLimit zones :=
  List.countP_mono_left fun rr _ h => by
    simp only [decide_eq_true_eq] at h ⊢
    exact .inl h

/-- What one round of the search gives. -/
private inductive Round (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (aliases : Nat)
    (QNAME : Name) (found : Found) : Prop
  | outside : nearestZone zones QCLASS QNAME = none → alias? zones QTYPE QCLASS QNAME = none → found = {} →
      Round ..
  | referral (zone cut) : nearestZone zones QCLASS QNAME = some zone → cut? zone QNAME = some cut →
      alias? zones QTYPE QCLASS QNAME = none →
      found.Authority = (zone.RRs.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ cut) → found.Answer = [] →
      found.nameError = false → Round ..
  | nameError (zone) : nearestZone zones QCLASS QNAME = some zone → alias? zones QTYPE QCLASS QNAME = none →
      cut? zone QNAME = none → nodeData zone QNAME = none → found.Answer = [] →
      found.Authority = negativeAuthority zone → found.nameError = true → Round ..
  | data (zone data) : nearestZone zones QCLASS QNAME = some zone → nodeData zone QNAME = some data →
      alias? zones QTYPE QCLASS QNAME = none →
      found.Answer = data.filter (·.TYPE = QTYPE) →
      found.Authority = (if found.Answer.isEmpty then negativeAuthority zone else []) →
      found.nameError = false → Round ..
  | last (alias) : alias? zones QTYPE QCLASS QNAME = some alias → aliases = 0 → found.Answer = [alias] →
      found.nameError = false → Round ..
  | alias (alias target n) : alias? zones QTYPE QCLASS QNAME = some alias → CNAME? alias = some target →
      aliases = n + 1 →
      found.Answer = alias :: (search zones QTYPE QCLASS n target).Answer →
      found.Authority = (search zones QTYPE QCLASS n target).Authority →
      found.nameError = (search zones QTYPE QCLASS n target).nameError → Round ..
  | loop (alias target n) : alias? zones QTYPE QCLASS QNAME = some alias → CNAME? alias = some target →
      aliases = n + 1 →
      ((search zones QTYPE QCLASS n target).Answer.any fun rr => rr.NAME ≈ alias.NAME) = true →
      found.Answer = alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ alias.NAME) →
      found.Authority = [] → found.nameError = false → Round ..

private theorem round (zones QTYPE QCLASS aliases QNAME) [NoDNAME zones] :
    Round zones QTYPE QCLASS aliases QNAME (search zones QTYPE QCLASS aliases QNAME) := by
  unfold search
  split
  case h_2 none => exact .outside none (by simp [alias?, none]) rfl
  case h_1 zone nearest =>
    split
    case h_1 cut is_cut =>
      have is_cut : cut? zone QNAME = some cut := is_cut
      exact .referral zone cut nearest is_cut (by simp [alias?, nearest, is_cut]) rfl rfl rfl
    case h_2 no_cut =>
      have no_cut : cut? zone QNAME = none := no_cut
      rw [redirection_none (mem_of_nearestZone nearest).1 QNAME]
      change Round _ _ _ _ _ (match nodeData zone QNAME with | none => _ | some data => _)
      have found : alias? zones QTYPE QCLASS QNAME = if QTYPE = .CNAME then none else
          (nodeData zone QNAME).bind (·.find? (·.TYPE = .CNAME)) := by
        simp [alias?, nearest, no_cut]
      split
      case h_1 none =>
        exact .nameError zone nearest (by simp [found, none]) no_cut none rfl rfl rfl
      case h_2 data some_data =>
        rw [some_data, Option.bind_some] at found
        split
        case h_1 alias n is_alias =>
          rw [is_alias] at found
          have type : alias.TYPE = .CNAME := by
            split at is_alias
            · cases is_alias
            · simpa using List.find?_some is_alias
          split
          case h_1 target is_target =>
            dsimp only
            split
            case isTrue again => exact .loop alias target n found is_target rfl again rfl rfl rfl
            case isFalse => exact .alias alias target n found is_target rfl rfl rfl rfl
          case h_2 none =>
            have := cname?_isSome alias
            simp [none, type] at this
        case h_2 alias is_alias => exact .last alias (found.trans is_alias) rfl rfl rfl
        case h_3 none => exact .data zone data nearest some_data (found.trans none) rfl rfl rfl

/-! ## The search does not depend on the case of a name -/

private theorem ancestorsOf_congr : ∀ (x : List Label) (hx) (y : List Label) (hy),
    x.map Rfc4343.foldLabel = y.map Rfc4343.foldLabel →
      (ancestorsOf x hx).map Rfc4343.foldName = (ancestorsOf y hy).map Rfc4343.foldName
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | a :: x, hx, b :: y, hy, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [ancestorsOf, List.map_cons, List.cons.injEq]
    exact ⟨by simp [Rfc4343.foldName, h.1, h.2], ancestorsOf_congr x _ y _ h.2⟩

private theorem ancestors_congr {x y : Name} (h : x ≈ y) :
    (ancestors x).map Rfc4343.foldName = (ancestors y).map Rfc4343.foldName :=
  ancestorsOf_congr _ _ _ _ h

private theorem fold_eq {x y : Name} (h : x ≈ y) : Rfc4343.foldName x = Rfc4343.foldName y := h

private theorem nearestZone_congr (zones QCLASS) {x y : Name} (h : x ≈ y) :
    nearestZone zones QCLASS x = nearestZone zones QCLASS y := by
  have by_fold (name : Name) : nearestZone zones QCLASS name =
      ((ancestors name).map Rfc4343.foldName).findSome? fun labels =>
        zones.find? fun zone => zone.CLASS = QCLASS ∧ Rfc4343.foldName zone.origin = labels := by
    rw [List.findSome?_map]
    rfl
  rw [by_fold, by_fold, ancestors_congr h]

private theorem cut?_congr (zone) {x y : Name} (h : x ≈ y) : (cut? zone x).isSome = (cut? zone y).isSome := by
  have by_fold (name : Name) : (cut? zone name).isSome =
      (((ancestors name).map Rfc4343.foldName).any fun labels =>
        Rfc4343.foldName zone.origin <:+ labels ∧ ¬ labels = Rfc4343.foldName zone.origin ∧
          ∃ rr ∈ zone.RRs, rr.TYPE = .NS ∧ Rfc4343.foldName rr.NAME = labels) := by
    rw [cut?, List.isSome_find?, List.any_reverse, List.any_map]
    rfl
  rw [by_fold, by_fold, ancestors_congr h]

private theorem exists_congr' (zone) {x y : Name} (h : x ≈ y) : Zone.Exists zone x ↔ Zone.Exists zone y := by
  unfold Zone.Exists IsSubdomain
  rw [fold_eq h]

private theorem sourceOfSynthesis_congr (zone) {x y : Name} (h : x ≈ y) :
    sourceOfSynthesis zone x = sourceOfSynthesis zone y := by
  have by_fold (name : Name) : sourceOfSynthesis zone name =
      (((ancestors name).map Rfc4343.foldName).find? fun labels =>
        Rfc4343.foldName zone.origin <:+ labels ∧ ∃ rr ∈ zone.RRs, labels <:+ Rfc4343.foldName rr.NAME).map
          (Rfc4343.foldLabel asterisk :: ·) := by
    rw [List.find?_map, Option.map_map]
    rfl
  rw [by_fold, by_fold, ancestors_congr h]

private theorem next_congr (zones QTYPE QCLASS) {x y : Name} (h : x ≈ y) :
    next zones QTYPE QCLASS x = next zones QTYPE QCLASS y := by
  unfold next alias?
  split
  · rfl
  rw [nearestZone_congr zones QCLASS h]
  cases nearestZone zones QCLASS y with
  | none => rfl
  | some zone =>
    simp only [Option.bind_some, cut?_congr zone h]
    split
    · rfl
    unfold nodeData
    simp only [exists_congr' zone h, sourceOfSynthesis_congr zone h]
    split
    · have same : (fun rr : RR => decide (rr.NAME ≈ x)) = fun rr => decide (rr.NAME ≈ y) :=
        funext fun rr => decide_eq_decide.2 ⟨(Setoid.trans · h), (Setoid.trans · (Setoid.symm h))⟩
      rw [same]
    · cases sourceOfSynthesis zone y with
      | none => rfl
      | some source =>
        simp only [Option.bind_some]
        split
        · simp only [Option.bind_some, List.find?_map, Option.bind_map]
          have target (name : Name) :
              (CNAME? ∘ fun rr : RR => { rr with NAME := name }) = CNAME? := funext (cname?_name · name)
          rw [target, target]
          rfl
        · rfl

/-! ## The chain of aliases -/

private theorem alias?_spec {zones QTYPE QCLASS QNAME alias} (h : alias? zones QTYPE QCLASS QNAME = some alias) :
    QTYPE ≠ .CNAME ∧ alias.TYPE = .CNAME ∧ alias.NAME ≈ QNAME ∧
      ∃ rr ∈ zones.flatMap (·.RRs), CNAME? rr = CNAME? alias := by
  unfold alias? at h
  split at h
  · cases h
  rename_i type
  obtain ⟨zone, nearest, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  obtain ⟨data, node, h⟩ := Option.bind_eq_some_iff.1 h
  have is_cname : alias.TYPE = .CNAME := by simpa using List.find?_some h
  have mem := List.mem_of_find?_eq_some h
  have zone_mem : zone ∈ zones := by
    obtain ⟨_, _, h⟩ := List.exists_of_findSome?_eq_some nearest
    exact List.mem_of_find?_eq_some h
  refine ⟨type, is_cname, ?_⟩
  unfold nodeData at node
  split at node
  · cases node
    simp only [List.mem_filter, decide_eq_true_eq] at mem
    exact ⟨mem.2, alias, List.mem_flatMap.2 ⟨zone, zone_mem, mem.1⟩, rfl⟩
  · obtain ⟨source, _, node⟩ := Option.bind_eq_some_iff.1 node
    split at node
    · cases node
      obtain ⟨rr, rr_mem, rfl⟩ := List.mem_map.1 mem
      exact ⟨Setoid.refl _, rr, List.mem_flatMap.2 ⟨zone, zone_mem, (List.mem_filter.1 rr_mem).1⟩,
        (cname?_name rr QNAME).symm⟩
    · cases node

/-- The CNAME records of the answer are those that the search followed, except for the QTYPE CNAME. -/
private theorem answer_alias {zones QTYPE QCLASS} [NoDNAME zones] (type : QTYPE ≠ .CNAME) :
    ∀ (n QNAME), ∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = .CNAME →
      ∃ name, alias? zones QTYPE QCLASS name = some rr := by
  intro n
  induction n with
  | zero =>
    intro QNAME rr mem is_cname
    cases round zones QTYPE QCLASS 0 QNAME with
    | outside _ _ found => simp [found] at mem
    | referral _ _ _ _ _ _ answer => simp [answer] at mem
    | nameError _ _ _ _ _ answer => simp [answer] at mem
    | data _ _ _ _ _ answer => simp_all [List.mem_filter]
    | last alias found _ answer => simp only [answer, List.mem_singleton] at mem; exact ⟨_, mem ▸ found⟩
    | alias _ _ _ _ _ h => cases h
    | loop _ _ _ _ _ h => cases h
  | succ n ih =>
    intro QNAME rr mem is_cname
    cases round zones QTYPE QCLASS (n + 1) QNAME with
    | outside _ _ found => simp [found] at mem
    | referral _ _ _ _ _ _ answer => simp [answer] at mem
    | nameError _ _ _ _ _ answer => simp [answer] at mem
    | data _ _ _ _ _ answer => simp_all [List.mem_filter]
    | last _ _ h => cases h
    | loop alias target m found _ h _ answer =>
      cases h
      rw [answer, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨_, found⟩
      · exact ih _ _ ((List.takeWhile_prefix _).subset mem) is_cname
    | alias alias target m found _ h answer =>
      cases h
      rw [answer, List.mem_cons] at mem
      rcases mem with rfl | mem
      · exact ⟨_, found⟩
      · exact ih _ _ mem is_cname

/-- The answer has a CNAME record at the name. -/
private def Continues (answer : List RR) (name : Name) : Prop := ∃ rr ∈ answer, rr.TYPE = .CNAME ∧ rr.NAME ≈ name

section
variable {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS} {answer : List RR}

private theorem next_of_cname
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name target : Name} (h : ∃ rr ∈ answer, rr.RDATA = .CNAME target ∧ rr.NAME ≈ name) :
    next zones QTYPE QCLASS name = some target := by
  obtain ⟨rr, mem, data, at_name⟩ := h
  obtain ⟨other, found⟩ := followed rr mem (type_of_cname data)
  rw [next_congr zones QTYPE QCLASS (Setoid.trans (Setoid.symm at_name) (alias?_spec found).2.2.1), next, found]
  exact cname?_eq data

private theorem reach_succ {name target : Name} (h : next zones QTYPE QCLASS name = some target) (n : Nat) :
    reach zones QTYPE QCLASS name (n + 1) = reach zones QTYPE QCLASS target n := by
  induction n with
  | zero => simp [reach, h]
  | succ n ih => rw [reach, ih, reach]

/-- The QNAME of RFC 2308 is the first name that the search reaches at which the answer has no CNAME record. -/
private theorem reach_of_isQNAME
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {question QNAME : Name} (h : IsQNAME answer question QNAME) :
    ¬ Continues answer QNAME ∧ ∃ m, reach zones QTYPE QCLASS question m = some QNAME ∧
      ∀ i < m, ∃ x, reach zones QTYPE QCLASS question i = some x ∧ Continues answer x := by
  induction h with
  | last none => exact ⟨none, 0, rfl, by simp⟩
  | @cname name target QNAME h _ ih =>
    have step := next_of_cname followed h
    obtain ⟨none, m, reached, before⟩ := ih
    refine ⟨none, m + 1, by rw [reach_succ step, reached], fun i lt => ?_⟩
    cases i with
    | zero =>
      obtain ⟨rr, mem, data, at_name⟩ := h
      exact ⟨name, rfl, rr, mem, type_of_cname data, at_name⟩
    | succ i => rw [reach_succ step]; exact before i (by omega)

private theorem reach_shift {name : Name} {i j : Nat}
    (h : reach zones QTYPE QCLASS name i = reach zones QTYPE QCLASS name j) (k : Nat) :
    reach zones QTYPE QCLASS name (i + k) = reach zones QTYPE QCLASS name (j + k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, reach, reach, ih]

/-- A chain that ends is no longer than the number of CNAME records in the zones: a longer one would be a loop. -/
private theorem length_le {question QNAME : Name} {m : Nat} (none : ¬ Continues answer QNAME)
    (reached : reach zones QTYPE QCLASS question m = some QNAME)
    (before : ∀ i < m, ∃ x, reach zones QTYPE QCLASS question i = some x ∧ Continues answer x) :
    m ≤ (zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME) := by
  let names := (List.range m).map fun i => reach zones QTYPE QCLASS question (i + 1)
  let targets := ((zones.flatMap (·.RRs)).filterMap CNAME?).map some
  have nodup : names.Nodup := by
    refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro i j _ hj lt same
    have hj := List.mem_range.1 hj
    have again := reach_shift same (m - (j + 1))
    rw [show j + 1 + (m - (j + 1)) = m by omega, reached] at again
    obtain ⟨x, at_x, continues⟩ := before (i + 1 + (m - (j + 1))) (by omega)
    rw [again] at at_x
    cases at_x
    exact none continues
  have subset : names ⊆ targets := by
    intro name mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mem
    have hi := List.mem_range.1 hi
    have some_name : ∃ t, reach zones QTYPE QCLASS question (i + 1) = some t := by
      by_cases last : i + 1 = m
      · exact ⟨_, last ▸ reached⟩
      · obtain ⟨x, h, _⟩ := before (i + 1) (by omega)
        exact ⟨x, h⟩
    obtain ⟨t, h⟩ := some_name
    simp only [h]
    rw [reach] at h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨alias, found, target⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, _, rr, rr_mem, same⟩ := alias?_spec found
    exact List.mem_map.2 ⟨t, List.mem_filterMap.2 ⟨rr, rr_mem, same.trans target⟩, rfl⟩
  have := nodup.length_le_of_subset subset
  simp only [names, targets, List.length_map, List.length_range, List.length_filterMap_eq_countP] at this
  simpa only [cname?_isSome] using this

end

/-! ## The negative answers -/

private theorem class_of_nodeData {zone QNAME data} (h : nodeData zone QNAME = some data)
    (wf : ∀ rr ∈ zone.RRs, rr.CLASS = zone.CLASS) : ∀ rr ∈ data, rr.CLASS = zone.CLASS := by
  intro rr mem
  unfold nodeData at h
  split at h
  · cases h
    exact wf rr (List.mem_filter.1 mem).1
  · obtain ⟨source, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      obtain ⟨other, other_mem, rfl⟩ := List.mem_map.1 mem
      exact wf other (List.mem_filter.1 other_mem).1
    · cases h

private theorem carriesSOA {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone) {response : Message}
    {name : Name} {zone : Zone} (nearest : nearestZone zones response.Question.QCLASS name = some zone)
    (authority : response.Authority = negativeAuthority zone) : CarriesSOA zones response name := by
  have zone_mem := (mem_of_nearestZone nearest).1
  obtain ⟨soa, only, top⟩ := (wf zone zone_mem).SOA
  have mem : soa ∈ zone.RRs.filter (·.TYPE = .SOA) := by simp [only]
  simp only [List.mem_filter, decide_eq_true_eq] at mem
  refine ⟨zone, zone_mem, nearest, soa, mem.1, mem.2, top, ?_⟩
  have some_rr : ∃ rr, negativeSOA soa = some rr := by
    obtain ⟨_, _, _, data⟩ := soa
    cases data <;> first | exact ⟨_, rfl⟩ | simp [RR.TYPE, RDATA.TYPE] at mem
  obtain ⟨rr, h⟩ := some_rr
  refine ⟨rr, ?_, h⟩
  rw [authority]
  exact List.mem_filterMap.2 ⟨soa, List.mem_filter.2 ⟨mem.1, by simpa using top⟩, h⟩

/-! ## A loop of aliases -/

private theorem name_of_nodeData {zone : Zone} {QNAME : Name} {data : List RR} (node : nodeData zone QNAME = some data) :
    ∀ rr ∈ data, rr.NAME ≈ QNAME := by
  intro rr mem
  unfold nodeData at node
  split at node
  · cases node
    simp only [List.mem_filter, decide_eq_true_eq] at mem
    exact mem.2
  · obtain ⟨source, _, node⟩ := Option.bind_eq_some_iff.1 node
    split at node
    · cases node
      obtain ⟨rr, _, rfl⟩ := List.mem_map.1 mem
      exact Setoid.refl _
    · cases node

private theorem takeWhile_takeWhile_of_mem {α} {p q : α → Bool} {w : α} (stop : p w = false) :
    ∀ {l : List α}, w ∈ l.takeWhile q → (l.takeWhile q).takeWhile p = l.takeWhile p
  | [], mem => by cases mem
  | a :: l, mem => by
    rw [List.takeWhile_cons] at mem ⊢
    cases qa : q a with
    | false => simp [qa] at mem
    | true =>
      simp only [qa, ↓reduceIte] at mem ⊢
      rw [List.takeWhile_cons, List.takeWhile_cons]
      cases pa : p a with
      | false => rfl
      | true =>
        rcases List.mem_cons.1 mem with rfl | mem
        · rw [pa] at stop; cases stop
        · simp only [↓reduceIte]
          rw [takeWhile_takeWhile_of_mem stop mem]

private theorem of_mem_takeWhile {α} {p : α → Bool} {w : α} : ∀ {l : List α}, w ∈ l.takeWhile p → p w = true
  | [], mem => by cases mem
  | a :: l, mem => by
    rw [List.takeWhile_cons] at mem
    cases pa : p a with
    | false => simp [pa] at mem
    | true =>
      simp only [pa, ↓reduceIte] at mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact pa
      · exact of_mem_takeWhile mem

section
variable {zones : List Zone} [NoDNAME zones] {QTYPE : TYPE} {QCLASS : CLASS}

/--
If the answer of a search has a record at `x`, the name of the search is `x`, or the answer has a CNAME record at
the name of the search before its first record at `x`.
-/
private theorem loop_head (m : Nat) (t x : Name)
    (again : ((search zones QTYPE QCLASS m t).Answer.any fun rr => rr.NAME ≈ x) = true) :
    t ≈ x ∨ ∃ r ∈ (search zones QTYPE QCLASS m t).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x),
      r.TYPE = .CNAME ∧ r.NAME ≈ t := by
  obtain ⟨w, mem, at_x⟩ := List.any_eq_true.1 again
  replace at_x := of_decide_eq_true at_x
  have first {alias : RR} {rest : List RR} (found : alias? zones QTYPE QCLASS t = some alias) :
      t ≈ x ∨ ∃ r ∈ (alias :: rest).takeWhile (fun rr => ¬ rr.NAME ≈ x), r.TYPE = .CNAME ∧ r.NAME ≈ t := by
    by_cases h : alias.NAME ≈ x
    · exact .inl (Setoid.trans (Setoid.symm (alias?_spec found).2.2.1) h)
    · exact .inr ⟨alias, by simp [h], (alias?_spec found).2.1, (alias?_spec found).2.2.1⟩
  cases round zones QTYPE QCLASS m t with
  | outside _ _ found => simp [found] at mem
  | referral _ _ _ _ _ _ answer => simp [answer] at mem
  | nameError _ _ _ _ _ answer => simp [answer] at mem
  | data zone data _ node _ answer =>
    rw [answer] at mem
    exact .inl (Setoid.trans (Setoid.symm (name_of_nodeData node w (List.mem_filter.1 mem).1)) at_x)
  | last alias found _ answer =>
    rw [answer, List.mem_singleton] at mem
    subst mem
    exact .inl (Setoid.trans (Setoid.symm (alias?_spec found).2.2.1) at_x)
  | alias alias target n found _ _ answer => rw [answer]; exact first found
  | loop alias target n found _ _ _ answer => rw [answer]; exact first found

/--
Up to the first record at `x`, the CNAME records of an answer lead on: the target of each is `x`, or a CNAME
record at the target is there too.
-/
private theorem loop_closed : ∀ (m : Nat) (t x : Name),
    ((search zones QTYPE QCLASS m t).Answer.any fun rr => rr.NAME ≈ x) = true →
    ∀ rr ∈ (search zones QTYPE QCLASS m t).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x), ∀ u, CNAME? rr = some u →
      u ≈ x ∨ ∃ r ∈ (search zones QTYPE QCLASS m t).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x),
        r.TYPE = .CNAME ∧ r.NAME ≈ u := by
  intro m
  induction m with
  | zero =>
    intro t x again rr rr_mem u cname
    obtain ⟨w, mem, at_x⟩ := List.any_eq_true.1 again
    replace at_x := of_decide_eq_true at_x
    have not_x : ¬ rr.NAME ≈ x := of_decide_eq_true (of_mem_takeWhile (p := fun rr : RR => decide (¬ rr.NAME ≈ x)) rr_mem)
    replace rr_mem := (List.takeWhile_prefix _).subset rr_mem
    exfalso
    cases round zones QTYPE QCLASS 0 t with
    | outside _ _ found => simp [found] at mem
    | referral _ _ _ _ _ _ answer => simp [answer] at mem
    | nameError _ _ _ _ _ answer => simp [answer] at mem
    | data zone data _ node _ answer =>
      rw [answer] at mem rr_mem
      exact not_x (Setoid.trans (name_of_nodeData node rr (List.mem_filter.1 rr_mem).1)
        (Setoid.trans (Setoid.symm (name_of_nodeData node w (List.mem_filter.1 mem).1)) at_x))
    | last alias found _ answer =>
      rw [answer, List.mem_singleton] at mem rr_mem
      subst mem rr_mem
      exact not_x at_x
    | alias _ _ _ _ _ h => cases h
    | loop _ _ _ _ _ h => cases h
  | succ n ih =>
    intro t x again rr rr_mem u cname
    obtain ⟨w, mem, at_x⟩ := List.any_eq_true.1 again
    replace at_x := of_decide_eq_true at_x
    have not_x : ¬ rr.NAME ≈ x := of_decide_eq_true (of_mem_takeWhile (p := fun rr : RR => decide (¬ rr.NAME ≈ x)) rr_mem)
    -- The CNAME record of this round, followed by the answer for its target up to the first record at `x`.
    have step {alias : RR} {target : Name} (is_target : CNAME? alias = some target)
        (again : ((search zones QTYPE QCLASS n target).Answer.any fun rr => rr.NAME ≈ x) = true)
        (rr_mem : rr ∈ alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x)) :
        u ≈ x ∨ ∃ r ∈ alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x),
          r.TYPE = .CNAME ∧ r.NAME ≈ u := by
      rcases List.mem_cons.1 rr_mem with rfl | rr_mem
      · rw [is_target] at cname
        cases cname
        exact (loop_head n u x again).imp id fun ⟨r, r_mem, is⟩ => ⟨r, List.mem_cons_of_mem _ r_mem, is⟩
      · exact (ih target x again rr rr_mem u cname).imp id fun ⟨r, r_mem, is⟩ =>
          ⟨r, List.mem_cons_of_mem _ r_mem, is⟩
    cases round zones QTYPE QCLASS (n + 1) t with
    | outside _ _ found => simp [found] at mem
    | referral _ _ _ _ _ _ answer => simp [answer] at mem
    | nameError _ _ _ _ _ answer => simp [answer] at mem
    | data zone data _ node _ answer =>
      exfalso
      replace rr_mem := (List.takeWhile_prefix _).subset rr_mem
      rw [answer] at mem rr_mem
      exact not_x (Setoid.trans (name_of_nodeData node rr (List.mem_filter.1 rr_mem).1)
        (Setoid.trans (Setoid.symm (name_of_nodeData node w (List.mem_filter.1 mem).1)) at_x))
    | last _ _ h => cases h
    | alias alias target k found is_target eq answer =>
      cases eq
      rw [answer] at mem rr_mem ⊢
      by_cases h : alias.NAME ≈ x
      · simp [h] at rr_mem
      · have keep : (alias :: (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x) =
            alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x) := by
          simp [h]
        rw [keep] at rr_mem ⊢
        rcases List.mem_cons.1 mem with rfl | mem
        · exact absurd at_x h
        · exact step is_target (List.any_eq_true.2 ⟨w, mem, decide_eq_true at_x⟩) rr_mem
    | loop alias target k found is_target eq _ answer =>
      cases eq
      rw [answer] at mem rr_mem ⊢
      by_cases h : alias.NAME ≈ x
      · simp [h] at rr_mem
      · rcases List.mem_cons.1 mem with rfl | mem
        · exact absurd at_x h
        · have keep : (alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile
              (fun rr => ¬ rr.NAME ≈ alias.NAME)).takeWhile (fun rr => ¬ rr.NAME ≈ x) =
              alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ x) := by
            rw [List.takeWhile_cons]
            simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
            rw [takeWhile_takeWhile_of_mem (by simpa using at_x) mem]
          rw [keep] at rr_mem ⊢
          exact step is_target
            (List.any_eq_true.2 ⟨w, (List.takeWhile_prefix _).subset mem, decide_eq_true at_x⟩) rr_mem

/-- Where the search finds a loop of aliases, every name that it reaches has a CNAME record in the answer. -/
private theorem loop_reach {alias : RR} {target QNAME : Name} {n : Nat}
    (found : alias? zones QTYPE QCLASS QNAME = some alias) (is_target : CNAME? alias = some target)
    (again : ((search zones QTYPE QCLASS n target).Answer.any fun rr => rr.NAME ≈ alias.NAME) = true) (i : Nat) :
    ∃ y, reach zones QTYPE QCLASS QNAME i = some y ∧ Continues
      (alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ alias.NAME)) y := by
  have spec := alias?_spec found
  have here {u : Name} (h : u ≈ alias.NAME ∨
      ∃ r ∈ (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ alias.NAME),
        r.TYPE = .CNAME ∧ r.NAME ≈ u) : Continues
      (alias :: (search zones QTYPE QCLASS n target).Answer.takeWhile (fun rr => ¬ rr.NAME ≈ alias.NAME)) u := by
    rcases h with same | ⟨r, r_mem, is⟩
    · exact ⟨alias, List.mem_cons_self, spec.2.1, Setoid.symm same⟩
    · exact ⟨r, List.mem_cons_of_mem _ r_mem, is⟩
  induction i with
  | zero => exact ⟨QNAME, rfl, alias, List.mem_cons_self, spec.2.1, spec.2.2.1⟩
  | succ i ih =>
    obtain ⟨y, at_y, r, r_mem, r_type, r_at⟩ := ih
    rw [reach, at_y, Option.bind_some]
    rcases List.mem_cons.1 r_mem with rfl | r_mem
    · refine ⟨target, ?_, here (loop_head n target _ again)⟩
      rw [next_congr zones QTYPE QCLASS (Setoid.trans (Setoid.symm r_at) spec.2.2.1), next, found]
      exact is_target
    · obtain ⟨name, followed⟩ := answer_alias spec.1 n target r ((List.takeWhile_prefix _).subset r_mem) r_type
      obtain ⟨u, cname⟩ := Option.isSome_iff_exists.1 (by rw [cname?_isSome, r_type]; rfl : (CNAME? r).isSome)
      refine ⟨u, ?_, here (loop_closed n target _ again r r_mem u cname)⟩
      rw [next_congr zones QTYPE QCLASS (Setoid.trans (Setoid.symm r_at) (alias?_spec followed).2.2.1), next,
        followed]
      exact cname

end

/-- A search that finds no data ends in a negative answer, unless it was cut off in a chain of aliases. -/
private theorem search_noData {zones : List Zone} [NoDNAME zones] {QTYPE : TYPE} {QCLASS : CLASS}
    (wf : ∀ zone ∈ zones, Zone.WellFormed zone) {answer : List RR}
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name : Name} {zone : Zone} (nearest : nearestZone zones QCLASS name = some zone) :
    ∀ (n QNAME), (∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr ∈ answer) →
      IsQNAME answer QNAME name →
      (¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = QTYPE ∧ rr.CLASS = QCLASS) →
      ((∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .SOA) ∨
        ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .NS) →
      (search zones QTYPE QCLASS n QNAME).Authority = negativeAuthority zone ∨
        ∀ i ≤ n, ∃ x, reach zones QTYPE QCLASS QNAME i = some x ∧ Continues answer x := by
  intro n
  -- Where the search follows no alias, it is at the QNAME.
  have at_end {QNAME : Name} (chain : IsQNAME answer QNAME name)
      (none : alias? zones QTYPE QCLASS QNAME = none) : QNAME = name := by
    cases chain with
    | last => rfl
    | cname h _ => have := next_of_cname followed h; simp [next, none] at this
  have ends {n QNAME} (chain : IsQNAME answer QNAME name)
      (empty : ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = QTYPE ∧ rr.CLASS = QCLASS)
      (form : (∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .SOA) ∨
        ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .NS)
      (none : alias? zones QTYPE QCLASS QNAME = none) :
      (search zones QTYPE QCLASS n QNAME).Authority = negativeAuthority zone := by
    obtain rfl := at_end chain none
    cases round zones QTYPE QCLASS n QNAME with
    | outside h => simp [nearest] at h
    | referral other cut h is_cut _ authority =>
      exfalso
      have cut_spec := List.find?_some is_cut
      simp only [decide_eq_true_eq] at cut_spec
      obtain ⟨_, _, rr, mem, type, at_cut⟩ := cut_spec
      rw [authority] at form
      rcases form with ⟨soa, soa_mem, soa_type⟩ | no_ns
      · simp only [List.mem_filter, decide_eq_true_eq] at soa_mem
        simp [soa_type] at soa_mem
      · exact no_ns ⟨rr, by simp [List.mem_filter, mem, type, at_cut], type⟩
    | nameError other h _ _ _ _ authority => rw [nearest] at h; cases h; exact authority
    | data other data h node _ answer_eq authority =>
      rw [nearest] at h
      cases h
      have : (search zones QTYPE QCLASS n QNAME).Answer = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun rr mem => empty ⟨rr, mem, ?_⟩
        rw [answer_eq, List.mem_filter] at mem
        have held := mem_of_nearestZone nearest
        exact ⟨by simpa using mem.2, (class_of_nodeData node (wf _ held.1).CLASS rr mem.1).trans held.2⟩
      simpa [this] using authority
    | last _ h => simp [none] at h
    | alias _ _ _ h => simp [none] at h
    | loop _ _ _ h => simp [none] at h
  induction n with
  | zero =>
    intro QNAME sub chain empty form
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain empty form h)
    | some alias =>
      right
      intro i le
      obtain rfl : i = 0 := by omega
      refine ⟨QNAME, rfl, alias, sub _ ?_, (alias?_spec h).2.1, (alias?_spec h).2.2.1⟩
      cases round zones QTYPE QCLASS 0 QNAME with
      | last other found _ answer_eq => rw [h] at found; cases found; simp [answer_eq]
      | alias _ _ _ _ _ h => cases h
      | loop _ _ _ _ _ h => cases h
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ none => simp [h] at none
  | succ n ih =>
    intro QNAME sub chain empty form
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain empty form h)
    | some alias =>
      cases round zones QTYPE QCLASS (n + 1) QNAME with
      | last _ _ h => cases h
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ none => simp [h] at none
      | loop other target m found is_target eq again answer_eq =>
        cases eq
        right
        intro i _
        obtain ⟨y, at_y, r, mem, r_type, r_at⟩ := loop_reach found is_target again i
        exact ⟨y, at_y, r, sub r (by rw [answer_eq]; exact mem), r_type, r_at⟩
      | alias other target m found is_target eq answer_eq authority =>
        cases eq
        rw [h] at found
        cases found
        rw [answer_eq] at sub empty
        rw [authority] at form ⊢
        have step : next zones QTYPE QCLASS QNAME = some target := by simp [next, h, is_target]
        have here : Continues answer QNAME :=
          ⟨alias, sub _ (by simp), (alias?_spec h).2.1, (alias?_spec h).2.2.1⟩
        have rest : IsQNAME answer target name := by
          cases chain with
          | last none => exact absurd here none
          | cname first rest =>
            have := next_of_cname followed first
            rw [step] at this
            cases this
            exact rest
        refine (ih target (fun rr mem => sub rr (by simp [mem])) rest
          (fun ⟨rr, mem, is⟩ => empty ⟨rr, by simp [mem], is⟩) form).imp id fun all i le => ?_
        cases i with
        | zero => exact ⟨QNAME, rfl, here⟩
        | succ i => rw [reach_succ step]; exact all i (by omega)

/--
A search that ends in a name error ends at the QNAME of RFC 2308, the name at the end of the CNAME records, with
the SOA record of the zone that is the nearest ancestor to it.
-/
private theorem search_nameError {zones : List Zone} [NoDNAME zones] {QTYPE : TYPE} {QCLASS : CLASS} {answer : List RR}
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name : Name} :
    ∀ (n QNAME), (∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr ∈ answer) →
      IsQNAME answer QNAME name → (search zones QTYPE QCLASS n QNAME).nameError = true →
      ∃ zone, nearestZone zones QCLASS name = some zone ∧
        (search zones QTYPE QCLASS n QNAME).Authority = negativeAuthority zone := by
  intro n
  induction n with
  | zero =>
    intro QNAME sub chain error
    cases round zones QTYPE QCLASS 0 QNAME with
    | outside _ _ found => simp [found] at error
    | nameError zone nearest none _ _ _ authority =>
      cases chain with
      | last => exact ⟨zone, nearest, authority⟩
      | cname h _ => have := next_of_cname followed h; simp [next, none] at this
    | referral _ _ _ _ _ _ _ no | data _ _ _ _ _ _ _ no | last _ _ _ _ no => simp [no] at error
    | alias _ _ _ _ _ h => cases h
    | loop _ _ _ _ _ h => cases h
  | succ n ih =>
    intro QNAME sub chain error
    cases round zones QTYPE QCLASS (n + 1) QNAME with
    | outside _ _ found => simp [found] at error
    | nameError zone nearest none _ _ _ authority =>
      cases chain with
      | last => exact ⟨zone, nearest, authority⟩
      | cname h _ => have := next_of_cname followed h; simp [next, none] at this
    | referral _ _ _ _ _ _ _ no | data _ _ _ _ _ _ _ no | last _ _ _ _ no => simp [no] at error
    | loop _ _ _ _ _ _ _ _ _ no => simp [no] at error
    | alias alias target m found is_target eq answer_eq authority error_eq =>
      cases eq
      rw [answer_eq] at sub
      rw [error_eq] at error
      rw [authority]
      have step : next zones QTYPE QCLASS QNAME = some target := by simp [next, found, is_target]
      have here : Continues answer QNAME :=
        ⟨alias, sub _ (by simp), (alias?_spec found).2.1, (alias?_spec found).2.2.1⟩
      have rest : IsQNAME answer target name := by
        cases chain with
        | last none => exact absurd here none
        | cname first rest =>
          have := next_of_cname followed first
          rw [step] at this
          cases this
          exact rest
      exact ih target (fun rr mem => sub rr (by simp [mem])) rest error

/-- Where the search follows no alias, a name error does not depend on the number of aliases that it may follow. -/
private theorem nameError_of_no_alias {zones : List Zone} [NoDNAME zones] {QTYPE : TYPE} {QCLASS : CLASS} {QNAME : Name}
    (no_alias : alias? zones QTYPE QCLASS QNAME = none) (n : Nat) :
    (search zones QTYPE QCLASS n QNAME).nameError = true ↔
      ∃ zone, nearestZone zones QCLASS QNAME = some zone ∧ cut? zone QNAME = none ∧ nodeData zone QNAME = none := by
  cases round zones QTYPE QCLASS n QNAME with
  | outside nearest _ found => simp [found, nearest]
  | referral zone cut nearest is_cut _ _ _ no => simp [no, nearest, is_cut]
  | nameError zone nearest _ no_cut no_data _ _ error => simp [error, nearest, no_cut, no_data]
  | data zone data nearest node _ _ _ no => simp [no, nearest, node]
  | last _ h => simp [no_alias] at h
  | alias _ _ _ h => simp [no_alias] at h
  | loop _ _ _ h => simp [no_alias] at h

/--
The search sets a name error exactly when a search from the QNAME of RFC 2308, the name at the end of the CNAME
records, sets one, unless it was cut off in a chain of aliases.
-/
private theorem search_error {zones : List Zone} [NoDNAME zones] {QTYPE : TYPE} {QCLASS : CLASS} {answer : List RR}
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name : Name} (k : Nat) :
    ∀ (n QNAME), (∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr ∈ answer) → IsQNAME answer QNAME name →
      (search zones QTYPE QCLASS n QNAME).nameError = (search zones QTYPE QCLASS k name).nameError ∨
        ∀ i ≤ n, ∃ x, reach zones QTYPE QCLASS QNAME i = some x ∧ Continues answer x := by
  intro n
  have ends {n QNAME} (chain : IsQNAME answer QNAME name) (none : alias? zones QTYPE QCLASS QNAME = none) :
      (search zones QTYPE QCLASS n QNAME).nameError = (search zones QTYPE QCLASS k name).nameError := by
    have : QNAME = name := by
      cases chain with
      | last => rfl
      | cname h _ => have := next_of_cname followed h; simp [next, none] at this
    subst this
    exact Bool.eq_iff_iff.2 ((nameError_of_no_alias none n).trans (nameError_of_no_alias none k).symm)
  induction n with
  | zero =>
    intro QNAME sub chain
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain h)
    | some alias =>
      right
      intro i le
      obtain rfl : i = 0 := by omega
      refine ⟨QNAME, rfl, alias, sub _ ?_, (alias?_spec h).2.1, (alias?_spec h).2.2.1⟩
      cases round zones QTYPE QCLASS 0 QNAME with
      | last other found _ answer_eq => rw [h] at found; cases found; simp [answer_eq]
      | alias _ _ _ _ _ h => cases h
      | loop _ _ _ _ _ h => cases h
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ none => simp [h] at none
  | succ n ih =>
    intro QNAME sub chain
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain h)
    | some alias =>
      cases round zones QTYPE QCLASS (n + 1) QNAME with
      | last _ _ h => cases h
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ none => simp [h] at none
      | loop other target m found is_target eq again answer_eq =>
        cases eq
        right
        intro i _
        obtain ⟨y, at_y, r, mem, r_type, r_at⟩ := loop_reach found is_target again i
        exact ⟨y, at_y, r, sub r (by rw [answer_eq]; exact mem), r_type, r_at⟩
      | alias other target m found is_target eq answer_eq _ error_eq =>
        cases eq
        rw [h] at found
        cases found
        rw [answer_eq] at sub
        rw [error_eq]
        have step : next zones QTYPE QCLASS QNAME = some target := by simp [next, h, is_target]
        have here : Continues answer QNAME :=
          ⟨alias, sub _ (by simp), (alias?_spec h).2.1, (alias?_spec h).2.2.1⟩
        have rest : IsQNAME answer target name := by
          cases chain with
          | last none => exact absurd here none
          | cname first rest =>
            have := next_of_cname followed first
            rw [step] at this
            cases this
            exact rest
        refine (ih target (fun rr mem => sub rr (by simp [mem])) rest).imp id fun all i le => ?_
        cases i with
        | zero => exact ⟨QNAME, rfl, here⟩
        | succ i => rw [reach_succ step]; exact all i (by omega)

/-- Some zone at or above the name is held, so one of them is the nearest. -/
private theorem nearestZone_of_held {zones : List Zone} {QCLASS : CLASS} {name : Name}
    (held : ∃ zone ∈ zones, zone.CLASS = QCLASS ∧ IsSubdomain name zone.origin) :
    ∃ zone, nearestZone zones QCLASS name = some zone := by
  obtain ⟨zone, mem, cls, sub⟩ := held
  have above : ∀ (labels : List Label) (h) (suffix : List (List UInt8)),
      suffix <:+ labels.map Rfc4343.foldLabel → ∃ x ∈ ancestorsOf labels h, Rfc4343.foldName x = suffix := by
    intro labels
    induction labels with
    | nil =>
      intro h suffix sub
      exact ⟨⟨[], h⟩, by simp [ancestorsOf], by simpa [Rfc4343.foldName, eq_comm] using sub⟩
    | cons label rest ih =>
      intro h suffix sub
      rcases List.suffix_cons_iff.1 sub with same | below
      · exact ⟨⟨label :: rest, h⟩, by simp [ancestorsOf], same.symm⟩
      · obtain ⟨x, x_mem, eq⟩ := ih (by simp at h; omega) suffix below
        exact ⟨x, by simp [ancestorsOf, x_mem], eq⟩
  obtain ⟨x, x_mem, eq⟩ := above name.labels name.length_le _ sub
  refine Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨x, x_mem, ?_⟩)
  exact List.find?_isSome.2 ⟨zone, mem, by simpa [cls] using (show zone.origin ≈ x from eq.symm)⟩

/-- The CNAME records in the answer of the name server are those that its search followed. -/
private theorem followed_of_algorithm {zones : List Zone} [NoDNAME zones] (wf : ∀ zone ∈ zones, Zone.WellFormed zone)
    {QTYPE : TYPE} {QCLASS : CLASS} (n : Nat) (QNAME : Name)
    (empty : QTYPE = .CNAME → ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = QTYPE ∧ rr.CLASS = QCLASS) :
    ∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = .CNAME →
      ∃ name, alias? zones QTYPE QCLASS name = some rr := by
  by_cases type : QTYPE = .CNAME
  · intro rr mem is_cname
    exfalso
    refine empty type ⟨rr, mem, is_cname.trans type.symm, ?_⟩
    have no_alias : alias? zones QTYPE QCLASS QNAME = none := by simp [alias?, type]
    cases round zones QTYPE QCLASS n QNAME with
    | outside _ _ found => simp [found] at mem
    | referral _ _ _ _ _ _ answer => simp [answer] at mem
    | nameError _ _ _ _ _ answer => simp [answer] at mem
    | data other data h node _ answer =>
      rw [answer, List.mem_filter] at mem
      have held := mem_of_nearestZone h
      exact (class_of_nodeData node (wf _ held.1).CLASS rr mem.1).trans held.2
    | last _ h => simp [no_alias] at h
    | alias _ _ _ h => simp [no_alias] at h
    | loop _ _ _ h => simp [no_alias] at h
  · exact answer_alias type _ _

/-- A search for the type CNAME follows no alias, so a name error is for its own name and has an empty answer. -/
private theorem search_nameError_cname {zones : List Zone} [NoDNAME zones] {QCLASS : CLASS} {n : Nat} {QNAME : Name}
    (error : (search zones .CNAME QCLASS n QNAME).nameError = true) :
    (search zones .CNAME QCLASS n QNAME).Answer = [] := by
  have no_alias : alias? zones .CNAME QCLASS QNAME = none := by simp [alias?]
  cases round zones .CNAME QCLASS n QNAME with
  | outside _ _ found => simp [found] at error
  | nameError _ _ _ _ _ answer => exact answer
  | referral _ _ _ _ _ _ _ no | data _ _ _ _ _ _ _ no => simp [no] at error
  | last _ h => simp [no_alias] at h
  | alias _ _ _ h => simp [no_alias] at h
  | loop _ _ _ h => simp [no_alias] at h

/--
2.1: the response of the name server is a name error exactly when its response to the same question for the QNAME
of the text is one: the name at the end of the CNAME records in the answer, which the example of the text shows
with the RCODE NXDOMAIN (RFC 6604, 3, requires this). A query for the type CNAME follows no CNAME record, so it is
left out. A loop of CNAME records has no QNAME at its end, so `chain` leaves it out. `plain` says that the name
server holds no DNAME record: for answers with DNAME records (RFC 6672, 3.1) this is not proved.
-/
theorem nameError_iff_QNAME {zones : List Zone} (plain : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME)
    (query : Message) (type : query.Question.QTYPE ≠ .CNAME)
    {name : Name} (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name) :
    IsNameError (algorithm zones query) ↔
      IsNameError (algorithm zones { query with Question := { query.Question with QNAME := name } }) := by
  haveI : NoDNAME zones := ⟨plain⟩
  have key : ∀ found : Found, (if found.nameError = true then RCODE.NameError
      else if found.tooLong = true then RCODE.YXDomain else RCODE.NoError) = RCODE.NameError ↔
      found.nameError = true := by
    intro found
    cases found.nameError <;> cases found.tooLong <;> simp
  unfold IsNameError
  unfold algorithm at chain ⊢
  by_cases opcode : query.Header.OPCODE = .QUERY
  · simp only [opcode, ne_eq, not_true_eq_false, ↓reduceIte, true_and] at chain ⊢
    have followed := answer_alias (zones := zones) (QCLASS := query.Question.QCLASS) type
      (aliasLimit zones) query.Question.QNAME
    rcases search_error followed (aliasLimit zones) _ _ (fun _ => id) chain with
      same | cut_off
    · rw [key, key, same]
    · obtain ⟨none, m, reached, before⟩ := reach_of_isQNAME followed chain
      obtain ⟨x, at_x, continues⟩ := cut_off m (Nat.le_trans (length_le none reached before) (countP_le_aliasLimit zones))
      rw [reached] at at_x
      cases at_x
      exact absurd continues none
  · simp [opcode]

/--
3: a name error from the name server carries the SOA record of the zone in which the name does not exist. The name
is the QNAME of the text: the one in the question or, if the answer has CNAME records, the name at their end
(2.1, and RFC 6604, 3). `plain` says that the name server holds no DNAME record: for answers with DNAME records
(RFC 6672, 3.1) this is not proved.
-/
theorem nameError_carriesSOA {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone)
    (plain : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME) (query : Message)
    {name : Name} (negative : Denies (algorithm zones query) name) :
    CarriesSOA zones (algorithm zones query) name := by
  haveI : NoDNAME zones := ⟨plain⟩
  obtain ⟨⟨_, code⟩, chain⟩ := negative
  unfold algorithm at code chain ⊢
  split at code
  · cases code
  rename_i opcode
  simp only [opcode, ite_false] at chain ⊢
  simp only at code
  split at code
  · rename_i error
    have followed := followed_of_algorithm wf (aliasLimit zones)
      query.Question.QNAME (QTYPE := query.Question.QTYPE) (QCLASS := query.Question.QCLASS) (by
        intro type ⟨rr, mem, _⟩
        rw [type] at error mem
        rw [search_nameError_cname error] at mem
        cases mem)
    obtain ⟨zone, nearest, authority⟩ := search_nameError followed _ _ (fun _ => id) chain error
    exact carriesSOA wf nearest authority
  · split at code <;> cases code

/--
3: a response of the name server which indicates that no data of the type exists (NODATA) carries the SOA record of the
zone, if the name server holds a zone at or above `name`, the QNAME at the end of the CNAME records in the answer.

Without that condition, the CNAME records lead out of every zone that the name server holds. It is not an authority
for the name there, so the text requires nothing, and the response has no SOA record. A loop of CNAME records has no
QNAME at its end, so `chain` leaves it out. `plain` says that the name server holds no DNAME record: for answers
with DNAME records (RFC 6672, 3.1) this is not proved.
-/
theorem noData_carriesSOA {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone)
    (plain : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME) (query : Message)
    (negative : IsNoData (algorithm zones query)) {name : Name}
    (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (held : ∃ zone ∈ zones, zone.CLASS = query.Question.QCLASS ∧ IsSubdomain name zone.origin) :
    CarriesSOA zones (algorithm zones query) name := by
  haveI : NoDNAME zones := ⟨plain⟩
  obtain ⟨zone, nearest⟩ := nearestZone_of_held held
  obtain ⟨⟨_, code, empty⟩, form⟩ := negative
  unfold InAuthority at form
  unfold algorithm at code empty form chain ⊢
  split at code
  · cases code
  rename_i opcode
  simp only [opcode, ite_false] at empty form chain ⊢
  refine carriesSOA wf nearest ?_
  simp only
  have followed := followed_of_algorithm wf (aliasLimit zones)
    query.Question.QNAME (QTYPE := query.Question.QTYPE) (QCLASS := query.Question.QCLASS) (fun _ => empty)
  rcases search_noData wf followed nearest _ _ (fun _ => id) chain empty form with done | cut_off
  · exact done
  · obtain ⟨none, m, reached, before⟩ := reach_of_isQNAME followed chain
    obtain ⟨x, at_x, continues⟩ := cut_off m (Nat.le_trans (length_le none reached before) (countP_le_aliasLimit zones))
    rw [reached] at at_x
    cases at_x
    exact absurd continues none

end DNS.RFC.Rfc2308
