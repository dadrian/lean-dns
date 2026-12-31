import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.NameServer

/-!
# RFC 2308: what it requires of the algorithms

This file is part of the module of RFC 2308, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

The file is apart from `DNS/RFC/Rfc2308.lean` because the algorithms use the definitions of that one. It uses the
lemmas on the name server's search in `DNS/Lookup/NameServer.lean`, which is ours.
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

/--
The CNAME record that the search follows at the name, if there is one: a CNAME record at the node or at the source
of synthesis, or the one that is synthesized from a DNAME record above the name (RFC 6672, 3.1).
-/
private def alias? (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (QNAME : Name) : Option RR :=
  if QTYPE = .CNAME then none else
    (nearestZone zones QCLASS QNAME).bind fun zone =>
      if (cut? zone QNAME).isSome then none else
        match redirection zone QNAME with
        | some dname => Rfc6672.synthesized dname QNAME
        | none => (nodeData zone QNAME).bind (·.find? (·.TYPE = .CNAME))

/-- The CNAME records of a section. -/
private def cnames (rrs : List RR) : List RR := rrs.filter (·.TYPE = .CNAME)

/-- The name to which the CNAME record of the answer section at the name leads. -/
private def next (answer : List RR) (name : Name) : Option Name :=
  (answer.find? fun rr => rr.TYPE = .CNAME ∧ rr.NAME ≈ name).bind CNAME?

/-- The name that the CNAME records of the answer section reach from a name, after a number of them. -/
private def reach (answer : List RR) (QNAME : Name) : Nat → Option Name
  | 0 => some QNAME
  | n + 1 => (reach answer QNAME n).bind (next answer)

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
The name server holds no DNAME record. Then the names that an answer passes are bounded by the number of CNAME
records that it holds, so the limit on the aliases that it follows cuts no chain that ends.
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

/-! ## The CNAME records of an answer section -/

private theorem mem_cnames {rrs : List RR} {rr : RR} : rr ∈ cnames rrs ↔ rr ∈ rrs ∧ rr.TYPE = .CNAME := by
  simp [cnames, List.mem_filter]

/-- A DNAME record that is taken out of a section is none of its CNAME records. -/
private theorem cnames_once (QTYPE : TYPE) {dname : RR} (d_type : dname.TYPE = .DNAME) (rrs : List RR) :
    cnames (if QTYPE = .DNAME then rrs else rrs.filter (· ≠ dname)) = cnames rrs := by
  split
  · rfl
  · unfold cnames
    rw [List.filter_filter]
    refine List.filter_congr fun rr _ => ?_
    by_cases type : rr.TYPE = .CNAME
    · have : rr ≠ dname := fun eq => by rw [eq, d_type] at type; cases type
      simp [type, this]
    · simp [type]

/-- The search looks for a CNAME record at a name among the CNAME records. -/
private theorem any_cnames (rrs : List RR) (x : Name) :
    (rrs.any fun rr => rr.TYPE = .CNAME ∧ rr.NAME ≈ x) = ((cnames rrs).any fun rr => rr.NAME ≈ x) := by
  unfold cnames
  rw [List.any_filter]
  exact congrArg _ (funext fun rr => Bool.decide_and _ _)

/-- The answer section up to the first CNAME record at a name has the CNAME records up to it. -/
private theorem cnames_takeWhile (x : Name) : ∀ rrs : List RR,
    cnames (rrs.takeWhile fun rr => ¬ (rr.TYPE = .CNAME ∧ rr.NAME ≈ x)) =
      (cnames rrs).takeWhile fun rr => ¬ rr.NAME ≈ x
  | [] => rfl
  | rr :: rrs => by
    have ih := cnames_takeWhile x rrs
    unfold cnames at ih ⊢
    by_cases type : rr.TYPE = .CNAME
    · by_cases at_x : rr.NAME ≈ x
      · simp [type, at_x]
      · simp only [List.takeWhile_cons, List.filter_cons, type, at_x, and_false, not_false_eq_true, decide_true,
          ↓reduceIte, List.cons.injEq, true_and]
        exact ih
    · simp only [List.takeWhile_cons, List.filter_cons, type, false_and, not_false_eq_true, decide_true,
        ↓reduceIte, decide_false, Bool.false_eq_true]
      exact ih

/-! ## One round of the search -/

/-- What one round of the search gives. -/
private inductive Round (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (aliases : Nat)
    (QNAME : Name) (found : Found) : Prop
  | outside : nearestZone zones QCLASS QNAME = none → alias? zones QTYPE QCLASS QNAME = none → found = {} →
      Round ..
  | referral (zone cut) : nearestZone zones QCLASS QNAME = some zone → cut? zone QNAME = some cut →
      alias? zones QTYPE QCLASS QNAME = none →
      found.Authority = (zone.RRs.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ cut) → found.Answer = [] →
      found.nameError = false → found.tooLong = false → Round ..
  | nameError (zone) : nearestZone zones QCLASS QNAME = some zone → alias? zones QTYPE QCLASS QNAME = none →
      cut? zone QNAME = none → redirection zone QNAME = none → nodeData zone QNAME = none → found.Answer = [] →
      found.Authority = negativeAuthority zone → found.nameError = true → found.tooLong = false → Round ..
  | data (zone data) : nearestZone zones QCLASS QNAME = some zone → redirection zone QNAME = none →
      nodeData zone QNAME = some data → alias? zones QTYPE QCLASS QNAME = none →
      found.Answer = data.filter (·.TYPE = QTYPE) →
      found.Authority = (if found.Answer.isEmpty then negativeAuthority zone else []) →
      found.nameError = false → found.tooLong = false → Round ..
  | tooLong (zone dname) : nearestZone zones QCLASS QNAME = some zone → cut? zone QNAME = none →
      redirection zone QNAME = some dname → Rfc6672.redirected QNAME dname = none →
      alias? zones QTYPE QCLASS QNAME = none → found.Answer = [dname] →
      found.nameError = false → found.tooLong = true → Round ..
  | synthesized (zone dname target) : QTYPE = .CNAME → nearestZone zones QCLASS QNAME = some zone →
      cut? zone QNAME = none → redirection zone QNAME = some dname →
      Rfc6672.redirected QNAME dname = some target →
      found.Answer = [dname, Rfc6672.synthesize dname QNAME target] →
      found.nameError = false → found.tooLong = false → Round ..
  | last (alias) : alias? zones QTYPE QCLASS QNAME = some alias → aliases = 0 → cnames found.Answer = [alias] →
      found.nameError = false → found.tooLong = false → Round ..
  | alias (alias target n) : alias? zones QTYPE QCLASS QNAME = some alias → CNAME? alias = some target →
      aliases = n + 1 →
      cnames found.Answer = alias :: cnames (search zones QTYPE QCLASS n target).Answer →
      (∀ rr ∈ (search zones QTYPE QCLASS n target).Answer, rr.TYPE = QTYPE → rr ∈ found.Answer) →
      found.Authority = (search zones QTYPE QCLASS n target).Authority →
      found.nameError = (search zones QTYPE QCLASS n target).nameError →
      found.tooLong = (search zones QTYPE QCLASS n target).tooLong → Round ..
  | loop (alias target n) : alias? zones QTYPE QCLASS QNAME = some alias → CNAME? alias = some target →
      aliases = n + 1 →
      ((cnames (search zones QTYPE QCLASS n target).Answer).any fun rr => rr.NAME ≈ QNAME) = true →
      cnames found.Answer =
        alias :: (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ QNAME) →
      found.Authority = [] → found.nameError = false → found.tooLong = false → Round ..

private theorem round (zones QTYPE QCLASS aliases QNAME) :
    Round zones QTYPE QCLASS aliases QNAME (search zones QTYPE QCLASS aliases QNAME) := by
  unfold search
  split
  case h_2 none => exact .outside none (by simp [alias?, none]) rfl
  case h_1 zone nearest =>
    split
    case h_1 cut is_cut =>
      have is_cut : cut? zone QNAME = some cut := is_cut
      exact .referral zone cut nearest is_cut (by simp [alias?, nearest, is_cut]) rfl rfl rfl rfl
    case h_2 no_cut =>
      have no_cut : cut? zone QNAME = none := no_cut
      split
      case h_1 dname redirection =>
        obtain ⟨-, d_type, -⟩ := redirection_eq_some redirection
        have found : alias? zones QTYPE QCLASS QNAME =
            if QTYPE = .CNAME then none else Rfc6672.synthesized dname QNAME := by
          simp [alias?, nearest, no_cut, redirection]
        have a_type (target : Name) : (Rfc6672.synthesize dname QNAME target).TYPE = .CNAME := rfl
        have one (target : Name) : cnames [dname, Rfc6672.synthesize dname QNAME target] =
            [Rfc6672.synthesize dname QNAME target] := by
          simp [cnames, d_type, a_type]
        split
        case h_1 redirected =>
          exact .tooLong zone dname nearest no_cut redirection redirected
            (by simp [found, Rfc6672.synthesized, redirected]) rfl rfl rfl
        case h_2 target n redirected =>
          split
          case isTrue type => exact .synthesized zone dname target type nearest no_cut redirection redirected rfl rfl rfl
          case isFalse type =>
            have found : alias? zones QTYPE QCLASS QNAME = some (Rfc6672.synthesize dname QNAME target) := by
              simp [found, type, Rfc6672.synthesized, redirected]
            dsimp only
            split
            case isTrue again =>
              refine .loop _ target n found rfl rfl (by rw [← any_cnames]; exact again) ?_ rfl rfl rfl
              simp only [cnames, List.filter_cons, d_type, a_type, decide_true, ↓reduceIte]
              simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
              exact (cnames_once QTYPE d_type _).trans (cnames_takeWhile QNAME _)
            case isFalse =>
              refine .alias _ target n found rfl rfl ?_ (fun rr mem rr_type => ?_) rfl rfl rfl
              · simp only [cnames, List.filter_cons, d_type, a_type, decide_true, ↓reduceIte]
                simp only [reduceCtorEq, decide_false, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
                exact cnames_once QTYPE d_type _
              · refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
                split
                · exact mem
                · next other =>
                  refine List.mem_filter.2 ⟨mem, decide_eq_true fun eq => other ?_⟩
                  rw [← rr_type, eq, d_type]
        case h_3 target redirected =>
          by_cases type : QTYPE = .CNAME
          · exact .synthesized zone dname target type nearest no_cut redirection redirected rfl rfl rfl
          · exact .last _ (by simp [found, type, Rfc6672.synthesized, redirected]) rfl (one target) rfl rfl
      case h_2 redirection =>
        change Round _ _ _ _ _ (match nodeData zone QNAME with | none => _ | some data => _)
        have found : alias? zones QTYPE QCLASS QNAME = if QTYPE = .CNAME then none else
            (nodeData zone QNAME).bind (·.find? (·.TYPE = .CNAME)) := by
          simp [alias?, nearest, no_cut, redirection]
        split
        case h_1 none =>
          exact .nameError zone nearest (by simp [found, none]) no_cut redirection none rfl rfl rfl rfl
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
              have at_name : alias.NAME ≈ QNAME := by
                split at is_alias
                · cases is_alias
                · exact name_of_nodeData some_data alias (List.mem_of_find?_eq_some is_alias)
              have same : (fun rr : RR => decide (rr.NAME ≈ alias.NAME)) = fun rr => decide (rr.NAME ≈ QNAME) :=
                funext fun rr => decide_eq_decide.2 ⟨(Setoid.trans · at_name), (Setoid.trans · (Setoid.symm at_name))⟩
              have same' : (fun rr : RR => decide (rr.TYPE = .CNAME ∧ rr.NAME ≈ alias.NAME)) =
                  fun rr => decide (rr.TYPE = .CNAME ∧ rr.NAME ≈ QNAME) :=
                funext fun rr => decide_eq_decide.2
                  ⟨fun h => ⟨h.1, Setoid.trans h.2 at_name⟩, fun h => ⟨h.1, Setoid.trans h.2 (Setoid.symm at_name)⟩⟩
              have same'' : (fun rr : RR => decide (¬ (rr.TYPE = .CNAME ∧ rr.NAME ≈ alias.NAME))) =
                  fun rr => decide (¬ (rr.TYPE = .CNAME ∧ rr.NAME ≈ QNAME)) :=
                funext fun rr => decide_eq_decide.2
                  ⟨fun h g => h ⟨g.1, Setoid.trans g.2 (Setoid.symm at_name)⟩, fun h g => h ⟨g.1, Setoid.trans g.2 at_name⟩⟩
              dsimp only
              rw [same', same'']
              split
              case isTrue again =>
                refine .loop alias target n found is_target rfl (by rw [← any_cnames]; exact again) ?_ rfl rfl rfl
                simp only [cnames, List.filter_cons, type, decide_true, ↓reduceIte, List.cons.injEq, true_and]
                exact cnames_takeWhile QNAME _
              case isFalse =>
                refine .alias alias target n found is_target rfl ?_ (fun rr mem _ => List.mem_cons_of_mem _ mem)
                  rfl rfl rfl
                simp [cnames, type]
            case h_2 none =>
              have := cname?_isSome alias
              simp [none, type] at this
          case h_2 alias is_alias =>
            have type : alias.TYPE = .CNAME := by
              split at is_alias
              · cases is_alias
              · simpa using List.find?_some is_alias
            exact .last alias (found.trans is_alias) rfl (by simp [cnames, type]) rfl rfl
          case h_3 none => exact .data zone data nearest redirection some_data (found.trans none) rfl rfl rfl rfl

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

private theorem redirection_congr (zone) {x y : Name} (h : x ≈ y) : redirection zone x = redirection zone y := by
  have by_fold (name : Name) : redirection zone name =
      if Zone.Exists zone name then none else
        (((ancestors name).map Rfc4343.foldName).find? fun labels =>
          Rfc4343.foldName zone.origin <:+ labels ∧ ∃ rr ∈ zone.RRs, labels <:+ Rfc4343.foldName rr.NAME).bind
            fun labels => zone.RRs.find? fun rr => rr.TYPE = .DNAME ∧ Rfc4343.foldName rr.NAME = labels := by
    rw [List.find?_map, Option.bind_map]
    rfl
  rw [by_fold, by_fold, ancestors_congr h]
  simp only [exists_congr' zone h]

private theorem alias?_congr (zones QTYPE QCLASS) {x y : Name} (h : x ≈ y) :
    (alias? zones QTYPE QCLASS x).isSome = (alias? zones QTYPE QCLASS y).isSome := by
  unfold alias?
  split
  · rfl
  rw [nearestZone_congr zones QCLASS h]
  cases nearestZone zones QCLASS y with
  | none => rfl
  | some zone =>
    simp only [Option.bind_some, cut?_congr zone h]
    split
    · rfl
    rw [redirection_congr zone h]
    cases redirection zone y with
    | some dname =>
      simp only [Rfc6672.synthesized, Option.isSome_map]
      refine Bool.eq_iff_iff.2 ⟨fun some => ?_, fun some => ?_⟩
      · obtain ⟨_, is⟩ := Option.isSome_iff_exists.1 some
        obtain ⟨_, is, _⟩ := Rfc6672.redirected_congr h is
        simp [is]
      · obtain ⟨_, is⟩ := Option.isSome_iff_exists.1 some
        obtain ⟨_, is, _⟩ := Rfc6672.redirected_congr (Setoid.symm h) is
        simp [is]
    | none =>
      simp only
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
          · simp only [Option.bind_some, List.find?_map, Option.isSome_map]
            rfl
          · rfl

/-! ## The chain of aliases -/

private theorem alias?_spec {zones QTYPE QCLASS QNAME alias} (h : alias? zones QTYPE QCLASS QNAME = some alias) :
    QTYPE ≠ .CNAME ∧ alias.TYPE = .CNAME ∧ alias.NAME ≈ QNAME := by
  unfold alias? at h
  split at h
  · cases h
  rename_i type
  obtain ⟨zone, nearest, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · cases h
  split at h
  · obtain ⟨target, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨type, rfl, Setoid.refl _⟩
  · obtain ⟨data, node, h⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨type, by simpa using List.find?_some h, name_of_nodeData node alias (List.mem_of_find?_eq_some h)⟩

/-- Without DNAME records, the CNAME record that the search follows has the data of one that the name server holds. -/
private theorem alias?_held {zones QTYPE QCLASS QNAME alias} [NoDNAME zones]
    (h : alias? zones QTYPE QCLASS QNAME = some alias) :
    ∃ rr ∈ zones.flatMap (·.RRs), CNAME? rr = CNAME? alias := by
  unfold alias? at h
  split at h
  · cases h
  obtain ⟨zone, nearest, h⟩ := Option.bind_eq_some_iff.1 h
  have zone_mem := (mem_of_nearestZone nearest).1
  split at h
  · cases h
  rw [redirection_none zone_mem QNAME] at h
  obtain ⟨data, node, h⟩ := Option.bind_eq_some_iff.1 h
  have mem := List.mem_of_find?_eq_some h
  unfold nodeData at node
  split at node
  · cases node
    simp only [List.mem_filter, decide_eq_true_eq] at mem
    exact ⟨alias, List.mem_flatMap.2 ⟨zone, zone_mem, mem.1⟩, rfl⟩
  · obtain ⟨source, _, node⟩ := Option.bind_eq_some_iff.1 node
    split at node
    · cases node
      obtain ⟨rr, rr_mem, rfl⟩ := List.mem_map.1 mem
      exact ⟨rr, List.mem_flatMap.2 ⟨zone, zone_mem, (List.mem_filter.1 rr_mem).1⟩, (cname?_name rr QNAME).symm⟩
    · cases node

/-- The answer has a CNAME record at the name. -/
private def Continues (answer : List RR) (name : Name) : Prop := ∃ rr ∈ answer, rr.TYPE = .CNAME ∧ rr.NAME ≈ name

/-- The answer has no two CNAME records at one name. -/
private def Once (answer : List RR) : Prop :=
  ∀ a ∈ answer, ∀ b ∈ answer, a.TYPE = .CNAME → b.TYPE = .CNAME → a.NAME ≈ b.NAME → a = b

private theorem once_of_pairwise : ∀ {answer : List RR},
    answer.Pairwise (fun a b => a.TYPE = .CNAME → b.TYPE = .CNAME → ¬ b.NAME ≈ a.NAME) → Once answer
  | [], _ => fun _ mem => nomatch mem
  | rr :: rest, h => by
    rw [List.pairwise_cons] at h
    intro a a_mem b b_mem a_type b_type same
    rcases List.mem_cons.1 a_mem with a_eq | a_rest <;> rcases List.mem_cons.1 b_mem with b_eq | b_rest
    · rw [a_eq, b_eq]
    · subst a_eq
      exact absurd (Setoid.symm same) (h.1 b b_rest a_type b_type)
    · subst b_eq
      exact absurd same (h.1 a a_rest b_type a_type)
    · exact once_of_pairwise h.2 a a_rest b b_rest a_type b_type same

private theorem type_of_some {rr : RR} {target : Name} (h : CNAME? rr = some target) : rr.TYPE = .CNAME := by
  have := cname?_isSome rr
  rw [h] at this
  exact of_decide_eq_true this.symm

section
variable {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS} {answer : List RR}

private theorem next_of_mem (once : Once answer) {rr : RR} {name target : Name} (mem : rr ∈ answer)
    (at_name : rr.NAME ≈ name) (cname : CNAME? rr = some target) : next answer name = some target := by
  have type := type_of_some cname
  unfold next
  cases found : answer.find? (fun rr => rr.TYPE = .CNAME ∧ rr.NAME ≈ name) with
  | none => exact absurd (decide_eq_true ⟨type, at_name⟩) (List.find?_eq_none.1 found rr mem)
  | some other =>
    have holds := List.find?_some found
    simp only [decide_eq_true_eq] at holds
    rw [once other (List.mem_of_find?_eq_some found) rr mem holds.1 type
      (Setoid.trans holds.2 (Setoid.symm at_name))]
    exact cname

private theorem next_of_cname (once : Once answer) {name target : Name}
    (h : ∃ rr ∈ answer, rr.RDATA = .CNAME target ∧ rr.NAME ≈ name) : next answer name = some target := by
  obtain ⟨rr, mem, data, at_name⟩ := h
  exact next_of_mem once mem at_name (cname?_eq data)

private theorem reach_succ {name target : Name} (h : next answer name = some target) (n : Nat) :
    reach answer name (n + 1) = reach answer target n := by
  induction n with
  | zero => simp [reach, h]
  | succ n ih => rw [reach, ih, reach]

/-- The QNAME of RFC 2308 is the first name that the CNAME records reach at which the answer has no CNAME record. -/
private theorem reach_of_isQNAME (once : Once answer) {question QNAME : Name} (h : IsQNAME answer question QNAME) :
    ¬ Continues answer QNAME ∧ ∃ m, reach answer question m = some QNAME ∧
      ∀ i < m, ∃ x, reach answer question i = some x ∧ Continues answer x := by
  induction h with
  | last none => exact ⟨none, 0, rfl, by simp⟩
  | @cname name target QNAME h _ ih =>
    have step := next_of_cname once h
    obtain ⟨none, m, reached, before⟩ := ih
    refine ⟨none, m + 1, by rw [reach_succ step, reached], fun i lt => ?_⟩
    cases i with
    | zero =>
      obtain ⟨rr, mem, data, at_name⟩ := h
      exact ⟨name, rfl, rr, mem, type_of_cname data, at_name⟩
    | succ i => rw [reach_succ step]; exact before i (by omega)

private theorem reach_shift {name : Name} {i j : Nat} (h : reach answer name i = reach answer name j) (k : Nat) :
    reach answer name (i + k) = reach answer name (j + k) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [← Nat.add_assoc, ← Nat.add_assoc, reach, reach, ih]

/--
A chain that ends is no longer than a list that has the data of each CNAME record of the answer: a longer one would
be a loop.
-/
private theorem length_le {question QNAME : Name} {m : Nat} (targets : List Name)
    (held : ∀ rr ∈ answer, ∀ target, CNAME? rr = some target → target ∈ targets)
    (none : ¬ Continues answer QNAME) (reached : reach answer question m = some QNAME)
    (before : ∀ i < m, ∃ x, reach answer question i = some x ∧ Continues answer x) : m ≤ targets.length := by
  let names := (List.range m).map fun i => reach answer question (i + 1)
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
  have subset : names ⊆ targets.map some := by
    intro name mem
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 mem
    have hi := List.mem_range.1 hi
    have some_name : ∃ t, reach answer question (i + 1) = some t := by
      by_cases last : i + 1 = m
      · exact ⟨_, last ▸ reached⟩
      · obtain ⟨x, h, _⟩ := before (i + 1) (by omega)
        exact ⟨x, h⟩
    obtain ⟨t, h⟩ := some_name
    simp only [h]
    rw [reach] at h
    obtain ⟨x, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rr, found, target⟩ := Option.bind_eq_some_iff.1 h
    exact List.mem_map.2 ⟨t, held rr (List.mem_of_find?_eq_some found) t target, rfl⟩
  have := nodup.length_le_of_subset subset
  simp only [names, List.length_map, List.length_range] at this
  exact this

/-- Without DNAME records, a chain that ends is no longer than the number of aliases that the name server follows. -/
private theorem length_le_held [NoDNAME zones]
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {question QNAME : Name} {m : Nat} (none : ¬ Continues answer QNAME)
    (reached : reach answer question m = some QNAME)
    (before : ∀ i < m, ∃ x, reach answer question i = some x ∧ Continues answer x) : m ≤ aliasLimit zones := by
  have h := length_le ((zones.flatMap (·.RRs)).filterMap CNAME?) (fun rr mem target cname => by
    obtain ⟨name, found⟩ := followed rr mem (type_of_some cname)
    obtain ⟨held, held_mem, same⟩ := alias?_held found
    exact List.mem_filterMap.2 ⟨held, held_mem, same.trans cname⟩) none reached before
  rw [List.length_filterMap_eq_countP] at h
  simp only [cname?_isSome] at h
  exact Nat.le_trans h (countP_le_aliasLimit zones)

/-- A chain that ends is no longer than the number of CNAME records in the answer. -/
private theorem length_le_answer {question QNAME : Name} {m : Nat} (none : ¬ Continues answer QNAME)
    (reached : reach answer question m = some QNAME)
    (before : ∀ i < m, ∃ x, reach answer question i = some x ∧ Continues answer x) :
    m ≤ answer.countP (·.TYPE = .CNAME) := by
  have h := length_le (answer.filterMap CNAME?) (fun rr mem target cname =>
    List.mem_filterMap.2 ⟨rr, mem, cname⟩) none reached before
  rw [List.length_filterMap_eq_countP] at h
  simp only [cname?_isSome] at h
  exact h

/-- Where the search follows no alias at a name, the chain of CNAME records in the answer ends there. -/
private theorem end_of_no_alias
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {QNAME name : Name} (chain : IsQNAME answer QNAME name) (none : alias? zones QTYPE QCLASS QNAME = none) :
    QNAME = name := by
  cases chain with
  | last => rfl
  | cname h _ =>
    obtain ⟨rr, mem, data, at_name⟩ := h
    obtain ⟨other, found⟩ := followed rr mem (type_of_cname data)
    have := alias?_congr zones QTYPE QCLASS (Setoid.trans (Setoid.symm (alias?_spec found).2.2) at_name)
    rw [found, none] at this
    cases this

/-- The chain of CNAME records in the answer goes on from the data of the CNAME record at a name. -/
private theorem chain_step (once : Once answer) {QNAME target name : Name} {alias : RR} (mem : alias ∈ answer)
    (at_name : alias.NAME ≈ QNAME) (is_target : CNAME? alias = some target) (chain : IsQNAME answer QNAME name) :
    IsQNAME answer target name := by
  cases chain with
  | last none => exact absurd ⟨alias, mem, type_of_some is_target, at_name⟩ none
  | cname first rest =>
    have := next_of_cname once first
    rw [next_of_mem once mem at_name is_target] at this
    cases this
    exact rest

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

section
variable {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS}

/-- Where the search follows no alias, the answer has no CNAME record, except for the QTYPE CNAME. -/
private theorem cnames_nil (type : QTYPE ≠ .CNAME) {n : Nat} {QNAME : Name}
    (none : alias? zones QTYPE QCLASS QNAME = none) : cnames (search zones QTYPE QCLASS n QNAME).Answer = [] := by
  cases round zones QTYPE QCLASS n QNAME with
  | outside _ _ found => rw [found]; rfl
  | referral _ _ _ _ _ _ answer => rw [answer]; rfl
  | nameError _ _ _ _ _ _ answer => rw [answer]; rfl
  | data _ _ _ _ _ _ answer =>
    rw [answer]
    refine List.eq_nil_iff_forall_not_mem.2 fun rr mem => type ?_
    obtain ⟨mem, is_cname⟩ := mem_cnames.1 mem
    exact (of_decide_eq_true (List.mem_filter.1 mem).2).symm.trans is_cname
  | tooLong _ _ _ _ redirection _ _ answer =>
    rw [answer]
    simp [cnames, (redirection_eq_some redirection).2.1]
  | synthesized _ _ _ is_cname => exact absurd is_cname type
  | last _ h | alias _ _ _ h | loop _ _ _ h =>
    rw [none] at h
    cases h

/-- The CNAME record that the search follows at a name is in the answer. -/
private theorem alias_mem {n : Nat} {QNAME : Name} {alias : RR} (h : alias? zones QTYPE QCLASS QNAME = some alias) :
    alias ∈ cnames (search zones QTYPE QCLASS n QNAME).Answer := by
  cases round zones QTYPE QCLASS n QNAME with
  | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
    rw [h] at none
    cases none
  | synthesized _ _ _ is_cname => exact absurd is_cname (alias?_spec h).1
  | last other found _ answer | alias other _ _ found _ _ answer | loop other _ _ found _ _ _ answer =>
    rw [h] at found
    cases found
    rw [answer]
    exact List.mem_cons_self

/-- The CNAME records of the answer are those that the search followed, except for the QTYPE CNAME. -/
private theorem answer_alias (type : QTYPE ≠ .CNAME) :
    ∀ (n QNAME), ∀ rr ∈ cnames (search zones QTYPE QCLASS n QNAME).Answer,
      ∃ name, alias? zones QTYPE QCLASS name = some rr := by
  intro n
  induction n with
  | zero =>
    intro QNAME rr mem
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => rw [cnames_nil type h] at mem; cases mem
    | some alias =>
      cases round zones QTYPE QCLASS 0 QNAME with
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
        rw [h] at none
        cases none
      | synthesized _ _ _ is_cname => exact absurd is_cname type
      | last other found _ answer => rw [answer, List.mem_singleton] at mem; exact ⟨_, mem ▸ found⟩
      | alias _ _ _ _ _ eq => cases eq
      | loop _ _ _ _ _ eq => cases eq
  | succ n ih =>
    intro QNAME rr mem
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => rw [cnames_nil type h] at mem; cases mem
    | some alias =>
      cases round zones QTYPE QCLASS (n + 1) QNAME with
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
        rw [h] at none
        cases none
      | synthesized _ _ _ is_cname => exact absurd is_cname type
      | last _ _ eq => cases eq
      | loop other target m found _ eq _ answer =>
        cases eq
        rw [answer, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, found⟩
        · exact ih _ _ ((List.takeWhile_prefix _).subset mem)
      | alias other target m found _ eq answer =>
        cases eq
        rw [answer, List.mem_cons] at mem
        rcases mem with rfl | mem
        · exact ⟨_, found⟩
        · exact ih _ _ mem

/--
If the answer of a search has a CNAME record at `x`, the name of the search is `x`, or the answer has a CNAME
record at the name of the search before the one at `x`.
-/
private theorem loop_head (type : QTYPE ≠ .CNAME) (m : Nat) (t x : Name)
    (again : ((cnames (search zones QTYPE QCLASS m t).Answer).any fun rr => rr.NAME ≈ x) = true) :
    t ≈ x ∨ ∃ r ∈ (cnames (search zones QTYPE QCLASS m t).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x),
      r.TYPE = .CNAME ∧ r.NAME ≈ t := by
  cases h : alias? zones QTYPE QCLASS t with
  | none => rw [cnames_nil type h] at again; cases again
  | some alias =>
    have first (rest : List RR) :
        t ≈ x ∨ ∃ r ∈ (alias :: rest).takeWhile (fun rr => ¬ rr.NAME ≈ x), r.TYPE = .CNAME ∧ r.NAME ≈ t := by
      by_cases at_x : alias.NAME ≈ x
      · exact .inl (Setoid.trans (Setoid.symm (alias?_spec h).2.2) at_x)
      · exact .inr ⟨alias, by simp [at_x], (alias?_spec h).2.1, (alias?_spec h).2.2⟩
    cases round zones QTYPE QCLASS m t with
    | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
      rw [h] at none
      cases none
    | synthesized _ _ _ is_cname => exact absurd is_cname type
    | last other found _ answer | alias other _ _ found _ _ answer | loop other _ _ found _ _ _ answer =>
      rw [h] at found
      cases found
      rw [answer]
      exact first _

/--
Up to the first record at `x`, the CNAME records of an answer lead on: the target of each is `x`, or a CNAME
record at the target is there too.
-/
private theorem loop_closed (type : QTYPE ≠ .CNAME) : ∀ (m : Nat) (t x : Name),
    ((cnames (search zones QTYPE QCLASS m t).Answer).any fun rr => rr.NAME ≈ x) = true →
    ∀ rr ∈ (cnames (search zones QTYPE QCLASS m t).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x), ∀ u,
      CNAME? rr = some u →
      u ≈ x ∨ ∃ r ∈ (cnames (search zones QTYPE QCLASS m t).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x),
        r.TYPE = .CNAME ∧ r.NAME ≈ u := by
  intro m
  induction m with
  | zero =>
    intro t x again rr rr_mem u cname
    obtain ⟨w, mem, at_x⟩ := List.any_eq_true.1 again
    replace at_x := of_decide_eq_true at_x
    have not_x : ¬ rr.NAME ≈ x :=
      of_decide_eq_true (of_mem_takeWhile (p := fun rr : RR => decide (¬ rr.NAME ≈ x)) rr_mem)
    replace rr_mem := (List.takeWhile_prefix _).subset rr_mem
    exfalso
    cases h : alias? zones QTYPE QCLASS t with
    | none => rw [cnames_nil type h] at mem; cases mem
    | some alias =>
      cases round zones QTYPE QCLASS 0 t with
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
        rw [h] at none
        cases none
      | synthesized _ _ _ is_cname => exact absurd is_cname type
      | last _ _ _ answer =>
        rw [answer, List.mem_singleton] at mem rr_mem
        subst mem rr_mem
        exact not_x at_x
      | alias _ _ _ _ _ eq => cases eq
      | loop _ _ _ _ _ eq => cases eq
  | succ n ih =>
    intro t x again rr rr_mem u cname
    obtain ⟨w, mem, at_x⟩ := List.any_eq_true.1 again
    replace at_x := of_decide_eq_true at_x
    -- The CNAME record of this round, followed by the answer for its target up to the first record at `x`.
    have step {alias : RR} {target : Name} (is_target : CNAME? alias = some target)
        (again : ((cnames (search zones QTYPE QCLASS n target).Answer).any fun rr => rr.NAME ≈ x) = true)
        (rr_mem : rr ∈ alias ::
          (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x)) :
        u ≈ x ∨ ∃ r ∈ alias ::
            (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x),
          r.TYPE = .CNAME ∧ r.NAME ≈ u := by
      rcases List.mem_cons.1 rr_mem with rfl | rr_mem
      · rw [is_target] at cname
        cases cname
        exact (loop_head type n u x again).imp id fun ⟨r, r_mem, is⟩ => ⟨r, List.mem_cons_of_mem _ r_mem, is⟩
      · exact (ih target x again rr rr_mem u cname).imp id fun ⟨r, r_mem, is⟩ =>
          ⟨r, List.mem_cons_of_mem _ r_mem, is⟩
    cases h : alias? zones QTYPE QCLASS t with
    | none => rw [cnames_nil type h] at mem; cases mem
    | some alias =>
      cases round zones QTYPE QCLASS (n + 1) t with
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
        rw [h] at none
        cases none
      | synthesized _ _ _ is_cname => exact absurd is_cname type
      | last _ _ eq => cases eq
      | alias other target k found is_target eq answer =>
        cases eq
        rw [answer] at mem rr_mem ⊢
        by_cases h : other.NAME ≈ x
        · simp [h] at rr_mem
        · have keep : (other :: cnames (search zones QTYPE QCLASS n target).Answer).takeWhile
              (fun rr => ¬ rr.NAME ≈ x) =
              other :: (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ x) := by
            simp [h]
          rw [keep] at rr_mem ⊢
          rcases List.mem_cons.1 mem with rfl | mem
          · exact absurd at_x h
          · exact step is_target (List.any_eq_true.2 ⟨w, mem, decide_eq_true at_x⟩) rr_mem
      | loop other target k found is_target eq _ answer =>
        cases eq
        rw [answer] at mem rr_mem ⊢
        by_cases h : other.NAME ≈ x
        · simp [h] at rr_mem
        · rcases List.mem_cons.1 mem with rfl | mem
          · exact absurd at_x h
          · have keep : (other :: (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile
                (fun rr => ¬ rr.NAME ≈ t)).takeWhile (fun rr => ¬ rr.NAME ≈ x) =
                other :: (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile
                  (fun rr => ¬ rr.NAME ≈ x) := by
              rw [List.takeWhile_cons]
              simp only [h, not_false_eq_true, decide_true, ↓reduceIte]
              rw [takeWhile_takeWhile_of_mem (by simpa using at_x) mem]
            rw [keep] at rr_mem ⊢
            exact step is_target
              (List.any_eq_true.2 ⟨w, (List.takeWhile_prefix _).subset mem, decide_eq_true at_x⟩) rr_mem

/-- Where the search finds a loop of aliases, every name that the CNAME records reach has one in the answer. -/
private theorem loop_reach {answer : List RR} (once : Once answer) {alias : RR} {target QNAME : Name} {n : Nat}
    (found : alias? zones QTYPE QCLASS QNAME = some alias) (is_target : CNAME? alias = some target)
    (again : ((cnames (search zones QTYPE QCLASS n target).Answer).any fun rr => rr.NAME ≈ QNAME) = true)
    (sub : ∀ rr ∈ alias ::
      (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ QNAME), rr ∈ answer)
    (i : Nat) : ∃ y, reach answer QNAME i = some y ∧ Continues answer y := by
  have spec := alias?_spec found
  have here {u : Name} (h : u ≈ QNAME ∨
      ∃ r ∈ (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ QNAME),
        r.TYPE = .CNAME ∧ r.NAME ≈ u) :
      ∃ r ∈ alias ::
        (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ QNAME),
        r.TYPE = .CNAME ∧ r.NAME ≈ u := by
    rcases h with same | ⟨r, r_mem, is⟩
    · exact ⟨alias, List.mem_cons_self, spec.2.1, Setoid.trans spec.2.2 (Setoid.symm same)⟩
    · exact ⟨r, List.mem_cons_of_mem _ r_mem, is⟩
  have all : ∀ i, ∃ y, reach answer QNAME i = some y ∧ ∃ r ∈ alias ::
      (cnames (search zones QTYPE QCLASS n target).Answer).takeWhile (fun rr => ¬ rr.NAME ≈ QNAME),
      r.TYPE = .CNAME ∧ r.NAME ≈ y := by
    intro i
    induction i with
    | zero => exact ⟨QNAME, rfl, alias, List.mem_cons_self, spec.2.1, spec.2.2⟩
    | succ i ih =>
      obtain ⟨y, at_y, r, r_mem, r_type, r_at⟩ := ih
      rw [reach, at_y, Option.bind_some]
      rcases List.mem_cons.1 r_mem with r_eq | r_tail
      · rw [r_eq] at r_at
        exact ⟨target, next_of_mem once (sub _ List.mem_cons_self) r_at is_target,
          here (loop_head spec.1 n target _ again)⟩
      · obtain ⟨u, cname⟩ := Option.isSome_iff_exists.1 (by rw [cname?_isSome, r_type]; rfl : (CNAME? r).isSome)
        exact ⟨u, next_of_mem once (sub _ r_mem) r_at cname,
          here (loop_closed spec.1 n target _ again r r_tail u cname)⟩
  obtain ⟨y, at_y, r, r_mem, is⟩ := all i
  exact ⟨y, at_y, r, sub r r_mem, is⟩

end

/-- A search that finds no data ends in a negative answer, unless it was cut off in a chain of aliases. -/
private theorem search_noData {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS}
    (wf : ∀ zone ∈ zones, Zone.WellFormed zone) {answer : List RR} (once : Once answer)
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name : Name} {zone : Zone} (nearest : nearestZone zones QCLASS name = some zone) :
    ∀ (n QNAME), (∀ rr ∈ cnames (search zones QTYPE QCLASS n QNAME).Answer, rr ∈ answer) →
      IsQNAME answer QNAME name →
      (¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = QTYPE ∧ rr.CLASS = QCLASS) →
      ((∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .SOA) ∨
        ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .NS) →
      (search zones QTYPE QCLASS n QNAME).tooLong = false →
      (search zones QTYPE QCLASS n QNAME).Authority = negativeAuthority zone ∨
        ∀ i ≤ n, ∃ x, reach answer QNAME i = some x ∧ Continues answer x := by
  intro n
  have ends {n QNAME} (chain : IsQNAME answer QNAME name)
      (empty : ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = QTYPE ∧ rr.CLASS = QCLASS)
      (form : (∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .SOA) ∨
        ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Authority, rr.TYPE = .NS)
      (short : (search zones QTYPE QCLASS n QNAME).tooLong = false)
      (none : alias? zones QTYPE QCLASS QNAME = none) :
      (search zones QTYPE QCLASS n QNAME).Authority = negativeAuthority zone := by
    obtain rfl := end_of_no_alias followed chain none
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
    | nameError other h _ _ _ _ _ authority => rw [nearest] at h; cases h; exact authority
    | data other data h _ node _ answer_eq authority =>
      rw [nearest] at h
      cases h
      have : (search zones QTYPE QCLASS n QNAME).Answer = [] := by
        refine List.eq_nil_iff_forall_not_mem.2 fun rr mem => empty ⟨rr, mem, ?_⟩
        rw [answer_eq, List.mem_filter] at mem
        have held := mem_of_nearestZone nearest
        exact ⟨by simpa using mem.2, (class_of_nodeData node (wf _ held.1).CLASS rr mem.1).trans held.2⟩
      simpa [this] using authority
    | tooLong _ _ _ _ _ _ _ _ _ long => rw [long] at short; cases short
    | synthesized other dname target is_cname h _ redirection _ answer_eq =>
      exfalso
      have held := mem_of_nearestZone h
      refine empty ⟨Rfc6672.synthesize dname QNAME target, by simp [answer_eq], is_cname.symm, ?_⟩
      exact ((wf _ held.1).CLASS dname (redirection_eq_some redirection).1).trans held.2
    | last _ h | alias _ _ _ h | loop _ _ _ h => simp [none] at h
  induction n with
  | zero =>
    intro QNAME sub chain empty form short
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain empty form short h)
    | some alias =>
      refine .inr fun i le => ?_
      obtain rfl : i = 0 := by omega
      exact ⟨QNAME, rfl, alias, sub _ (alias_mem h), (alias?_spec h).2.1, (alias?_spec h).2.2⟩
  | succ n ih =>
    intro QNAME sub chain empty form short
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain empty form short h)
    | some alias =>
      have spec := alias?_spec h
      have here : Continues answer QNAME := ⟨alias, sub _ (alias_mem h), spec.2.1, spec.2.2⟩
      cases round zones QTYPE QCLASS (n + 1) QNAME with
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
        rw [h] at none
        cases none
      | synthesized _ _ _ is_cname => exact absurd is_cname spec.1
      | last _ _ eq => cases eq
      | loop other target m found is_target eq again answer_eq =>
        cases eq
        rw [h] at found
        cases found
        exact .inr fun i _ => loop_reach once h is_target again (fun rr mem => sub rr (by rw [answer_eq]; exact mem)) i
      | alias other target m found is_target eq answer_eq keeps authority _ long =>
        cases eq
        rw [h] at found
        cases found
        rw [answer_eq] at sub
        rw [authority] at form ⊢
        rw [long] at short
        have step : next answer QNAME = some target :=
          next_of_mem once (sub _ List.mem_cons_self) spec.2.2 is_target
        have rest := chain_step once (sub _ List.mem_cons_self) spec.2.2 is_target chain
        refine (ih target (fun rr mem => sub rr (List.mem_cons_of_mem _ mem)) rest
          (fun ⟨rr, mem, is⟩ => empty ⟨rr, keeps rr mem is.1, is⟩) form short).imp id fun all i le => ?_
        cases i with
        | zero => exact ⟨QNAME, rfl, here⟩
        | succ i => rw [reach_succ step]; exact all i (by omega)

/--
A search that ends in a name error ends at the QNAME of RFC 2308, the name at the end of the CNAME records, with
the SOA record of the zone that is the nearest ancestor to it.
-/
private theorem search_nameError {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS} {answer : List RR}
    (once : Once answer)
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name : Name} :
    ∀ (n QNAME), (∀ rr ∈ cnames (search zones QTYPE QCLASS n QNAME).Answer, rr ∈ answer) →
      IsQNAME answer QNAME name → (search zones QTYPE QCLASS n QNAME).nameError = true →
      ∃ zone, nearestZone zones QCLASS name = some zone ∧
        (search zones QTYPE QCLASS n QNAME).Authority = negativeAuthority zone := by
  intro n
  induction n with
  | zero =>
    intro QNAME sub chain error
    cases round zones QTYPE QCLASS 0 QNAME with
    | outside _ _ found => simp [found] at error
    | nameError zone nearest none _ _ _ _ authority =>
      obtain rfl := end_of_no_alias followed chain none
      exact ⟨zone, nearest, authority⟩
    | referral _ _ _ _ _ _ _ no | data _ _ _ _ _ _ _ _ no | tooLong _ _ _ _ _ _ _ _ no
        | synthesized _ _ _ _ _ _ _ _ _ no | last _ _ _ _ no =>
      rw [no] at error
      cases error
    | alias _ _ _ _ _ eq => cases eq
    | loop _ _ _ _ _ eq => cases eq
  | succ n ih =>
    intro QNAME sub chain error
    cases round zones QTYPE QCLASS (n + 1) QNAME with
    | outside _ _ found => simp [found] at error
    | nameError zone nearest none _ _ _ _ authority =>
      obtain rfl := end_of_no_alias followed chain none
      exact ⟨zone, nearest, authority⟩
    | referral _ _ _ _ _ _ _ no | data _ _ _ _ _ _ _ _ no | tooLong _ _ _ _ _ _ _ _ no
        | synthesized _ _ _ _ _ _ _ _ _ no | last _ _ _ _ no | loop _ _ _ _ _ _ _ _ _ no =>
      rw [no] at error
      cases error
    | alias alias target m found is_target eq answer_eq _ authority error_eq =>
      cases eq
      rw [answer_eq] at sub
      rw [error_eq] at error
      rw [authority]
      exact ih target (fun rr mem => sub rr (List.mem_cons_of_mem _ mem))
        (chain_step once (sub _ List.mem_cons_self) (alias?_spec found).2.2 is_target chain) error

section
variable {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS} {QNAME : Name}

/-- Where the search follows no alias, a name error does not depend on the number of aliases that it may follow. -/
private theorem nameError_of_no_alias (no_alias : alias? zones QTYPE QCLASS QNAME = none) (n : Nat) :
    (search zones QTYPE QCLASS n QNAME).nameError = true ↔
      ∃ zone, nearestZone zones QCLASS QNAME = some zone ∧ cut? zone QNAME = none ∧
        redirection zone QNAME = none ∧ nodeData zone QNAME = none := by
  cases round zones QTYPE QCLASS n QNAME with
  | outside nearest _ found => simp [found, nearest]
  | referral zone cut nearest is_cut _ _ _ no => simp [no, nearest, is_cut]
  | nameError zone nearest _ no_cut redirection no_data _ _ error =>
    simp [error, nearest, no_cut, redirection, no_data]
  | data zone data nearest redirection node _ _ _ no => simp [no, nearest, node]
  | tooLong zone dname nearest _ redirection _ _ _ no => simp [no, nearest, redirection]
  | synthesized zone dname target _ nearest _ redirection _ _ no => simp [no, nearest, redirection]
  | last _ h | alias _ _ _ h | loop _ _ _ h => simp [no_alias] at h

/-- Nor does it depend on that number whether the name would become too long. -/
private theorem tooLong_of_no_alias (no_alias : alias? zones QTYPE QCLASS QNAME = none) (n : Nat) :
    (search zones QTYPE QCLASS n QNAME).tooLong = true ↔
      ∃ zone dname, nearestZone zones QCLASS QNAME = some zone ∧ cut? zone QNAME = none ∧
        redirection zone QNAME = some dname ∧ Rfc6672.redirected QNAME dname = none := by
  cases round zones QTYPE QCLASS n QNAME with
  | outside nearest _ found => simp [found, nearest]
  | referral zone cut nearest is_cut _ _ _ _ no => simp [no, nearest, is_cut]
  | nameError zone nearest _ _ redirection _ _ _ _ no => simp [no, nearest, redirection]
  | data zone data nearest redirection _ _ _ _ _ no => simp [no, nearest, redirection]
  | tooLong zone dname nearest no_cut redirection redirected _ _ _ long =>
    simp [long, nearest, no_cut, redirection, redirected]
  | synthesized zone dname target _ nearest _ redirection redirected _ _ no =>
    simp [no, nearest, redirection, redirected]
  | last _ h | alias _ _ _ h | loop _ _ _ h => simp [no_alias] at h

end

/--
The search sets a name error, or finds that a name would become too long, exactly when a search from the QNAME of
RFC 2308, the name at the end of the CNAME records, does, unless it was cut off in a chain of aliases.
-/
private theorem search_error {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS} {answer : List RR}
    (once : Once answer)
    (followed : ∀ rr ∈ answer, rr.TYPE = .CNAME → ∃ name, alias? zones QTYPE QCLASS name = some rr)
    {name : Name} (k : Nat) :
    ∀ (n QNAME), (∀ rr ∈ cnames (search zones QTYPE QCLASS n QNAME).Answer, rr ∈ answer) →
      IsQNAME answer QNAME name →
      ((search zones QTYPE QCLASS n QNAME).nameError = (search zones QTYPE QCLASS k name).nameError ∧
        (search zones QTYPE QCLASS n QNAME).tooLong = (search zones QTYPE QCLASS k name).tooLong) ∨
        ∀ i ≤ n, ∃ x, reach answer QNAME i = some x ∧ Continues answer x := by
  intro n
  have ends {n QNAME} (chain : IsQNAME answer QNAME name) (none : alias? zones QTYPE QCLASS QNAME = none) :
      (search zones QTYPE QCLASS n QNAME).nameError = (search zones QTYPE QCLASS k name).nameError ∧
        (search zones QTYPE QCLASS n QNAME).tooLong = (search zones QTYPE QCLASS k name).tooLong := by
    obtain rfl := end_of_no_alias followed chain none
    exact ⟨Bool.eq_iff_iff.2 ((nameError_of_no_alias none n).trans (nameError_of_no_alias none k).symm),
      Bool.eq_iff_iff.2 ((tooLong_of_no_alias none n).trans (tooLong_of_no_alias none k).symm)⟩
  induction n with
  | zero =>
    intro QNAME sub chain
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain h)
    | some alias =>
      refine .inr fun i le => ?_
      obtain rfl : i = 0 := by omega
      exact ⟨QNAME, rfl, alias, sub _ (alias_mem h), (alias?_spec h).2.1, (alias?_spec h).2.2⟩
  | succ n ih =>
    intro QNAME sub chain
    cases h : alias? zones QTYPE QCLASS QNAME with
    | none => exact .inl (ends chain h)
    | some alias =>
      have spec := alias?_spec h
      have here : Continues answer QNAME := ⟨alias, sub _ (alias_mem h), spec.2.1, spec.2.2⟩
      cases round zones QTYPE QCLASS (n + 1) QNAME with
      | outside _ none | referral _ _ _ _ none | nameError _ _ none | data _ _ _ _ _ none | tooLong _ _ _ _ _ _ none =>
        rw [h] at none
        cases none
      | synthesized _ _ _ is_cname => exact absurd is_cname spec.1
      | last _ _ eq => cases eq
      | loop other target m found is_target eq again answer_eq =>
        cases eq
        rw [h] at found
        cases found
        exact .inr fun i _ => loop_reach once h is_target again (fun rr mem => sub rr (by rw [answer_eq]; exact mem)) i
      | alias other target m found is_target eq answer_eq _ _ error_eq long =>
        cases eq
        rw [h] at found
        cases found
        rw [answer_eq] at sub
        rw [error_eq, long]
        have step : next answer QNAME = some target :=
          next_of_mem once (sub _ List.mem_cons_self) spec.2.2 is_target
        have rest := chain_step once (sub _ List.mem_cons_self) spec.2.2 is_target chain
        refine (ih target (fun rr mem => sub rr (List.mem_cons_of_mem _ mem)) rest).imp id fun all i le => ?_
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
private theorem followed_of_algorithm {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone)
    {QTYPE : TYPE} {QCLASS : CLASS} (n : Nat) (QNAME : Name)
    (empty : QTYPE = .CNAME → ¬ ∃ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = QTYPE ∧ rr.CLASS = QCLASS) :
    ∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = .CNAME →
      ∃ name, alias? zones QTYPE QCLASS name = some rr := by
  by_cases type : QTYPE = .CNAME
  · intro rr mem is_cname
    exfalso
    have no_alias : alias? zones QTYPE QCLASS QNAME = none := by simp [alias?, type]
    cases round zones QTYPE QCLASS n QNAME with
    | outside _ _ found => simp [found] at mem
    | referral _ _ _ _ _ _ answer => simp [answer] at mem
    | nameError _ _ _ _ _ _ answer => simp [answer] at mem
    | data other data h _ node _ answer =>
      refine empty type ⟨rr, mem, is_cname.trans type.symm, ?_⟩
      rw [answer, List.mem_filter] at mem
      have held := mem_of_nearestZone h
      exact (class_of_nodeData node (wf _ held.1).CLASS rr mem.1).trans held.2
    | tooLong _ _ _ _ redirection _ _ answer =>
      rw [answer, List.mem_singleton] at mem
      rw [mem, (redirection_eq_some redirection).2.1] at is_cname
      cases is_cname
    | synthesized other dname target _ h _ redirection _ answer =>
      have held := mem_of_nearestZone h
      refine empty type ⟨Rfc6672.synthesize dname QNAME target, by simp [answer], type.symm, ?_⟩
      exact ((wf _ held.1).CLASS dname (redirection_eq_some redirection).1).trans held.2
    | last _ h | alias _ _ _ h | loop _ _ _ h => simp [no_alias] at h
  · exact fun rr mem is_cname => answer_alias type n QNAME rr (mem_cnames.2 ⟨mem, is_cname⟩)

/-- A search for the type CNAME follows no alias, so a name error is for its own name and has an empty answer. -/
private theorem search_nameError_cname {zones : List Zone} {QCLASS : CLASS} {n : Nat} {QNAME : Name}
    (error : (search zones .CNAME QCLASS n QNAME).nameError = true) :
    (search zones .CNAME QCLASS n QNAME).Answer = [] := by
  have no_alias : alias? zones .CNAME QCLASS QNAME = none := by simp [alias?]
  cases round zones .CNAME QCLASS n QNAME with
  | outside _ _ found => simp [found] at error
  | nameError _ _ _ _ _ _ answer => exact answer
  | referral _ _ _ _ _ _ _ no | data _ _ _ _ _ _ _ _ no | tooLong _ _ _ _ _ _ _ _ no
      | synthesized _ _ _ _ _ _ _ _ _ no =>
    simp [no] at error
  | last _ h | alias _ _ _ h | loop _ _ _ h => simp [no_alias] at h

/-! ## The response of the name server -/

private theorem rcode_eq (zones : List Zone) (query : Message) :
    (algorithm zones query).Header.RCODE =
      if query.Header.OPCODE ≠ .QUERY then .NotImplemented
      else if (search zones query.Question.QTYPE query.Question.QCLASS
          (aliasLimit zones) query.Question.QNAME).nameError
        then .NameError
      else if (search zones query.Question.QTYPE query.Question.QCLASS
          (aliasLimit zones) query.Question.QNAME).tooLong
        then .YXDomain else .NoError := by
  unfold algorithm
  split <;> rfl

private theorem answer_eq {zones : List Zone} {query : Message} (opcode : query.Header.OPCODE = .QUERY) :
    (algorithm zones query).Answer =
      (search zones query.Question.QTYPE query.Question.QCLASS (aliasLimit zones) query.Question.QNAME).Answer := by
  unfold algorithm
  simp [opcode]

private theorem question_eq (zones : List Zone) (query : Message) :
    (algorithm zones query).Question = query.Question := by
  unfold algorithm
  split <;> rfl

private theorem isNameError_iff (zones : List Zone) (query : Message) :
    IsNameError (algorithm zones query) ↔ (algorithm zones query).Header.RCODE = .NameError := by
  have qr : (algorithm zones query).Header.QR = true := by
    unfold algorithm
    split <;> rfl
  simp [IsNameError, qr]

/--
The RCODE of the response is that of the response for the name at the end of the CNAME records, if the chain is no
longer than the number of aliases that the name server follows.
-/
private theorem rcode_of_bound {zones : List Zone} (query : Message) (type : query.Question.QTYPE ≠ .CNAME)
    {name : Name} (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (bound : query.Header.OPCODE = .QUERY → ∀ m, ¬ Continues (algorithm zones query).Answer name →
      reach (algorithm zones query).Answer query.Question.QNAME m = some name →
      (∀ i < m, ∃ x, reach (algorithm zones query).Answer query.Question.QNAME i = some x ∧
        Continues (algorithm zones query).Answer x) → m ≤ aliasLimit zones) :
    (algorithm zones query).Header.RCODE =
      (algorithm zones { query with Question := { query.Question with QNAME := name } }).Header.RCODE := by
  rw [rcode_eq, rcode_eq]
  by_cases opcode : query.Header.OPCODE = .QUERY
  · replace bound := bound opcode
    rw [answer_eq opcode] at chain bound
    have once := once_of_pairwise
      (search_aliasOnce zones type query.Question.QCLASS (aliasLimit zones) query.Question.QNAME)
    have followed : ∀ rr ∈ (search zones query.Question.QTYPE query.Question.QCLASS (aliasLimit zones)
        query.Question.QNAME).Answer, rr.TYPE = .CNAME →
        ∃ name, alias? zones query.Question.QTYPE query.Question.QCLASS name = some rr :=
      fun rr mem is_cname => answer_alias type _ _ rr (mem_cnames.2 ⟨mem, is_cname⟩)
    rcases search_error once followed (aliasLimit zones) _ _ (fun rr mem => (mem_cnames.1 mem).1) chain with
      same | cut_off
    · simp [opcode, same.1, same.2]
    · obtain ⟨none, m, reached, before⟩ := reach_of_isQNAME once chain
      obtain ⟨x, at_x, continues⟩ := cut_off m (bound m none reached before)
      rw [reached] at at_x
      cases at_x
      exact absurd continues none
  · simp [opcode]

/--
2.1: the RCODE of the response of the name server is that of its response to the same question for the QNAME of
the text: the name at the end of the CNAME records in the answer (RFC 6604, 3, requires this). So one is a name
error exactly when the other is, and one says that a name would become too long (YXDOMAIN, of RFC 6672, 3.2) exactly
when the other does. A query for the type CNAME follows no CNAME record, so it is left out. A loop of CNAME records
has no QNAME at its end, so `chain` leaves it out.

`fits` says that the answer has no more CNAME records than the name server follows for one query. The name server
stops at that number, and an answer that it cuts there has one more, so `fits` says that the answer was not cut.
With DNAME records (RFC 6672) a chain without a loop can be longer than any number that the records give, and for
an answer that is cut the statement is false: the response has the RCODE 0 and the QNAME may not exist.
-/
theorem rcode_QNAME_of_fits {zones : List Zone} (query : Message) (type : query.Question.QTYPE ≠ .CNAME)
    {name : Name} (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (fits : (algorithm zones query).Answer.countP (·.TYPE = .CNAME) ≤ aliasLimit zones) :
    (algorithm zones query).Header.RCODE =
      (algorithm zones { query with Question := { query.Question with QNAME := name } }).Header.RCODE :=
  rcode_of_bound query type chain fun _ _ none reached before =>
    Nat.le_trans (length_le_answer none reached before) fits

/--
2.1: the same, for a name server that holds no DNAME record (`plain`). Then the name server cuts no chain that
ends, and the condition on the number of CNAME records in the answer is not needed.
-/
theorem rcode_QNAME {zones : List Zone} (plain : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME)
    (query : Message) (type : query.Question.QTYPE ≠ .CNAME)
    {name : Name} (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name) :
    (algorithm zones query).Header.RCODE =
      (algorithm zones { query with Question := { query.Question with QNAME := name } }).Header.RCODE := by
  haveI : NoDNAME zones := ⟨plain⟩
  refine rcode_of_bound query type chain fun opcode m none reached before => ?_
  rw [answer_eq opcode] at none reached before
  exact length_le_held (fun rr mem is_cname => answer_alias type _ _ rr (mem_cnames.2 ⟨mem, is_cname⟩))
    none reached before

/--
2.1: the response of the name server is a name error exactly when its response to the same question for the QNAME
of the text is one: the name at the end of the CNAME records in the answer, which the example of the text shows
with the RCODE NXDOMAIN (RFC 6604, 3, requires this). A query for the type CNAME follows no CNAME record, so it is
left out. A loop of CNAME records has no QNAME at its end, so `chain` leaves it out. `fits` says that the answer
was not cut at the number of aliases that the name server follows, as for `rcode_QNAME_of_fits`.
-/
theorem nameError_iff_QNAME_of_fits {zones : List Zone} (query : Message) (type : query.Question.QTYPE ≠ .CNAME)
    {name : Name} (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (fits : (algorithm zones query).Answer.countP (·.TYPE = .CNAME) ≤ aliasLimit zones) :
    IsNameError (algorithm zones query) ↔
      IsNameError (algorithm zones { query with Question := { query.Question with QNAME := name } }) := by
  rw [isNameError_iff, isNameError_iff, rcode_QNAME_of_fits query type chain fits]

/--
2.1: the same, for a name server that holds no DNAME record (`plain`), without the condition on the number of
CNAME records in the answer.
-/
theorem nameError_iff_QNAME {zones : List Zone} (plain : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME)
    (query : Message) (type : query.Question.QTYPE ≠ .CNAME)
    {name : Name} (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name) :
    IsNameError (algorithm zones query) ↔
      IsNameError (algorithm zones { query with Question := { query.Question with QNAME := name } }) := by
  rw [isNameError_iff, isNameError_iff, rcode_QNAME plain query type chain]

/-- The answer of the name server has no two CNAME records at one name, if they are those that it followed. -/
private theorem once_of_followed {zones : List Zone} {QTYPE : TYPE} {QCLASS : CLASS} {n : Nat} {QNAME : Name}
    (followed : ∀ rr ∈ (search zones QTYPE QCLASS n QNAME).Answer, rr.TYPE = .CNAME →
      ∃ name, alias? zones QTYPE QCLASS name = some rr) : Once (search zones QTYPE QCLASS n QNAME).Answer := by
  by_cases type : QTYPE = .CNAME
  · intro a a_mem _ _ a_type _ _
    obtain ⟨_, found⟩ := followed a a_mem a_type
    exact absurd type (alias?_spec found).1
  · exact once_of_pairwise (search_aliasOnce zones type QCLASS n QNAME)

/--
3: a name error from the name server carries the SOA record of the zone in which the name does not exist. The name
is the QNAME of the text: the one in the question or, if the answer has CNAME records, the name at their end
(2.1, and RFC 6604, 3). The CNAME records may be synthesized from DNAME records (RFC 6672, 3.1).
-/
theorem nameError_carriesSOA {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone) (query : Message)
    {name : Name} (negative : Denies (algorithm zones query) name) :
    CarriesSOA zones (algorithm zones query) name := by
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
    obtain ⟨zone, nearest, authority⟩ := search_nameError (once_of_followed followed) followed _ _
      (fun rr mem => (mem_cnames.1 mem).1) chain error
    exact carriesSOA wf nearest authority
  · split at code <;> cases code

/--
A NODATA response carries the SOA record of the zone, if the chain of CNAME records is no longer than the number of
aliases that the name server follows.
-/
private theorem noData_of_bound {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone) (query : Message)
    (negative : IsNoData (algorithm zones query)) {name : Name}
    (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (held : ∃ zone ∈ zones, zone.CLASS = query.Question.QCLASS ∧ IsSubdomain name zone.origin)
    (bound : query.Header.OPCODE = .QUERY → ∀ m, ¬ Continues (algorithm zones query).Answer name →
      reach (algorithm zones query).Answer query.Question.QNAME m = some name →
      (∀ i < m, ∃ x, reach (algorithm zones query).Answer query.Question.QNAME i = some x ∧
        Continues (algorithm zones query).Answer x) → m ≤ aliasLimit zones) :
    CarriesSOA zones (algorithm zones query) name := by
  obtain ⟨zone, nearest⟩ := nearestZone_of_held held
  obtain ⟨⟨_, code, empty⟩, form⟩ := negative
  unfold InAuthority at form
  have is_query : query.Header.OPCODE = .QUERY := by
    refine Decidable.byContradiction fun other => ?_
    rw [rcode_eq] at code
    simp [other] at code
  replace bound := bound is_query
  rw [answer_eq is_query] at bound
  have short : (search zones query.Question.QTYPE query.Question.QCLASS (aliasLimit zones)
      query.Question.QNAME).tooLong = false := by
    rw [rcode_eq] at code
    simp only [is_query, ne_eq, not_true_eq_false, ↓reduceIte] at code
    split at code
    · cases code
    · split at code
      · cases code
      · rename_i long
        simpa using long
  unfold algorithm at empty form chain ⊢
  simp only [is_query, ne_eq, not_true_eq_false, ↓reduceIte] at empty form chain ⊢
  refine carriesSOA wf nearest ?_
  simp only
  have followed := followed_of_algorithm wf (aliasLimit zones)
    query.Question.QNAME (QTYPE := query.Question.QTYPE) (QCLASS := query.Question.QCLASS) (fun _ => empty)
  have once := once_of_followed followed
  rcases search_noData wf once followed nearest _ _ (fun rr mem => (mem_cnames.1 mem).1) chain empty form short
    with done | cut_off
  · exact done
  · obtain ⟨none, m, reached, before⟩ := reach_of_isQNAME once chain
    obtain ⟨x, at_x, continues⟩ := cut_off m (bound m none reached before)
    rw [reached] at at_x
    cases at_x
    exact absurd continues none

/--
3: a response of the name server which indicates that no data of the type exists (NODATA) carries the SOA record of the
zone, if the name server holds a zone at or above `name`, the QNAME at the end of the CNAME records in the answer.

Without that condition, the CNAME records lead out of every zone that the name server holds. It is not an authority
for the name there, so the text requires nothing, and the response has no SOA record. A loop of CNAME records has no
QNAME at its end, so `chain` leaves it out. `fits` says that the answer was not cut at the number of aliases that
the name server follows, as for `rcode_QNAME_of_fits`: an answer that is cut has the form of a NODATA response
without an SOA record.
-/
theorem noData_carriesSOA_of_fits {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone) (query : Message)
    (negative : IsNoData (algorithm zones query)) {name : Name}
    (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (held : ∃ zone ∈ zones, zone.CLASS = query.Question.QCLASS ∧ IsSubdomain name zone.origin)
    (fits : (algorithm zones query).Answer.countP (·.TYPE = .CNAME) ≤ aliasLimit zones) :
    CarriesSOA zones (algorithm zones query) name :=
  noData_of_bound wf query negative chain held fun _ _ none reached before =>
    Nat.le_trans (length_le_answer none reached before) fits

/--
3: the same, for a name server that holds no DNAME record (`plain`), without the condition on the number of CNAME
records in the answer.
-/
theorem noData_carriesSOA {zones : List Zone} (wf : ∀ zone ∈ zones, Zone.WellFormed zone)
    (plain : ∀ zone ∈ zones, ∀ rr ∈ zone.RRs, rr.TYPE ≠ .DNAME) (query : Message)
    (negative : IsNoData (algorithm zones query)) {name : Name}
    (chain : IsQNAME (algorithm zones query).Answer query.Question.QNAME name)
    (held : ∃ zone ∈ zones, zone.CLASS = query.Question.QCLASS ∧ IsSubdomain name zone.origin) :
    CarriesSOA zones (algorithm zones query) name := by
  haveI : NoDNAME zones := ⟨plain⟩
  have empty := negative.1.2.2
  refine noData_of_bound wf query negative chain held fun opcode m none reached before => ?_
  rw [answer_eq opcode] at none reached before empty
  rw [question_eq] at empty
  exact length_le_held (followed_of_algorithm wf (aliasLimit zones) query.Question.QNAME (fun _ => empty))
    none reached before

end DNS.RFC.Rfc2308
