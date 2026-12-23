import DNS.Lookup.Servers
import DNS.Lookup.Untainted

/-!
# A lookup does not fail, for the proof of the lookup theorem

This file is ours. It shows that a request of the resolver's algorithm (RFC 1034, 5.3.3) does not fail when the
limit on its work is large enough, whatever the resolver chooses, if the zones are well formed and the name
servers serve them. The limit that is enough is built level by level (`Network.ReachableAt`): a request for the
addresses of a name server whose way is within a level needs what the lower levels need, and the work of its own,
which a measure on the alias chain, the match count and SLIST bounds. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592
open Rfc1034.NameServer Rfc1034.Resolver

/-! ## The weight of SLIST -/

/--
The steps that the entries of SLIST can take: one for an address, and for a name server without a known address
one more than the addresses that two requests can return.
-/
def weight (bound : Nat) : List SLIST.Entry → Nat
  | [] => 0
  | .address _ :: rest => 1 + weight bound rest
  | .server _ :: rest => 2 * bound + 1 + weight bound rest

theorem weight_append (bound : Nat) (a b : List SLIST.Entry) :
    weight bound (a ++ b) = weight bound a + weight bound b := by
  induction a with
  | nil => simp [weight]
  | cons entry rest ih => cases entry <;> simp only [List.cons_append, weight, ih] <;> omega

theorem weight_addresses (bound : Nat) (l : List Address) : weight bound (l.map .address) = l.length := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, weight, ih, List.length_cons]
    omega

theorem weight_le (bound : Nat) (l : List SLIST.Entry) : weight bound l ≤ (2 * bound + 1) * l.length := by
  induction l with
  | nil => simp [weight]
  | cons entry rest ih => cases entry <;> simp only [weight, List.length_cons, Nat.mul_succ] <;> omega

theorem weight_erase {bound : Nat} {l : List SLIST.Entry} {index : Nat} {entry : SLIST.Entry}
    (h : l[index]? = some entry) : weight bound (l.eraseIdx index) + weight bound [entry] = weight bound l := by
  induction l generalizing index with
  | nil => simp at h
  | cons first rest ih =>
    cases index with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      rw [List.eraseIdx_cons_zero]
      cases first <;> simp only [weight] <;> omega
    | succ index =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      rw [List.eraseIdx_cons_succ]
      cases first <;> simp only [weight] at this ⊢ <;> omega

theorem mem_eraseIdx_of_ne {α : Type} {l : List α} {index : Nat} {entry x : α} (at_index : l[index]? = some entry)
    (mem : x ∈ l) (ne : x ≠ entry) : x ∈ l.eraseIdx index := by
  obtain ⟨i, h⟩ := List.getElem?_of_mem mem
  refine List.mem_eraseIdx_iff_getElem?.2 ⟨i, fun eq => ne ?_, h⟩
  subst eq
  rw [h] at at_index
  exact Option.some.inj at_index

/-! ## The measure -/

/-- No name that a request can be for has more labels than this. -/
def Database.depth (db : Database) (top : Name) : Nat := ((db.spellings top).map (·.labels.length)).sum

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y rest ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | mem
    · omega
    · have := ih mem
      omega

theorem Database.length_le_depth {db : Database} {top SNAME : Name} (h : SNAME ∈ db.spellings top) :
    SNAME.labels.length ≤ db.depth top :=
  le_sum_of_mem (List.mem_map.2 ⟨SNAME, h, rfl⟩)

/-- How many more labels the name has than the zone of SLIST. Step 4b lowers it. -/
def slack (SNAME : Name) (count : Int) : Nat := ((SNAME.labels.length : Int) - count).toNat

/-- No SLIST that step 2 gives weighs more than this. -/
def Network.weightBound (net : Network) (db : Database) (top : Name) : Nat :=
  (2 * db.resultBound top + 1) * net.listBound db top

/-- The steps that a request can take between two delegations, and one. -/
def Network.perCount (net : Network) (db : Database) (top : Name) : Nat := net.weightBound db top + 1

/-- The steps that a request can take between two aliases. -/
def Network.perAlias (net : Network) (db : Database) (top : Name) : Nat :=
  (db.depth top + 1) * net.perCount db top + net.weightBound db top + 2

theorem bestServers_weight {db : Database} {top : Name} {cache : CACHE} (inv : Inv db top cache) (net : Network)
    (SNAME : Name) :
    weight (db.resultBound top) (bestServers net.SBELT cache SNAME).entries ≤ net.weightBound db top :=
  Nat.le_trans (weight_le _ _) (Nat.mul_le_mul_left _ (bestServers_length inv net SNAME))

/-- A name server that works sends a response. -/
theorem send_works {net : Network} {a : Address} {zone : Zone} (works : net.Works a zone) (query : Message) :
    ∃ response, net.send a query = some response := by
  obtain ⟨⟨zones, server, -⟩, fault⟩ := works
  exact ⟨NameServer.algorithm zones query, by simp [Network.send, server, fault query]⟩

/-! ## The addresses that gave no response -/

/-- No address that the resolver remembers as giving no response works for a zone. -/
def Quiet (net : Network) (silent : List (Address × Name × TYPE)) : Prop :=
  ∀ entry ∈ silent, ∀ zone, ¬ net.Works entry.1 zone

/-- The response of a name server matches the query. -/
theorem algorithm_matches (zones : List Zone) (query : Message) :
    ¬ ((NameServer.algorithm zones query).Header.ID ≠ query.Header.ID ∨
      (NameServer.algorithm zones query).Header.QR = false ∨
      (NameServer.algorithm zones query).Question ≠ query.Question) := by
  unfold NameServer.algorithm
  dsimp only
  split <;> simp

/-- An address that gave no response that matches a query does not work for a zone. -/
theorem not_works_of_unanswered {net : Network} {a : Address} {query : Message}
    (h : (net.send a query).filter (fun response =>
      ¬ (response.Header.ID ≠ query.Header.ID ∨ response.Header.QR = false ∨
        response.Question ≠ query.Question)) = none) (zone : Zone) : ¬ net.Works a zone := by
  intro works
  obtain ⟨⟨zones, server, -⟩, fault⟩ := works
  have sent : net.send a query = some (NameServer.algorithm zones query) := by
    simp [Network.send, server, fault query]
  rw [sent] at h
  simp only [Option.filter, algorithm_matches zones query, not_false_eq_true, decide_true, ↓reduceIte] at h
  cases h

/-- A request keeps `Quiet`. -/
theorem request_quiet (net : Network) (ids : IDs) (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state, Quiet net state.silent →
      Quiet net (request net.SBELT net.send ids choice counter SNAME STYPE state).2.silent) ∧
    (∀ SNAME STYPE SLIST state, Quiet net state.silent →
      Quiet net (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state).2.silent) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state quiet
      rw [request.eq_1]
      exact quiet
    · intro SNAME STYPE SLIST state quiet
      rw [ask.eq_1]
      exact quiet
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state quiet
      rw [request.eq_2]
      dsimp only
      split
      · exact quiet
      · split
        · exact ih_request _ _ _ quiet
        · exact ih_ask _ _ _ _ quiet
    · intro SNAME STYPE SLIST state quiet
      rw [ask.eq_2]
      dsimp only
      split
      · exact quiet
      · next host _ =>
        split
        · exact ih_ask _ _ _ _ quiet
        have h1 := ih_request host .A { state with choices := state.choices + 1, ranOut := false } quiet
        have h2 := ih_request host .AAAA _ h1
        split <;> exact ih_ask _ _ _ _ h2
      · next address _ =>
        split
        · next silent =>
          refine ih_ask _ _ _ _ (List.forall_mem_cons.2 ⟨?_, quiet⟩)
          split at silent
          · next asked =>
            obtain ⟨entry, mem, same⟩ := List.any_eq_true.1 asked
            exact (of_decide_eq_true same).1 ▸ quiet entry mem
          · exact not_works_of_unanswered silent
        · next response sent =>
          generalize analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response = analysis
          cases analysis with
          | answer result answers => exact quiet
          | delegation rrs => exact ih_ask _ _ _ _ quiet
          | «alias» target answers => exact ih_request _ _ _ quiet
          | bizarre => exact ih_ask _ _ _ _ quiet

/-! ## A request does not fail -/

/-! ## The name servers whose addresses the resolver failed to find -/

/--
What the resolver remembers of failed requests for the addresses of name servers is honest, below a level: none of
those name servers has its way within a lower level `n`, if the cache has the invariant and no name with some
addresses and not all in it is within a level lower than `n`. A request for such a name server would not fail.
-/
def Honest (net : Network) (db : Database) (top : Name) (level : Nat) (state : State) : Prop :=
  ∀ host ∈ state.failed, ∀ n, n < level → db.IsServer host → net.WayWithin db n host → Inv db top state.CACHE →
    ¬ Cond net db n state.CACHE.answers

theorem Honest.mono {net : Network} {db : Database} {top : Name} {level lower : Nat} {state : State}
    (h : Honest net db top level state) (le : lower ≤ level) : Honest net db top lower state :=
  fun host mem n lt => h host mem n (Nat.lt_of_lt_of_le lt le)

theorem Honest.nil {net : Network} {db : Database} {top : Name} {level : Nat} {state : State}
    (h : state.failed = []) : Honest net db top level state :=
  fun host mem => by rw [h] at mem; cases mem

/--
A limit is enough at a level: with it, no request for the addresses of a name server whose way is within the
level fails, from a cache with the invariant in which no name with some addresses and not all is within a lower
level.
-/
def Sure (net : Network) (db : Database) (top : Name) (level enough : Nat) : Prop :=
  ∀ counter (ids : IDs) (choice : Choice) host STYPE (state : State), STYPE = .A ∨ STYPE = .AAAA → db.IsServer host →
    net.WayWithin db level host → Inv db top state.CACHE → Quiet net state.silent →
    Honest net db top level state → Cond net db level state.CACHE.answers →
    enough ≤ counter → (request net.SBELT net.send ids choice counter host STYPE state).1 ≠ .failure

/--
A name server for which the two requests for its addresses failed, with no counter run out, does not have its way
within a lower level: there the requests would not fail with a counter that is large enough, and without the mark
they do the same with every larger counter.
-/
theorem failed_entry {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (top : Name) {level before : Nat}
    (prev : ∀ k, k < level → Sure net db top k before) (ids : IDs) (choice : Choice) (counter : Nat) (host : Name)
    (state : State) (quiet : Quiet net state.silent) (honest : Honest net db top level state)
    (honest1 : Honest net db top level (request net.SBELT net.send ids choice counter host .A state).2)
    (unmarked : (request net.SBELT net.send ids choice counter host .AAAA
      (request net.SBELT net.send ids choice counter host .A state).2).2.ranOut = false)
    (failed : (request net.SBELT net.send ids choice counter host .A state).1 = .failure ∨
      (request net.SBELT net.send ids choice counter host .AAAA
        (request net.SBELT net.send ids choice counter host .A state).2).1 = .failure) :
    ∀ n, n < level → db.IsServer host → net.WayWithin db n host → Inv db top state.CACHE →
      ¬ Cond net db n state.CACHE.answers := by
  intro n lt server way inv cond
  have unmarkedA := unmarked_of_request net.SBELT net.send ids choice unmarked
  have eqA := untainted_request net.SBELT net.send ids choice unmarkedA before
  have eqB := untainted_request net.SBELT net.send ids choice unmarked before
  obtain ⟨least, way_least, minimal⟩ := exists_least (p := fun k => net.WayWithin db k host) way
  have least_le : least ≤ n := Nat.le_of_not_lt fun gt => minimal n gt way
  have plain := server.not_alias wf
  have liveA := prev n lt (counter + before) ids choice host .A state (.inl rfl) server way inv quiet
    (honest.mono (Nat.le_of_lt lt)) cond (Nat.le_add_left _ _)
  rw [eqA] at liveA
  have h1 := (request_keeps wf only top ids choice counter).1 host .A state (.inl rfl) (server.spelled top) inv
  have condB : Cond net db least
      (request net.SBELT net.send ids choice counter host .A state).2.CACHE.answers := by
    intro other half k k_lt
    rcases (h1.2.2 plain).1 other half with old | eq
    · exact cond other old k (by omega)
    · exact fun way_other => minimal k k_lt (way_other.congr eq)
  have liveB := prev least (by omega) (counter + before) ids choice host .AAAA _ (.inr rfl) server way_least h1.1
    ((request_quiet net ids choice counter).1 host .A state quiet) (honest1.mono (by omega)) condB
    (Nat.le_add_left _ _)
  rw [eqB] at liveB
  rcases failed with failed | failed
  · exact liveA failed
  · exact liveB failed

/-- A request keeps what it remembers of failed requests honest. -/
theorem request_honest {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (top : Name) {level before : Nat}
    (prev : ∀ k, k < level → Sure net db top k before) (ids : IDs) (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state, Quiet net state.silent → Honest net db top level state →
      Honest net db top level (request net.SBELT net.send ids choice counter SNAME STYPE state).2) ∧
    (∀ SNAME STYPE SLIST state, Quiet net state.silent → Honest net db top level state →
      Honest net db top level (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state).2) := by
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state _ honest
      rw [request.eq_1]
      exact honest
    · intro SNAME STYPE SLIST state _ honest
      rw [ask.eq_1]
      exact honest
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state quiet honest
      rw [request.eq_2]
      dsimp only
      split
      · exact honest
      · split
        · exact ih_request _ _ _ quiet honest
        · exact ih_ask _ _ _ _ quiet honest
    · intro SNAME STYPE SLIST state quiet honest
      rw [ask.eq_2]
      dsimp only
      split
      · exact honest
      · next host _ =>
        split
        · exact ih_ask _ _ _ _ quiet honest
        have q1 := (request_quiet net ids choice counter).1 host .A
          { state with choices := state.choices + 1, ranOut := false } quiet
        have q2 := (request_quiet net ids choice counter).1 host .AAAA _ q1
        have hon1 := ih_request host .A { state with choices := state.choices + 1, ranOut := false } quiet honest
        have hon2 := ih_request host .AAAA _ q1 hon1
        have entry := failed_entry wf only top prev ids choice counter host
          { state with choices := state.choices + 1, ranOut := false } quiet honest hon1
        generalize request net.SBELT net.send ids choice counter host .A _ = first at q1 q2 hon1 hon2 entry ⊢
        generalize request net.SBELT net.send ids choice counter host .AAAA first.2 = second at q2 hon2 entry ⊢
        obtain ⟨A, s1⟩ := first
        obtain ⟨AAAA, found⟩ := second
        dsimp only at q2 hon2 entry ⊢
        have fail_case : (A = .failure ∨ AAAA = .failure) →
            ∀ h ∈ (if found.ranOut then state.failed else host :: state.failed), ∀ n, n < level → db.IsServer h →
              net.WayWithin db n h → Inv db top state.CACHE → ¬ Cond net db n state.CACHE.answers := by
          intro failed h mem
          split at mem
          · exact honest h mem
          · next unmarked =>
            rcases List.mem_cons.1 mem with rfl | mem
            · exact entry (by simpa using unmarked) failed
            · exact honest h mem
        cases A <;> cases AAAA <;> first
          | exact ih_ask _ _ _ _ q2 (fail_case (.inl rfl))
          | exact ih_ask _ _ _ _ q2 (fail_case (.inr rfl))
          | exact ih_ask _ _ _ _ q2 hon2
      · next address _ =>
        split
        · next silent =>
          refine ih_ask _ _ _ _ (List.forall_mem_cons.2 ⟨?_, quiet⟩) honest
          split at silent
          · next asked =>
            obtain ⟨entry, mem, same⟩ := List.any_eq_true.1 asked
            exact (of_decide_eq_true same).1 ▸ quiet entry mem
          · exact not_works_of_unanswered silent
        · next response sent =>
          generalize analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices)) response = analysis
          cases analysis with
          | answer result answers => exact Honest.nil rfl
          | delegation rrs => exact ih_ask _ _ _ _ quiet (Honest.nil rfl)
          | «alias» target answers => exact ih_request _ _ _ quiet (Honest.nil rfl)
          | bizarre => exact ih_ask _ _ _ _ quiet honest

/--
**A request does not fail**, at a level, if a limit `before` is enough at the lower levels and the counter has
that and the measure of the request's own work. `names` are the names that the request may come to: the name and
those that its aliases lead to. The way to each is within the level.
-/
theorem request_live {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (top : Name)
    {level before : Nat} (prev : ∀ k, k < level → Sure net db top k before) (names : Name → Prop)
    (closed : ∀ a b, names a → db.IsAlias a b → names b) (ways : ∀ a, names a → net.WayWithin db level a)
    (ids : IDs) (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state depth, STYPE = .A ∨ STYPE = .AAAA → names SNAME → SNAME ∈ db.spellings top →
      Inv db top state.CACHE → Quiet net state.silent → Honest net db top level state →
      Cond net db level state.CACHE.answers → AliasDepth db SNAME depth →
      before + (depth + 1) * net.perAlias db top ≤ counter →
      (request net.SBELT net.send ids choice counter SNAME STYPE state).1 ≠ .failure) ∧
    (∀ SNAME STYPE SLIST state depth, STYPE = .A ∨ STYPE = .AAAA → names SNAME → SNAME ∈ db.spellings top →
      Inv db top state.CACHE → Quiet net state.silent → Honest net db top level state →
      Cond net db level state.CACHE.answers → AliasDepth db SNAME depth →
      Good net db level SNAME SLIST →
      before + depth * net.perAlias db top + slack SNAME SLIST.count * net.perCount db top +
        weight (db.resultBound top) SLIST.entries + 1 ≤ counter →
      (ask net.SBELT net.send ids choice counter SNAME STYPE SLIST state).1 ≠ .failure) := by
  have perAlias_eq : net.perAlias db top =
      (db.depth top + 1) * net.perCount db top + net.weightBound db top + 2 := rfl
  have perCount_eq : net.perCount db top = net.weightBound db top + 1 := rfl
  generalize net.perAlias db top = P at perAlias_eq ⊢
  generalize net.perCount db top = Q at perAlias_eq perCount_eq ⊢
  have succ_mul : ∀ n, (n + 1) * P = n * P + P := fun n => Nat.succ_mul n P
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state depth _ _ _ _ _ _ _ _ enough
      have := succ_mul depth
      omega
    · intro SNAME STYPE SLIST state depth _ _ _ _ _ _ _ _ _ enough
      omega
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state depth type named spelled inv quiet honest cond has_depth enough
      have split_depth := succ_mul depth
      rw [request.eq_2]
      dsimp only
      split
      · nofun
      · split
        · next target found =>
          obtain ⟨rr, mem, cname⟩ := List.exists_of_findSome?_eq_some found
          have isAlias := cache_alias inv.ok found
          cases has_depth with
          | none no => exact absurd isAlias (no _)
          | @step _ depth all =>
            have := succ_mul (depth + 1)
            exact ih_request target STYPE state depth type (closed _ _ named isAlias)
              (Database.cname_spelled (inv.spelled.1 rr (List.mem_filter.1 mem).1) cname) inv quiet honest cond
              (all _ isAlias) (by omega)
        · have good := bestServers_good wf inv cond (ways SNAME named)
          refine ih_ask SNAME STYPE _ state depth type named spelled inv quiet honest cond has_depth good ?_
          have := bestServers_weight inv net SNAME
          have := good.1
          have := Database.length_le_depth spelled
          have : slack SNAME (bestServers net.SBELT state.CACHE SNAME).count ≤ db.depth top + 1 := by
            unfold slack
            omega
          have := Nat.mul_le_mul_right Q this
          omega
    · intro SNAME STYPE SLIST state depth type named spelled inv quiet honest cond has_depth good enough
      obtain ⟨count_lo, count_hi, servers, zone, zone_mem, sub, count_zone, good⟩ := good
      have rest_servers : ∀ index host, .server host ∈ SLIST.entries.eraseIdx index → db.IsServer host :=
        fun index host mem => servers host (List.mem_of_mem_eraseIdx mem)
      rw [ask.eq_2]
      dsimp only
      split
      · next none =>
        have nonempty : 0 < SLIST.entries.length := by
          rcases good with ⟨_, mem, -⟩ | ⟨_, _, _, -, mem, -⟩ <;> exact List.length_pos_of_mem mem
        have := List.getElem?_eq_none_iff.1 none
        have := Nat.mod_lt (choice state.choices) nonempty
        omega
      · next host at_index =>
        have server : db.IsServer host := servers host (List.mem_of_getElem? at_index)
        have plain := server.not_alias wf
        have weight_eq := weight_erase (bound := db.resultBound top) at_index
        -- The server is dropped: it is not the one that the request needs.
        have drop_case : (∀ n, n < level → net.WayWithin db n host → False) → ∀ choices silent failed ranOut,
            Quiet net silent →
            Honest net db top level { CACHE := state.CACHE, choices, silent, failed, ranOut } →
            (ask net.SBELT net.send ids choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
              { CACHE := state.CACHE, choices, silent, failed, ranOut }).1 ≠ .failure := by
          intro not_needed choices silent failed ranOut quiet' honest'
          refine ih_ask SNAME STYPE _ _ depth type named spelled inv quiet' honest' cond has_depth
            ⟨count_lo, count_hi, rest_servers _, zone, zone_mem, sub, count_zone, ?_⟩ ?_
          · rcases good with ⟨a, mem, works⟩ | ⟨host', a, n, lt, mem, offers, works, way_host⟩
            · exact .inl ⟨a, mem_eraseIdx_of_ne at_index mem nofun, works⟩
            · refine .inr ⟨host', a, n, lt, mem_eraseIdx_of_ne at_index mem fun eq => ?_, offers, works, way_host⟩
              cases eq
              exact not_needed n lt way_host
          · simp only [weight] at weight_eq
            dsimp only
            omega
        split
        · next known =>
          exact drop_case (fun n lt way => honest host known n lt server way inv
            fun other half k k_lt => cond other half k (by omega)) _ _ _ _ quiet honest
        have keeps := request_keeps wf only top ids choice counter
        have safe := request_safe wf only ids choice counter
        have h1 := keeps.1 host .A { state with choices := state.choices + 1, ranOut := false } (.inl rfl)
          (server.spelled top) inv
        have s1 := safe.1 host .A { state with choices := state.choices + 1, ranOut := false } (.inl rfl) inv.ok
        have h2 := keeps.1 host .AAAA _ (.inr rfl) (server.spelled top) h1.1
        have s2 := safe.1 host .AAAA _ (.inr rfl) s1.2
        have must : ∀ n, n < level → net.WayWithin db n host →
            (request net.SBELT net.send ids choice counter host .A
              { state with choices := state.choices + 1, ranOut := false }).1 ≠ .failure ∧
            (request net.SBELT net.send ids choice counter host .AAAA
              (request net.SBELT net.send ids choice counter host .A
                { state with choices := state.choices + 1, ranOut := false }).2).1 ≠ .failure := by
          intro n lt way_host
          obtain ⟨least, way_least, minimal⟩ := exists_least (p := fun k => net.WayWithin db k host) way_host
          have least_le : least ≤ n := Nat.le_of_not_lt fun gt => minimal n gt way_host
          refine ⟨prev n lt counter ids choice host .A _ (.inl rfl) server way_host inv quiet
              (honest.mono (Nat.le_of_lt lt))
              (fun other half k k_lt => cond other half k (by omega)) (by omega),
            prev least (by omega) counter ids choice host .AAAA _ (.inr rfl) server way_least h1.1 ((request_quiet net ids choice counter).1 host .A _ quiet)
              (((request_honest wf only top prev ids choice counter).1 host .A
                { state with choices := state.choices + 1, ranOut := false } quiet honest).mono
                (Nat.le_of_lt (Nat.lt_of_le_of_lt least_le lt)))
              (fun other half k k_lt => ?_) (by omega)⟩
          rcases (h1.2.2 plain).1 other half with old | eq
          · exact cond other old k (by omega)
          · exact fun way_other => minimal k k_lt (way_other.congr eq)
        have hon1 := (request_honest wf only top prev ids choice counter).1 host .A
          { state with choices := state.choices + 1, ranOut := false } quiet honest
        have hon2 := (request_honest wf only top prev ids choice counter).1 host .AAAA _
          ((request_quiet net ids choice counter).1 host .A
            { state with choices := state.choices + 1, ranOut := false } quiet) hon1
        have entry := failed_entry wf only top prev ids choice counter host
          { state with choices := state.choices + 1, ranOut := false } quiet honest hon1
        have q2 := (request_quiet net ids choice counter).1 host .AAAA _
          ((request_quiet net ids choice counter).1 host .A { state with choices := state.choices + 1, ranOut := false } quiet)
        generalize request net.SBELT net.send ids choice counter host .A
          { state with choices := state.choices + 1, ranOut := false } = first at h1 s1 h2 s2 must q2 hon1 hon2 entry ⊢
        generalize request net.SBELT net.send ids choice counter host .AAAA first.2 = second at h2 s2 must q2 hon2 entry ⊢
        obtain ⟨A, found1⟩ := first
        obtain ⟨AAAA, found⟩ := second
        dsimp only at h1 s1 h2 s2 must q2 hon2 entry ⊢
        have fail_case : (A = .failure ∨ AAAA = .failure) →
            (ask net.SBELT net.send ids choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
              { CACHE := state.CACHE, choices := found.choices, silent := found.silent,
                failed := if found.ranOut then state.failed else host :: state.failed,
                ranOut := state.ranOut || found.ranOut }).1 ≠ .failure := by
          intro failed
          refine drop_case (fun n lt way => ?_) _ _ _ _ q2 fun h mem => ?_
          · obtain ⟨okA, okAAAA⟩ := must n lt way
            rcases failed with failed | failed
            · exact okA failed
            · exact okAAAA failed
          · split at mem
            · exact honest h mem
            · next unmarked =>
              rcases List.mem_cons.1 mem with rfl | mem
              · exact entry (by simpa using unmarked) failed
              · exact honest h mem
        have ok_case : A ≠ .failure → AAAA ≠ .failure → ∀ ra rb : List RR,
            (∀ rrs, A = .data rrs → ra = rrs) → ((∀ rrs, A ≠ .data rrs) → ra = []) →
            (∀ rrs, AAAA = .data rrs → rb = rrs) → ((∀ rrs, AAAA ≠ .data rrs) → rb = []) →
            (ask net.SBELT net.send ids choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) ++
                  ((ra ++ rb).filterMap RR.address?).map .address }
              { found with ranOut := state.ranOut || found.ranOut }).1 ≠ .failure := by
          intro notA notAAAA ra rb ra_data ra_none rb_data rb_none
          have complete := complete_of_pair s1.1 s2.1 notA notAAAA h2.2.1
            (fun rrs eq => ((h1.2.2 plain).2 rrs eq).2) (fun rrs eq => ((h2.2.2 plain).2 rrs eq).2)
          have cond' : Cond net db level found.CACHE.answers := by
            intro other half
            rcases (h2.2.2 plain).1 other half with half1 | eq
            · rcases (h1.2.2 plain).1 other half1 with half0 | eq
              · exact cond other half0
              · exact absurd (complete.congr (Setoid.symm eq)) half.2
            · exact absurd (complete.congr (Setoid.symm eq)) half.2
          have ra_length : ra.length ≤ db.resultBound top := by
            cases A with
            | data rrs =>
              rw [ra_data rrs rfl]
              exact ((h1.2.2 plain).2 rrs rfl).1
            | nameError =>
              rw [ra_none nofun]
              exact Nat.zero_le _
            | failure => exact absurd rfl notA
          have rb_length : rb.length ≤ db.resultBound top := by
            cases AAAA with
            | data rrs =>
              rw [rb_data rrs rfl]
              exact ((h2.2.2 plain).2 rrs rfl).1
            | nameError =>
              rw [rb_none nofun]
              exact Nat.zero_le _
            | failure => exact absurd rfl notAAAA
          have found_address : ∀ a, db.HasAddress host a → a ∈ (ra ++ rb).filterMap RR.address? := by
            intro a has
            cases a with
            | IPv4 x =>
              cases A with
              | data rrs =>
                obtain ⟨rr, mem, address⟩ := (s1.1 _).2 ⟨has, rfl⟩
                exact List.mem_filterMap.2 ⟨rr, List.mem_append_left _ (ra_data rrs rfl ▸ mem), address⟩
              | nameError => exact absurd has (s1.1 _)
              | failure => exact absurd rfl notA
            | IPv6 x =>
              cases AAAA with
              | data rrs =>
                obtain ⟨rr, mem, address⟩ := (s2.1 _).2 ⟨has, rfl⟩
                exact List.mem_filterMap.2 ⟨rr, List.mem_append_right _ (rb_data rrs rfl ▸ mem), address⟩
              | nameError => exact absurd has (s2.1 _)
              | failure => exact absurd rfl notAAAA
          refine ih_ask SNAME STYPE _ { found with ranOut := state.ranOut || found.ranOut } depth type named spelled
            h2.1 q2 hon2 cond' has_depth
            ⟨count_lo, count_hi, ?_, zone, zone_mem, sub, count_zone, ?_⟩ ?_
          · intro other mem
            rcases List.mem_append.1 mem with mem | mem
            · exact rest_servers _ other mem
            · obtain ⟨_, -, eq⟩ := List.mem_map.1 mem
              cases eq
          · rcases good with ⟨a, mem, works⟩ | ⟨host', a, n, lt, mem, offers, works, way_host⟩
            · exact .inl ⟨a, List.mem_append_left _ (mem_eraseIdx_of_ne at_index mem nofun), works⟩
            · by_cases same : host' = host
              · subst same
                exact .inl ⟨a, List.mem_append_right _ (List.mem_map.2 ⟨a, found_address a offers.1, rfl⟩), works⟩
              · exact .inr ⟨host', a, n, lt, List.mem_append_left _ (mem_eraseIdx_of_ne at_index mem
                  fun eq => same (by cases eq; rfl)), offers, works, way_host⟩
          · simp only [weight] at weight_eq
            dsimp only
            rw [weight_append, weight_addresses]
            have := List.length_filterMap_le RR.address? (ra ++ rb)
            rw [List.length_append] at this
            omega
        cases A <;> cases AAAA <;> first
          | exact fail_case (.inl rfl)
          | exact fail_case (.inr rfl)
          | exact ok_case nofun nofun _ _ (fun _ h => by cases h <;> rfl)
              (fun h => by first | rfl | exact absurd rfl (h _)) (fun _ h => by cases h <;> rfl)
              (fun h => by first | rfl | exact absurd rfl (h _))
      · next address at_index =>
        have weight_eq := weight_erase (bound := db.resultBound top) at_index
        have rest_case : ¬ net.Works address zone → ∀ silent, Quiet net silent →
            (ask net.SBELT net.send ids choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
              { CACHE := state.CACHE, choices := state.choices + 1, silent := silent, failed := state.failed,
                ranOut := state.ranOut }).1 ≠ .failure := by
          intro not_works silent quiet'
          refine ih_ask SNAME STYPE _ _ depth type named spelled inv quiet' honest cond has_depth
            ⟨count_lo, count_hi, rest_servers _, zone, zone_mem, sub, count_zone, ?_⟩ ?_
          · rcases good with ⟨a, mem, works⟩ | ⟨host', a, n, lt, mem, rest⟩
            · exact .inl ⟨a, mem_eraseIdx_of_ne at_index mem (fun eq => by cases eq; exact not_works works), works⟩
            · exact .inr ⟨host', a, n, lt, mem_eraseIdx_of_ne at_index mem nofun, rest⟩
          · simp only [weight] at weight_eq
            dsimp only
            omega
        split
        · next silent =>
          have unanswered : ∀ zone, ¬ net.Works address zone := by
            split at silent
            · next asked =>
              obtain ⟨entry, mem, same⟩ := List.any_eq_true.1 asked
              exact (of_decide_eq_true same).1 ▸ quiet entry mem
            · exact not_works_of_unanswered silent
          exact rest_case (unanswered zone) _ (List.forall_mem_cons.2 ⟨unanswered, quiet⟩)
        · next response sent =>
          obtain ⟨zones, running, ⟨-, rfl⟩ | ⟨code, fault, rfl⟩⟩ := send_cases (of_asked sent)
          · have held : ∀ z ∈ zones, z ∈ db.zones := fun z mem => only address z ⟨zones, running, mem⟩
            have full := analyze_algorithm wf held type SNAME SLIST.count (ids state.choices)
            have records := search_universe held top STYPE ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME))
              SNAME spelled
            rw [← algorithm_answer zones SNAME STYPE (ids state.choices)] at records
            generalize eq : analyze SNAME STYPE SLIST.count (query SNAME STYPE (ids state.choices))
              (NameServer.algorithm zones (query SNAME STYPE (ids state.choices))) = analysis at full ⊢
            cases analysis with
            | answer result answers => exact (analyze_answer eq).1
            | delegation rrs =>
              have inv' := inv.delegation wf held full
              obtain ⟨z, z_mem, cut, is_cut, below, closer, members⟩ := full
              obtain ⟨ns, ns_mem, ns_type, ns_at⟩ := is_cut.2.2
              have deeper := bestServers_count (SBELT := net.SBELT)
                (cache := { answers := state.CACHE.answers, delegations := CACHE.add state.CACHE.delegations rrs })
                ⟨ns, mem_known.2 ⟨.inr (mem_add.2 (.inr ((members ns).2 (.inl ⟨ns_mem, ns_type, ns_at⟩)))),
                  ((wf.zone _ (held z z_mem)).CLASS ns ns_mem).trans (wf.internet _ (held z z_mem))⟩,
                  ns_type, ns_at⟩ below
              have good' := bestServers_good wf inv' cond (ways SNAME named)
              refine ih_ask SNAME STYPE _ _ depth type named spelled inv' quiet (Honest.nil rfl) cond has_depth good' ?_
              have := good'.2.1
              have := bestServers_weight inv' net SNAME
              have lower : slack SNAME (bestServers net.SBELT
                  { answers := state.CACHE.answers, delegations := CACHE.add state.CACHE.delegations rrs }
                  SNAME).count + 1 ≤ slack SNAME SLIST.count := by
                unfold slack
                omega
              have := Nat.mul_le_mul_right Q lower
              rw [Nat.add_mul, Nat.one_mul] at this
              omega
            | «alias» target answers =>
              obtain ⟨kept, rr, mem, cname⟩ := analyze_alias eq
              have inside : ∀ x ∈ answers,
                  x ∈ (NameServer.algorithm zones (query SNAME STYPE (ids state.choices))).Answer :=
                fun x x_mem => (kept x x_mem).1
              have inv' := inv.answers full.2 (fun x x_mem => not_ns_of_type type (records x (inside x x_mem)).2)
                (fun x x_mem => (records x (inside x x_mem)).1)
              cases has_depth with
              | none no => exact absurd full.1 (no _)
              | @step _ depth all =>
                have has_depth' := all _ full.1
                have := succ_mul depth
                have := succ_mul (depth + 1)
                -- Step 4c caches CNAME records alone (RFC 2181, 5.4.1), so no name gets a part of its addresses.
                refine ih_request target STYPE _ depth type (closed _ _ named full.1)
                  (Database.cname_spelled (records rr (inside rr mem)).1 cname) inv' quiet (Honest.nil rfl) (fun other half => ?_)
                  has_depth' (by omega)
                rcases half.of_add with old | ⟨x, x_mem, -, x_address⟩
                · exact cond other old
                · rw [address_of_cname (kept x x_mem).2.2.2] at x_address
                  cases x_address
            | bizarre =>
              refine rest_case (fun works => ?_) _ quiet
              obtain ⟨⟨zones', running', zone_held⟩, -⟩ := works
              rw [running] at running'
              cases running'
              exact full zone zone_held sub count_zone
          · rw [analyze_failure]
            refine rest_case (fun works => ?_) _ quiet
            rw [works.2] at fault
            cases fault

/-! ## A limit that is enough -/

/-- For each level there is a limit that is enough at all the lower levels. -/
theorem sure_exists {db : Database} {net : Network} (wf : db.WellFormed)
    (only : ∀ a zone, net.Holds a zone → zone ∈ db.zones) (top : Name) :
    ∀ level, ∃ enough, ∀ k, k < level → Sure net db top k enough
  | 0 => ⟨0, fun k lt => absurd lt (Nat.not_lt_zero k)⟩
  | level + 1 => by
    obtain ⟨before, prev⟩ := sure_exists wf only top level
    refine ⟨before + ((db.records.filterMap CNAME?).length + 1) * net.perAlias db top, fun k lt => ?_⟩
    intro counter ids choice host STYPE state type server way inv quiet honest cond enough
    by_cases eq : k = level
    · subst eq
      refine (request_live wf only top prev (· = host) (fun a b named isAlias => ?_) (fun a named => ?_) ids choice
        counter).1 host STYPE state _ type rfl (server.spelled top) inv quiet honest cond (wf.aliasDepth host) enough
      · subst named
        exact absurd ⟨b, isAlias⟩ (server.not_alias wf)
      · subst named
        exact way
    · exact prev k (by omega) counter ids choice host STYPE state type server way inv quiet honest cond (by omega)

/--
**Liveness.** If the zones are well formed and the name servers serve them as far as a lookup of the name needs,
the resolver's algorithm for the addresses of the name does not fail when the limit on its work is large enough,
whatever the resolver chooses.
-/
theorem algorithm_live {db : Database} {net : Network} (wf : db.WellFormed) {host : Name}
    (serves : net.ServesFor db host) :
    ∃ enough, ∀ limit, enough ≤ limit → ∀ (ids : IDs) (choice : Choice) (STYPE : TYPE), STYPE = .A ∨ STYPE = .AAAA →
      Resolver.algorithm net.SBELT net.send limit ids choice host STYPE ≠ none := by
  obtain ⟨level, all⟩ := Network.ReachableAt.uniform db.zones (db.Needs host)
    fun zone _ needs => (serves.reachable zone needs).level
  obtain ⟨before, prev⟩ := sure_exists wf serves.only host level
  refine ⟨before + ((db.records.filterMap CNAME?).length + 1) * net.perAlias db host, ?_⟩
  intro limit enough ids choice STYPE type
  -- The names that the request may come to are those whose needs are among the needs of the host.
  have live := (request_live wf serves.only host prev (fun a => ∀ zone, db.Needs a zone → db.Needs host zone)
    (fun a b named isAlias zone needs => named zone (.alias isAlias needs))
    (fun a named zone reaches => all zone reaches.mem (named zone (.way reaches))) ids choice limit).1 host STYPE {} _
    type (fun _ needs => needs)
    List.mem_cons_self (Inv.empty db host) (fun _ mem => absurd mem List.not_mem_nil) (Honest.nil rfl) (fun other half => by
      obtain ⟨⟨_, mem, -⟩, -⟩ := half
      cases mem) (wf.aliasDepth host) enough
  unfold Resolver.algorithm Resolver.result
  split
  · nofun
  · nofun
  · next failed => exact absurd failed live

end DNS
