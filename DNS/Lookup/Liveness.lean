import DNS.Lookup.Servers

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

/-! ## A request does not fail -/

/--
A limit is enough at a level: with it, no request for the addresses of a name server whose way is within the
level fails, from a cache with the invariant in which no name with some addresses and not all is within a lower
level.
-/
def Sure (net : Network) (db : Database) (top : Name) (level enough : Nat) : Prop :=
  ∀ counter (choice : Choice) host STYPE (state : State), STYPE = .A ∨ STYPE = .AAAA → db.IsServer host →
    net.WayWithin db level host → Inv db top state.CACHE → Cond net db level state.CACHE.answers →
    enough ≤ counter → (request net.SBELT net.send choice counter host STYPE state).1 ≠ .failure

/--
**A request does not fail**, at a level, if a limit `before` is enough at the lower levels and the counter has
that and the measure of the request's own work. `names` are the names that the request may come to: the name and
those that its aliases lead to. The way to each is within the level.
-/
theorem request_live {db : Database} {net : Network} (wf : db.WellFormed) (serves : net.Serves db) (top : Name)
    {level before : Nat} (prev : ∀ k, k < level → Sure net db top k before) (names : Name → Prop)
    (closed : ∀ a b, names a → db.IsAlias a b → names b) (ways : ∀ a, names a → net.WayWithin db level a)
    (choice : Choice) (counter : Nat) :
    (∀ SNAME STYPE state depth, STYPE = .A ∨ STYPE = .AAAA → names SNAME → SNAME ∈ db.spellings top →
      Inv db top state.CACHE → Cond net db level state.CACHE.answers → AliasDepth db SNAME depth →
      before + (depth + 1) * net.perAlias db top ≤ counter →
      (request net.SBELT net.send choice counter SNAME STYPE state).1 ≠ .failure) ∧
    (∀ SNAME STYPE SLIST state depth, STYPE = .A ∨ STYPE = .AAAA → names SNAME → SNAME ∈ db.spellings top →
      Inv db top state.CACHE → Cond net db level state.CACHE.answers → AliasDepth db SNAME depth →
      Good net db level SNAME SLIST →
      before + depth * net.perAlias db top + slack SNAME SLIST.count * net.perCount db top +
        weight (db.resultBound top) SLIST.entries + 1 ≤ counter →
      (ask net.SBELT net.send choice counter SNAME STYPE SLIST state).1 ≠ .failure) := by
  have perAlias_eq : net.perAlias db top =
      (db.depth top + 1) * net.perCount db top + net.weightBound db top + 2 := rfl
  have perCount_eq : net.perCount db top = net.weightBound db top + 1 := rfl
  generalize net.perAlias db top = P at perAlias_eq ⊢
  generalize net.perCount db top = Q at perAlias_eq perCount_eq ⊢
  have succ_mul : ∀ n, (n + 1) * P = n * P + P := fun n => Nat.succ_mul n P
  induction counter with
  | zero =>
    constructor
    · intro SNAME STYPE state depth _ _ _ _ _ _ enough
      have := succ_mul depth
      omega
    · intro SNAME STYPE SLIST state depth _ _ _ _ _ _ _ enough
      omega
  | succ counter ih =>
    obtain ⟨ih_request, ih_ask⟩ := ih
    constructor
    · intro SNAME STYPE state depth type named spelled inv cond has_depth enough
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
              (Database.cname_spelled (inv.spelled.1 rr (List.mem_filter.1 mem).1) cname) inv cond
              (all _ isAlias) (by omega)
        · have good := bestServers_good wf inv cond (ways SNAME named)
          refine ih_ask SNAME STYPE _ state depth type named spelled inv cond has_depth good ?_
          have := bestServers_weight inv net SNAME
          have := good.1
          have := Database.length_le_depth spelled
          have : slack SNAME (bestServers net.SBELT state.CACHE SNAME).count ≤ db.depth top + 1 := by
            unfold slack
            omega
          have := Nat.mul_le_mul_right Q this
          omega
    · intro SNAME STYPE SLIST state depth type named spelled inv cond has_depth good enough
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
        have keeps := request_keeps wf serves.only top choice counter
        have safe := request_safe wf serves.only choice counter
        have h1 := keeps.1 host .A { CACHE := state.CACHE, choices := state.choices + 1 } (.inl rfl)
          (server.spelled top) inv
        have s1 := safe.1 host .A { CACHE := state.CACHE, choices := state.choices + 1 } (.inl rfl) inv.ok
        have h2 := keeps.1 host .AAAA _ (.inr rfl) (server.spelled top) h1.1
        have s2 := safe.1 host .AAAA _ (.inr rfl) s1.2
        have must : ∀ n, n < level → net.WayWithin db n host →
            (request net.SBELT net.send choice counter host .A
              { CACHE := state.CACHE, choices := state.choices + 1 }).1 ≠ .failure ∧
            (request net.SBELT net.send choice counter host .AAAA
              (request net.SBELT net.send choice counter host .A
                { CACHE := state.CACHE, choices := state.choices + 1 }).2).1 ≠ .failure := by
          intro n lt way_host
          obtain ⟨least, way_least, minimal⟩ := exists_least (p := fun k => net.WayWithin db k host) way_host
          have least_le : least ≤ n := Nat.le_of_not_lt fun gt => minimal n gt way_host
          refine ⟨prev n lt counter choice host .A _ (.inl rfl) server way_host inv
              (fun other half k k_lt => cond other half k (by omega)) (by omega),
            prev least (by omega) counter choice host .AAAA _ (.inr rfl) server way_least h1.1
              (fun other half k k_lt => ?_) (by omega)⟩
          rcases (h1.2.2 plain).1 other half with old | eq
          · exact cond other old k (by omega)
          · exact fun way_other => minimal k k_lt (way_other.congr eq)
        generalize request net.SBELT net.send choice counter host .A
          { CACHE := state.CACHE, choices := state.choices + 1 } = first at h1 s1 h2 s2 must ⊢
        generalize request net.SBELT net.send choice counter host .AAAA first.2 = second at h2 s2 must ⊢
        obtain ⟨A, found1⟩ := first
        obtain ⟨AAAA, found⟩ := second
        dsimp only at h1 s1 h2 s2 must ⊢
        have fail_case : (A = .failure ∨ AAAA = .failure) → ∀ choices,
            (ask net.SBELT net.send choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
              { CACHE := state.CACHE, choices := choices }).1 ≠ .failure := by
          intro failed choices
          refine ih_ask SNAME STYPE _ _ depth type named spelled inv cond has_depth
            ⟨count_lo, count_hi, rest_servers _, zone, zone_mem, sub, count_zone, ?_⟩ ?_
          · rcases good with ⟨a, mem, works⟩ | ⟨host', a, n, lt, mem, offers, works, way_host⟩
            · exact .inl ⟨a, mem_eraseIdx_of_ne at_index mem nofun, works⟩
            · refine .inr ⟨host', a, n, lt, mem_eraseIdx_of_ne at_index mem fun eq => ?_, offers, works, way_host⟩
              cases eq
              obtain ⟨okA, okAAAA⟩ := must n lt way_host
              rcases failed with failed | failed
              · exact okA failed
              · exact okAAAA failed
          · simp only [weight] at weight_eq
            dsimp only
            omega
        have ok_case : A ≠ .failure → AAAA ≠ .failure → ∀ ra rb : List RR,
            (∀ rrs, A = .data rrs → ra = rrs) → ((∀ rrs, A ≠ .data rrs) → ra = []) →
            (∀ rrs, AAAA = .data rrs → rb = rrs) → ((∀ rrs, AAAA ≠ .data rrs) → rb = []) →
            (ask net.SBELT net.send choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) ++
                  ((ra ++ rb).filterMap RR.address?).map .address }
              found).1 ≠ .failure := by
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
          refine ih_ask SNAME STYPE _ found depth type named spelled h2.1 cond' has_depth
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
          | exact fail_case (.inl rfl) _
          | exact fail_case (.inr rfl) _
          | exact ok_case nofun nofun _ _ (fun _ h => by cases h <;> rfl)
              (fun h => by first | rfl | exact absurd rfl (h _)) (fun _ h => by cases h <;> rfl)
              (fun h => by first | rfl | exact absurd rfl (h _))
      · next address at_index =>
        have weight_eq := weight_erase (bound := db.resultBound top) at_index
        have rest_case : ¬ net.Works address zone →
            (ask net.SBELT net.send choice counter SNAME STYPE
              { count := SLIST.count
                entries := SLIST.entries.eraseIdx (choice state.choices % SLIST.entries.length) }
              { CACHE := state.CACHE, choices := state.choices + 1 }).1 ≠ .failure := by
          intro not_works
          refine ih_ask SNAME STYPE _ _ depth type named spelled inv cond has_depth
            ⟨count_lo, count_hi, rest_servers _, zone, zone_mem, sub, count_zone, ?_⟩ ?_
          · rcases good with ⟨a, mem, works⟩ | ⟨host', a, n, lt, mem, rest⟩
            · exact .inl ⟨a, mem_eraseIdx_of_ne at_index mem (fun eq => by cases eq; exact not_works works), works⟩
            · exact .inr ⟨host', a, n, lt, mem_eraseIdx_of_ne at_index mem nofun, rest⟩
          · simp only [weight] at weight_eq
            dsimp only
            omega
        split
        · next silent =>
          refine rest_case fun works => ?_
          obtain ⟨response, sent⟩ := send_works works (query SNAME STYPE state.choices)
          rw [sent] at silent
          cases silent
        · next response sent =>
          obtain ⟨zones, running, ⟨-, rfl⟩ | ⟨code, fault, rfl⟩⟩ := send_cases sent
          · have held : ∀ z ∈ zones, z ∈ db.zones := fun z mem => serves.only address z ⟨zones, running, mem⟩
            have full := analyze_algorithm wf held type SNAME SLIST.count state.choices
            have records := search_universe held top STYPE ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) true
              SNAME spelled
            rw [← algorithm_answer zones SNAME STYPE state.choices] at records
            have leads := fun target answers => analyze_alias_leads wf held type SNAME SLIST.count state.choices
              (target := target) (answers := answers)
            generalize eq : analyze SNAME STYPE SLIST.count (query SNAME STYPE state.choices)
              (NameServer.algorithm zones (query SNAME STYPE state.choices)) = analysis at full leads ⊢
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
              refine ih_ask SNAME STYPE _ _ depth type named spelled inv' cond has_depth good' ?_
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
              obtain ⟨answers_eq, rr, mem, cname⟩ := analyze_alias eq
              have inside : ∀ x ∈ answers,
                  x ∈ (NameServer.algorithm zones (query SNAME STYPE state.choices)).Answer := by
                rw [answers_eq]
                exact fun x x_mem => (List.mem_filter.1 x_mem).1
              have inv' := inv.answers full.2 (fun x x_mem => not_ns_of_type type (records x (inside x x_mem)).2)
                (fun x x_mem => (records x (inside x x_mem)).1)
              cases has_depth with
              | none no => exact absurd full.1 (no _)
              | @step _ depth all =>
                have has_depth' := all _ full.1
                have := succ_mul depth
                have := succ_mul (depth + 1)
                rcases leads target answers rfl with cnames | follow
                · refine ih_request target STYPE _ depth type (closed _ _ named full.1)
                    (Database.cname_spelled (records rr (inside rr mem)).1 cname) inv' (fun other half => ?_)
                    has_depth' (by omega)
                  rcases half.of_add with old | ⟨x, x_mem, -, x_address⟩
                  · exact cond other old
                  · rw [address_of_cname (cnames x x_mem)] at x_address
                    cases x_address
                · obtain ⟨steps, found⟩ := follow (CACHE.add state.CACHE.answers answers) inv'.ok
                    fun x x_mem => mem_add.2 (.inr x_mem)
                  have := found.steps_le inv'.ok depth has_depth'
                  have : depth + 1 ≤ (depth + 1) * P := Nat.le_mul_of_pos_right _ (by omega)
                  exact request_leads net.SBELT net.send choice
                    (state := { CACHE := { answers := CACHE.add state.CACHE.answers answers,
                                           delegations := state.CACHE.delegations },
                                choices := state.choices + 1 }) found counter (by omega)
            | bizarre =>
              refine rest_case fun works => ?_
              obtain ⟨⟨zones', running', zone_held⟩, -⟩ := works
              rw [running] at running'
              cases running'
              exact full zone zone_held sub count_zone
          · rw [analyze_failure]
            refine rest_case fun works => ?_
            rw [works.2] at fault
            cases fault

/-! ## A limit that is enough -/

/-- For each level there is a limit that is enough at all the lower levels. -/
theorem sure_exists {db : Database} {net : Network} (wf : db.WellFormed) (serves : net.Serves db) (top : Name) :
    ∀ level, ∃ enough, ∀ k, k < level → Sure net db top k enough
  | 0 => ⟨0, fun k lt => absurd lt (Nat.not_lt_zero k)⟩
  | level + 1 => by
    obtain ⟨before, prev⟩ := sure_exists wf serves top level
    refine ⟨before + ((db.records.filterMap CNAME?).length + 1) * net.perAlias db top, fun k lt => ?_⟩
    intro counter choice host STYPE state type server way inv cond enough
    by_cases eq : k = level
    · subst eq
      refine (request_live wf serves top prev (· = host) (fun a b named isAlias => ?_) (fun a named => ?_) choice
        counter).1 host STYPE state _ type rfl (server.spelled top) inv cond (wf.aliasDepth host) enough
      · subst named
        exact absurd ⟨b, isAlias⟩ (server.not_alias wf)
      · subst named
        exact way
    · exact prev k (by omega) counter choice host STYPE state type server way inv cond (by omega)

/--
**Liveness.** If the zones are well formed and the name servers serve them, the resolver's algorithm for the
addresses of a name does not fail when the limit on its work is large enough, whatever the resolver chooses.
-/
theorem algorithm_live {db : Database} {net : Network} (wf : db.WellFormed) (serves : net.Serves db)
    (host : Name) :
    ∃ enough, ∀ limit, enough ≤ limit → ∀ (choice : Choice) (STYPE : TYPE), STYPE = .A ∨ STYPE = .AAAA →
      Resolver.algorithm net.SBELT net.send limit choice host STYPE ≠ none := by
  obtain ⟨level, all⟩ := serves.level
  obtain ⟨before, prev⟩ := sure_exists wf serves host level
  refine ⟨before + ((db.records.filterMap CNAME?).length + 1) * net.perAlias db host, ?_⟩
  intro limit enough choice STYPE type
  have live := (request_live wf serves host prev (fun _ => True) (fun _ _ _ _ => trivial)
    (fun a _ zone reaches => all zone reaches.mem) choice limit).1 host STYPE {} _ type trivial
    List.mem_cons_self (Inv.empty db host) (fun other half => by
      obtain ⟨⟨_, mem, -⟩, -⟩ := half
      cases mem) (wf.aliasDepth host) enough
  unfold Resolver.algorithm Resolver.result
  split
  · nofun
  · nofun
  · next failed => exact absurd failed live

end DNS
