import DNS.Host

/-!
# What the resolver receives through the two transports

`Network.send` is an exchange of the resolver with an address: a query over UDP with an OPT record and, if the
response is truncated, the same query over TCP. The lemmas here say that this exchange gives what a network without
sizes and transports gave: the answer of the name server's algorithm, a failure, or nothing. The rest of the proof
rests on them alone, and does not look at a transport.
-/
namespace DNS
open RFC Rfc1034

/-- The name server's algorithm does not set the TC flag. -/
theorem algorithm_TC (zones : List Zone) (query : Message) : (NameServer.algorithm zones query).Header.TC = false := by
  unfold NameServer.algorithm
  dsimp only
  split <;> rfl

/-- The name server's algorithm gives no OPT record: `NameServer.response` adds it. -/
theorem algorithm_OPT (zones : List Zone) (query : Message) : (NameServer.algorithm zones query).OPT = none := by
  unfold NameServer.algorithm
  dsimp only
  split <;> rfl

/-- A message without an OPT record is itself when the record is taken away. -/
theorem without_OPT {message : Message} (h : message.OPT = none) : { message with OPT := none } = message := by
  cases message
  simp_all

/-- What comes back over a transport is the response of a name server that holds zones, or carries a failure. -/
theorem carry_cases {net : Network} {transport : Rfc7766.Transport} {address : Address} {query response : Message}
    (carried : net.carry transport address query = some response) :
    ∃ zones, net.server address = some zones ∧
      ((net.fault transport address query = none ∧ response = NameServer.response zones transport query) ∨
        ∃ code : Rfc1035.Failure, net.fault transport address query = some (.failure code) ∧
          response = code.response query) := by
  unfold Network.carry at carried
  obtain ⟨zones, server, carried⟩ := Option.bind_eq_some_iff.1 carried
  refine ⟨zones, server, ?_⟩
  split at carried
  · next none =>
    cases carried
    exact .inl ⟨none, rfl⟩
  · cases carried
  · next code fault =>
    cases carried
    exact .inr ⟨code, fault, rfl⟩

/--
The response of a name server to a query of the resolver, which has an OPT record of version 0: over TCP, or over
UDP without the TC flag, it is the answer of the algorithm with an OPT record that has no extended RCODE.
-/
theorem response_whole (zones : List Zone) (transport : Rfc7766.Transport) (payload : BitVec 16) (query : Message)
    (clear : transport = .UDP →
      (NameServer.response zones transport { query with OPT := some (Rfc6891.opt payload) }).Header.TC = false) :
    NameServer.response zones transport { query with OPT := some (Rfc6891.opt payload) } =
      { NameServer.algorithm zones query with OPT := some (Rfc6891.opt Rfc6891.responderPayload) } := by
  have version : Rfc6891.IsVersion0 (Rfc6891.opt payload) := rfl
  unfold NameServer.response at clear ⊢
  simp only [version, ↓reduceIte] at clear ⊢
  cases transport with
  | TCP => rfl
  | UDP =>
    unfold Rfc7766.sent at clear ⊢
    dsimp only at clear ⊢
    split
    · rfl
    · next long =>
      have := clear rfl
      simp only [long, ↓reduceIte] at this
      cases this

/-- A response is the answer of a name server that holds zones, or carries a failure of the name server. -/
theorem send_cases {net : Network} {address : Address} {query response : Message}
    (sent : net.send address query = some response) :
    ∃ zones, net.server address = some zones ∧
      ((True ∧ response = NameServer.algorithm zones query) ∨
        ∃ code : Rfc1035.Failure, (∃ transport asked, net.fault transport address asked = some (.failure code)) ∧
          response = code.response query) := by
  unfold Network.send Resolver.exchange at sent
  dsimp only at sent
  obtain ⟨kept, filtered, rfl⟩ := Option.map_eq_some_iff.1 sent
  obtain ⟨received, -⟩ := Option.filter_eq_some_iff.1 filtered
  have final : ∀ transport,
      net.carry transport address { query with OPT := some (Rfc6891.opt net.payload) } = some kept →
      (transport = .UDP → kept.Header.TC = false) →
      ∃ zones, net.server address = some zones ∧
        ((True ∧ { kept with OPT := none } = NameServer.algorithm zones query) ∨
          ∃ code : Rfc1035.Failure, (∃ transport asked, net.fault transport address asked = some (.failure code)) ∧
            { kept with OPT := none } = code.response query) := by
    intro transport carried clear
    obtain ⟨zones, running, ⟨-, rfl⟩ | ⟨code, fault, rfl⟩⟩ := carry_cases carried
    · refine ⟨zones, running, .inl ⟨trivial, ?_⟩⟩
      rw [response_whole zones transport net.payload query clear]
      exact without_OPT (algorithm_OPT zones query)
    · exact ⟨zones, running, .inr ⟨code, ⟨_, _, fault⟩, rfl⟩⟩
  split at received
  · next first udp =>
    split at received
    · exact final .TCP received (fun h => by cases h)
    · next whole =>
      cases received
      exact final .UDP udp (fun _ => by simpa using whole)
  · cases received

/-- A name server that holds zones and with which nothing goes wrong gives the answer of the algorithm. -/
theorem send_of_running {net : Network} {a : Address} {zones : List Zone} (running : net.server a = some zones)
    (fault : ∀ transport query, net.fault transport a query = none) (query : Message) :
    net.send a query = some (NameServer.algorithm zones query) := by
  have carried (transport) : net.carry transport a { query with OPT := some (Rfc6891.opt net.payload) } =
      some (NameServer.response zones transport { query with OPT := some (Rfc6891.opt net.payload) }) := by
    simp [Network.carry, running, fault]
  have tcp := response_whole zones .TCP net.payload query (fun h => by cases h)
  unfold Network.send Resolver.exchange
  dsimp only
  rw [carried .UDP]
  dsimp only
  have done : ∀ response, response = { NameServer.algorithm zones query with
        OPT := some (Rfc6891.opt Rfc6891.responderPayload) } →
      ((some response).filter fun response => response.OPT.all (·.EXTENDED_RCODE = 0)).map ({ · with OPT := none }) =
        some (NameServer.algorithm zones query) := by
    rintro _ rfl
    simp [Option.filter, Rfc6891.opt, without_OPT (algorithm_OPT zones query)]
  split
  · rw [carried .TCP]
    exact done _ tcp
  · next whole =>
    exact done _ (response_whole zones .UDP net.payload query (fun _ => by simpa using whole))

end DNS
