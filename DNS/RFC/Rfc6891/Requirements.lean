import DNS.RFC.Rfc7766.Requirements

/-!
# RFC 6891: what it requires of the algorithms

This file is part of the module of RFC 6891, and its clauses are in the same table. The theorems are about the name
server's response over a transport (`NameServer.response`) and the resolver's exchange with an address
(`Resolver.exchange`), in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc6891
open Rfc1034

/--
6.1.1, 7: the name server includes an OPT record in its response if the request has one, and none if the request
has none. This is so over either transport and also for a truncated response.
-/
theorem response_responds (zones : List Zone) (transport : Rfc7766.Transport) (query : Message) :
    Responds query.OPT (NameServer.response zones transport query).OPT := by
  have kept (whole : Message) : (Rfc7766.sent transport query.OPT whole).OPT = whole.OPT := by
    cases transport with
    | TCP => rfl
    | UDP =>
      unfold Rfc7766.sent
      dsimp only
      split <;> rfl
  unfold NameServer.response Responds
  dsimp only
  rw [kept]
  split
  · next none => rw [none, algorithm_OPT]
  · next opt some =>
    rw [some]
    split <;> rfl

/--
6.1.3: the name server answers BADVERS to a request whose OPT record has a version that it does not implement,
which is any version but 0.
-/
theorem response_badVersion (zones : List Zone) (transport : Rfc7766.Transport) {query : Message} {opt : OPT}
    (has : query.OPT = some opt) (version : ¬ IsVersion0 opt) :
    ((NameServer.response zones transport query).OPT.map fun opt =>
      extendedRCODE opt (NameServer.response zones transport query).Header.RCODE) = some BADVERS := by
  unfold NameServer.response
  simp only [has, version, ↓reduceIte]
  cases transport with
  | TCP => exact badVersion_extendedRCODE query
  | UDP =>
    unfold Rfc7766.sent
    dsimp only
    split
    · exact badVersion_extendedRCODE query
    · exact badVersion_extendedRCODE query

private theorem sent_truncated {transport : Rfc7766.Transport} {request : Option OPT} {whole : Message}
    (clear : whole.Header.TC = false) (truncated : (Rfc7766.sent transport request whole).Header.TC = true) :
    Rfc7766.sent transport request whole = Rfc7766.truncated whole := by
  cases transport with
  | TCP =>
    rw [show Rfc7766.sent .TCP request whole = whole from rfl, clear] at truncated
    cases truncated
  | UDP =>
    unfold Rfc7766.sent at truncated ⊢
    dsimp only at truncated ⊢
    split
    · next fits =>
      simp only [fits, ↓reduceIte, clear] at truncated
      cases truncated
    · rfl

private theorem response_sent (zones : List Zone) (transport : Rfc7766.Transport) (query : Message) :
    ∃ whole, whole.Header.TC = false ∧
      NameServer.response zones transport query = Rfc7766.sent transport query.OPT whole := by
  unfold NameServer.response
  dsimp only
  refine ⟨_, ?_, rfl⟩
  split
  · exact algorithm_TC zones query
  · split
    · exact algorithm_TC zones query
    · rfl

/--
7: a truncated response of the name server is the least response: the header, the question, and an OPT record if
the request has one.
-/
theorem truncated_least (zones : List Zone) (transport : Rfc7766.Transport) (query : Message)
    (truncated : (NameServer.response zones transport query).Header.TC = true) :
    (NameServer.response zones transport query).Answer = [] ∧
      (NameServer.response zones transport query).Authority = [] ∧
      (NameServer.response zones transport query).Additional = [] ∧
      Responds query.OPT (NameServer.response zones transport query).OPT := by
  refine ⟨?_, ?_, ?_, response_responds zones transport query⟩
  all_goals
    obtain ⟨whole, clear, eq⟩ := response_sent zones transport query
    rw [eq] at truncated ⊢
    rw [sent_truncated clear truncated]
    rfl

/--
6.1.1, 6.2.1: the resolver keeps no OPT record: the response that step 3 hands to step 4, which may cache its
records, has none.
-/
theorem exchange_noOPT {payload : BitVec 16} {carry : Rfc7766.Transport → Address → Message → Option Message}
    {address : Address} {query response : Message}
    (received : Resolver.exchange payload carry address query = some response) : response.OPT = none := by
  unfold Resolver.exchange at received
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 received
  rfl

/--
6.1.1: each query of the resolver has one OPT record, with its payload size and the version 0: `carry` is given no
other message.
-/
theorem exchange_sends (payload : BitVec 16) (carry : Rfc7766.Transport → Address → Message → Option Message)
    (address : Address) (query : Message) :
    Resolver.exchange payload carry address query =
      Resolver.exchange payload (fun transport to message =>
        if message.OPT = some (opt payload) then carry transport to message else none) address query := by
  simp [Resolver.exchange]

end DNS.RFC.Rfc6891
