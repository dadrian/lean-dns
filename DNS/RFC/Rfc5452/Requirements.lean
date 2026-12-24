import DNS.RFC.Rfc1034.Algorithms
import DNS.RFC.Rfc5452

/-!
# RFC 5452: what it requires of the resolver

This file is part of the module of RFC 5452, and its clauses are in the same table. The theorems are about the
resolver's algorithm (RFC 1034, 5.3.3) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc5452
open Rfc1034 Resolver

private theorem mismatch_check {query response : Message} (mismatch : ¬ Matches query response) :
    response.Header.ID ≠ query.Header.ID ∨ response.Header.QR = false ∨ response.Question ≠ query.Question := by
  apply Classical.byContradiction
  simp only [not_or, ne_eq, Classical.not_not]
  exact fun ⟨id, _, question⟩ => mismatch ⟨id, by rw [question], by rw [question], by rw [question]⟩

/-- 9.1: nothing of a response that does not match the query is used, whatever else is in it. -/
theorem mismatch_bizarre {SNAME : Name} {STYPE : TYPE} {count : Int} {query response : Message}
    (mismatch : ¬ Matches query response) : analyze SNAME STYPE count query response = .bizarre := by
  unfold analyze
  dsimp only
  rw [ite_eq_left]
  apply Classical.byContradiction
  simp only [not_or, ne_eq, Classical.not_not]
  exact fun ⟨id, _, question⟩ => mismatch ⟨id, by rw [question], by rw [question], by rw [question]⟩

/-- 9.1: the network without the responses that do not match their queries. -/
def discardMismatches (send : Address → Message → Option Message) (address : Address) (query : Message) :
    Option Message :=
  (send address query).filter fun response => Matches query response

private theorem run_discard (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs) (choice : Choice) :
    ∀ counter,
      (∀ SNAME STYPE state, request SBELT (discardMismatches send) ids choice counter SNAME STYPE state =
        request SBELT send ids choice counter SNAME STYPE state) ∧
      ∀ SNAME STYPE SLIST state, ask SBELT (discardMismatches send) ids choice counter SNAME STYPE SLIST state =
        ask SBELT send ids choice counter SNAME STYPE SLIST state := by
  intro counter
  induction counter with
  | zero => simp [request, ask]
  | succ counter ih =>
    refine ⟨fun SNAME STYPE state => by simp only [request, ih.1, ih.2], fun SNAME STYPE SLIST state => ?_⟩
    simp only [ask, ih.1, ih.2]
    split
    · rfl
    · rfl
    · rename_i address _
      generalize Rfc9156.question SNAME STYPE SLIST.count.toNat SLIST.added = asking
      cases sent : send address (query asking.1 asking.2 (ids state.choices)) with
      | none => simp [discardMismatches, sent]
      | some response =>
        by_cases h : Matches (query asking.1 asking.2 (ids state.choices)) response
        · have : discardMismatches send address (query asking.1 asking.2 (ids state.choices)) = some response := by
            simp [discardMismatches, sent, Option.filter, h]
          simp only [this]
        · have : discardMismatches send address (query asking.1 asking.2 (ids state.choices)) = none := by
            simp [discardMismatches, sent, Option.filter, h]
          simp only [this, Option.filter, mismatch_check h, not_true_eq_false, decide_false, Bool.false_eq_true,
            ↓reduceIte]

/--
9.1: a response that does not match its query is considered invalid: a request returns what it would return if no
response had come.
-/
theorem mismatch_invalid (SBELT : List Address) (send : Address → Message → Option Message) (limit : Nat)
    (ids : IDs) (choice : Choice) (SNAME : Name) (STYPE : TYPE) :
    result SBELT send limit ids choice SNAME STYPE = result SBELT (discardMismatches send) limit ids choice SNAME STYPE := by
  unfold result
  rw [(run_discard SBELT send ids choice limit).1]

/--
9.2: the ID of a query is not fixed by the algorithm. The query that the resolver sends as its choice `n` has the ID
`ids n`, where `ids` is a parameter of the resolver, like its choices: the resolver does not compute it from the
question or from what it has sent before. That nobody can foresee the IDs is not something the model can say; that
the lookup is right for every `ids` is `lookup_eq_addresses`, in `DNS/Lookup.lean`.
-/
theorem query_ID (SNAME : Name) (STYPE : TYPE) (ids : IDs) (n : Nat) :
    (query SNAME STYPE (ids n)).Header.ID = ids n ∧ (query SNAME STYPE (ids n)).Question.QNAME = SNAME :=
  ⟨rfl, rfl⟩

end DNS.RFC.Rfc5452
