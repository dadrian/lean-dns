import DNS.RFC.Rfc6604
import DNS.RFC.Rfc2308.Requirements
import DNS.Lookup.NameServer

/-!
# RFC 6604: what it requires of the algorithms

This file is part of the module of RFC 6604, and its clauses are in the same table. Each theorem that is not private
is a requirement of the text on the behaviour of the algorithms in `DNS/RFC/Rfc1034/Algorithms.lean`.

It uses the lemmas on steps 2 and 3b of the name server in `DNS/Lookup/NameServer.lean`, which is ours.
-/
namespace DNS.RFC.Rfc6604
open Rfc1034 NameServer

private theorem rcode_eq (zones : List Zone) (query : Message) :
    (algorithm zones query).Header.RCODE =
      if query.Header.OPCODE ≠ .QUERY then .NotImplemented
      else if (search zones query.Question.QTYPE query.Question.QCLASS
          ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) query.Question.QNAME).nameError
        then .NameError else .NoError := by
  unfold algorithm
  split <;> rfl

private theorem qr_eq (zones : List Zone) (query : Message) : (algorithm zones query).Header.QR = true := by
  unfold algorithm
  split <;> rfl

/--
3: the RCODE of the response is that of the final query cycle: of the response of the name server to the query
restarted with the name at the end of the CNAME records in the answer. So it is a name error if that name does not
exist, and zero if the chain ends without an error.

A query for the type CNAME follows no CNAME record, so it is left out. A loop of CNAME records has no name at its
end, so `chain` leaves it out.
-/
theorem rcode_finalCycle {zones : List Zone} (query : Message) (type : query.Question.QTYPE ≠ .CNAME) {name : Name}
    (chain : Rfc2308.IsQNAME (algorithm zones query).Answer query.Question.QNAME name) :
    (algorithm zones query).Header.RCODE = (algorithm zones (restart query name)).Header.RCODE := by
  have same := Rfc2308.nameError_iff_QNAME query type chain
  simp only [Rfc2308.IsNameError, qr_eq, true_and] at same
  change _ ↔ (algorithm zones (restart query name)).Header.RCODE = _ at same
  rw [rcode_eq, rcode_eq] at same ⊢
  by_cases opcode : query.Header.OPCODE = .QUERY
  · have opcode' : (restart query name).Header.OPCODE = .QUERY := opcode
    simp only [opcode, opcode', ne_eq, not_true_eq_false, ↓reduceIte] at same ⊢
    split at same <;> split at same <;> simp_all
  · have opcode' : ¬ (restart query name).Header.OPCODE = .QUERY := opcode
    simp [opcode, opcode']

/--
2.1: the AA bit of the response is set exactly when the name server is an authority for the first owner name in the
answer section, which is the name in the question: the zone that is the nearest ancestor to it, among those that
the name server holds, is authoritative for it. The CNAME records that the name server follows do not change it.
-/
theorem aa_firstCycle {zones : List Zone} (query : Message) (opcode : query.Header.OPCODE = .QUERY) :
    (algorithm zones query).Header.AA = true ↔
      ∃ zone, nearestZone zones query.Question.QCLASS query.Question.QNAME = some zone ∧
        Zone.IsAuthoritativeFor zone query.Question.QNAME := by
  have aa : (algorithm zones query).Header.AA = (search zones query.Question.QTYPE query.Question.QCLASS
      ((zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME)) query.Question.QNAME).authoritative := by
    unfold algorithm
    simp [opcode]
  rw [aa]
  generalize (zones.flatMap (·.RRs)).countP (·.TYPE = .CNAME) = n
  generalize result : search zones query.Question.QTYPE query.Question.QCLASS n query.Question.QNAME = found
  unfold search at result
  split at result
  · next zone nearest =>
    obtain ⟨-, -, sub, -⟩ := nearestZone_eq_some nearest
    simp only [nearest, Option.some.injEq, exists_eq_left']
    split at result
    · next cut is_cut =>
      obtain ⟨is_cut, below⟩ := cut_eq_some is_cut
      subst result
      simp only [Bool.false_eq_true, false_iff]
      exact fun authority => (Zone.isAuthoritativeFor_iff.1 authority).2 cut is_cut below
    · next no_cut =>
      have authority := cut_eq_none sub no_cut
      simp only [authority, iff_true]
      generalize ite (Rfc4592.Zone.Exists zone query.Question.QNAME) _ _ = data at result
      subst result
      cases data with
      | none => rfl
      | some data =>
        dsimp only
        split
        · split <;> first | rfl | (split <;> rfl)
        · rfl
        · rfl
  · subst result
    simp_all
