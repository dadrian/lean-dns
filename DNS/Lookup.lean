import DNS.Lookup.Safety
import DNS.Lookup.Liveness

/-!
# The lookup theorem

This file is ours. It has the top-level statement on `lookup` (`DNS/Host.lean`) and its proof, from the two
halves in `DNS/Lookup/`: a lookup that does not fail finds exactly the addresses that the zones give
(`lookup_sound`), and a lookup does not fail when the limit on its work is large enough (`algorithm_live`).
`PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC

/--
**The top-level statement.** If the zones are well formed and the name servers serve them as far as a lookup of
the host needs, then a lookup of the addresses of the host finds exactly the addresses that the zones give for the
host, whatever the resolver chooses on the way, provided that the limit on its work is large enough.

The name servers of the zones that the lookup does not need may all be down (RFC 1123, 6.1.3.7).

"Large enough" is stated as a threshold: there is a number, which depends on the zones, the name servers and the
host and not on the choices, such that every limit from that number on is enough. The statement does not say what
the number is. Below it, a lookup may fail, and it never returns a wrong address.
-/
theorem lookup_eq_addresses (db : Database) (net : Network) (wf : db.WellFormed) (host : Name)
    (serves : net.ServesFor db host) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : Rfc1034.Resolver.IDs) (choice : Rfc1034.Resolver.Choice),
      ∃ found, lookup net limit ids choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a := by
  obtain ⟨enough, live⟩ := algorithm_live wf serves
  refine ⟨enough, fun limit ge ids choice => ?_⟩
  have liveA := live limit ge ids choice .A (.inl rfl)
  have liveAAAA := live limit ge ids choice .AAAA (.inr rfl)
  cases eqA : Rfc1034.Resolver.algorithm net.SBELT net.send limit ids choice host .A with
  | none => exact absurd eqA liveA
  | some A =>
    cases eqAAAA : Rfc1034.Resolver.algorithm net.SBELT net.send limit ids choice host .AAAA with
    | none => exact absurd eqAAAA liveAAAA
    | some AAAA =>
      have eq : lookup net limit ids choice host = some ((A ++ AAAA).filterMap RR.address?) := by
        simp [lookup, eqA, eqAAAA]
      exact ⟨_, eq, lookup_sound wf serves.only limit ids choice host eq⟩

/-- A zone that a lookup needs is a zone of the database. -/
theorem Database.Needs.mem {db : Database} {host : Name} {zone : Zone} (h : db.Needs host zone) :
    zone ∈ db.zones := by
  induction h with
  | way reaches => exact reaches.mem
  | alias _ _ ih => exact ih

/-- Name servers that serve all the zones serve them as far as any lookup needs. -/
theorem Network.Serves.servesFor {net : Network} {db : Database} (serves : net.Serves db) (host : Name) :
    net.ServesFor db host :=
  ⟨serves.only, fun zone needs => serves.reachable zone needs.mem⟩

/--
The statement for name servers that serve every zone of the database (`Network.Serves`), which is how it was first
proved. It follows from `lookup_eq_addresses`.
-/
theorem lookup_eq_addresses_of_serves (db : Database) (net : Network) (wf : db.WellFormed) (serves : net.Serves db)
    (host : Name) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : Rfc1034.Resolver.IDs) (choice : Rfc1034.Resolver.Choice),
      ∃ found, lookup net limit ids choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a :=
  lookup_eq_addresses db net wf host (serves.servesFor host)

end DNS
