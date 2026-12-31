import DNS.RFC.Rfc1034.Algorithms
import DNS.Lookup.Referral
import DNS.RFC.Rfc9471

/-!
# RFC 9471: what it requires of the name server

This file is part of the module of RFC 9471, and its clauses are in the same table. The theorem is about the name
server's algorithm (RFC 1034, 4.3.2) in `DNS/RFC/Rfc1034/Algorithms.lean`.
-/
namespace DNS.RFC.Rfc9471
open Rfc1034 NameServer

/--
3.1, 3.2: `rr` is an available glue record for the name server `host`, or its address from authoritative data: an
address record that one of the zones has for it.
-/
def IsAvailable (zones : List Zone) (QCLASS : CLASS) (host : Name) (rr : RR) : Prop :=
  ∃ zone ∈ zones, zone.CLASS = QCLASS ∧ rr ∈ zone.RRs ∧ rr.NAME ≈ host ∧ rr.address?.isSome

private theorem mem_addresses {zones : List Zone} {QCLASS : CLASS} {host : Name} {rr : RR}
    (available : IsAvailable zones QCLASS host rr) :
    (∃ kept ∈ addresses zones QCLASS host, kept.NAME ≈ rr.NAME ∧ kept.address? = rr.address?) ∨
      ∃ zone ∈ zones, zone.CLASS = QCLASS ∧ Zone.IsAuthoritativeFor zone host ∧
        ∃ other ∈ zone.RRs, other.NAME ≈ host ∧ other.address?.isSome ∧ other ∈ addresses zones QCLASS host := by
  obtain ⟨zone, zone_mem, cls, mem, name, address⟩ := available
  unfold addresses
  simp only
  split
  · left
    refine exists_mem_once ?_
    simp only [List.mem_flatMap, List.mem_filter, decide_eq_true_eq]
    exact ⟨zone, zone_mem, mem, cls, name, address⟩
  · rename_i nonempty
    right
    simp only [List.isEmpty_iff] at nonempty
    obtain ⟨first, first_mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    -- Each address is there once (RFC 2181, 5.5), so take a record that is kept.
    obtain ⟨other, whole, -⟩ := exists_mem_once first_mem
    obtain ⟨zone', zone_mem', h⟩ := List.mem_flatMap.1 (mem_of_mem_once whole)
    split at h
    · rename_i authority
      simp only [List.mem_filter, decide_eq_true_eq] at h
      exact ⟨zone', zone_mem', h.2.1, authority, other, h.1, h.2.2.1, h.2.2.2, whole⟩
    · cases h

private theorem not_ns_of_negativeAuthority {zone : Zone} {ns : RR} (mem : ns ∈ negativeAuthority zone)
    {host : Name} : ns.RDATA ≠ .NS host := by
  obtain ⟨rr, -, eq⟩ := List.mem_filterMap.1 mem
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> simp only [Rfc2308.negativeSOA, Option.some.injEq, reduceCtorEq] at eq
  subst eq
  simp

private theorem nsdname {ns : RR} {host : Name} (h : ns.RDATA = .NS host) : NSDNAME? ns = some host := by
  obtain ⟨_, _, _, data⟩ := ns
  simp only at h
  subst h
  rfl

/-- Whatever name server the authority section names, all addresses that step 3b takes for it are added. -/
private theorem search_glue (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) :
    ∀ (aliases : Nat) (QNAME : Name),
      let found := search zones QTYPE QCLASS aliases QNAME
      ∀ ns ∈ found.Authority, ∀ host, ns.RDATA = .NS host → ∀ rr ∈ addresses zones QCLASS host,
        rr ∈ found.Additional := by
  have negative {zone : Zone} {ns : RR} {host : Name} {P : Prop} (mem : ns ∈ negativeAuthority zone)
      (data : ns.RDATA = .NS host) : P := absurd data (not_ns_of_negativeAuthority mem)
  intro aliases
  induction aliases using Nat.strongRecOn with
  | ind aliases ih =>
    intro QNAME
    simp only
    intro ns
    unfold search
    simp only
    split
    · split
      · intro named host data rr mem
        exact List.mem_flatMap.2 ⟨host, List.mem_filterMap.2 ⟨ns, named, nsdname data⟩, mem⟩
      · split
        · split
          · exact fun named => absurd named List.not_mem_nil
          · split
            · exact fun named => absurd named List.not_mem_nil
            · split
              · exact fun named => absurd named List.not_mem_nil
              · exact ih _ (by omega) _ ns
          · exact fun named => absurd named List.not_mem_nil
        split
        · exact fun named host data => negative named data
        · split
          · split
            · split
              · exact fun named => absurd named List.not_mem_nil
              · exact ih _ (by omega) _ ns
            · exact fun named => absurd named List.not_mem_nil
          · exact fun named => absurd named List.not_mem_nil
          · simp only
            split
            · exact fun named host data => negative named data
            · exact fun named => absurd named List.not_mem_nil
    · exact fun named => absurd named List.not_mem_nil

/--
3.1, 3.2: a referral has all available addresses of each name server that it names, whether in-domain or in a sibling
domain: every glue record or, by 3.3, what a zone with authority for the name of the server gives in its place. A
glue record counts as included if its address is there for the name, whatever the TTL.
-/
theorem referral_includes_glue (zones : List Zone) (query : Message) {ns rr : RR} {host : Name}
    (named : ns ∈ (algorithm zones query).Authority) (data : ns.RDATA = .NS host)
    (available : IsAvailable zones query.Question.QCLASS host rr) :
    (∃ sent ∈ (algorithm zones query).Additional, sent.NAME ≈ host ∧ sent.address? = rr.address?) ∨
      ∃ zone ∈ zones, zone.CLASS = query.Question.QCLASS ∧ Zone.IsAuthoritativeFor zone host ∧
        ∃ other ∈ zone.RRs, other.NAME ≈ host ∧ other.address?.isSome ∧
          other ∈ (algorithm zones query).Additional := by
  have name : rr.NAME ≈ host := let ⟨_, _, _, _, name, _⟩ := available; name
  unfold algorithm at named ⊢
  simp only at named ⊢
  split at named
  · cases named
  · rename_i standard
    simp only [standard, ite_false]
    have sent := search_glue _ _ _ _ _ ns named host data
    rcases mem_addresses available with ⟨kept, mem, kept_name, kept_address⟩ |
      ⟨zone, zone_mem, cls, authority, other, other_mem, at_host, address, mem⟩
    · exact .inl ⟨kept, List.mem_append_left _ (sent kept mem), Setoid.trans kept_name name, kept_address⟩
    · exact .inr ⟨zone, zone_mem, cls, authority, other, other_mem, at_host, address,
        List.mem_append_left _ (sent other mem)⟩

end DNS.RFC.Rfc9471
