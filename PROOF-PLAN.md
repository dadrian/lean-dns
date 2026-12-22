# Plan of the proof of `lookup_eq_addresses`

This is the plan for proving the top-level statement of [DNS/Host.lean](DNS/Host.lean). It says what is proved,
what is not, and why the remaining steps are expected to go through. The lemmas are under `DNS/Lookup`.

**State: parts 1 to 4 of five are proved. The theorem itself still rests on `sorry`.** What is proved gives the
safety half in full, as `lookup_sound`: a lookup that does not fail finds exactly the addresses that the zones
give. What is left is liveness, part 5: that a lookup does not fail when the limit is large enough. No
counterexample was found, by hand or by search (see "What was checked before proving").

## The shape of the proof

The statement has two halves, which are proved apart.

- **Safety**, for every limit and every choice: a request that does not fail returns the truth. This needs no
  hypothesis on which name servers work, only that each is honest (`Network.send`) and holds zones of the
  database (`Serves.only`).
- **Liveness**, for a limit that is large enough: the request does not fail. This is where `Network.Reachable`,
  `Database.Offers` and the counter of RFC 1035, 7.1, come in.

### Part 1. Names and zones (proved: `DNS/Lookup/Names.lean`, `DNS/Lookup/Zones.lean`)

- `IsSubdomain` is a preorder that is total on the domains of one name, and `ancestors` lists them from the name
  up to the root (`ancestors_split`, `exists_mem_ancestors`).
- The way down the delegations to a name is one line of zones. `Database.WellFormed.cut_above`: of two zones of
  which one is in the domain of the other, the upper one has a cut above the lower one. So every zone above a
  name is on the way to it (`WellFormed.reaches`), and a name has at most one authoritative zone
  (`WellFormed.authority_unique`).
- A name is an alias for at most one name (`alias_unique`), an alias has the addresses of its canonical name
  (`hasAddress_of_alias`), and a name that is no alias has the addresses in the records that its authoritative
  zone gives (`hasAddress_iff_gives`).
- `HasAddress`, `IsAlias`, `IsAuthority` and `Zone.Gives` do not depend on the case of the name.

### Part 2. The name server (proved: `DNS/Lookup/NameServer.lean`)

`search_spec`: whatever zones of a well-formed database a name server holds, steps 2 to 4 of RFC 1034, 4.3.2,
find one of four things for a name: nothing with authority (a referral, or no zone); that the authoritative
zone gives nothing (the name error); a CNAME record of the database, followed by what is found for the canonical
name (`Chain`); or exactly the records of the type that the authoritative zone gives (`DataAt`). Step 3c is
shown to compute the closest encloser and the source of synthesis of RFC 4592 (`sourceOfSynthesis_eq_some`).

### Part 3. What the resolver makes of a response (proved: `DNS/Lookup/Response.lean`)

`analyze_honest`: for `response = NameServer.algorithm zones (query SNAME STYPE n)` with STYPE one of A and AAAA,
from `search_spec` by cases on `analyze`:

- `.answer (.data rrs) _`: the addresses in `rrs` are exactly the addresses of SNAME of that type.
- `.answer .nameError _`: SNAME has no address.
- `.alias target _`: SNAME is an alias for `target`. This uses `noLoop`: no later record of the answer is at
  SNAME again.
- in both, every record to be cached is true (`CacheOK` below).
- a failure response (`Rfc1035.Failure.response`) is `.bizarre`.

### Part 4. Safety of the resolver (proved: `DNS/Lookup/Safety.lean`)

The invariant on the cache, `CacheOK answers`: each record of `answers` in the Internet class is either a CNAME
record whose owner is an alias for its target, or one of the records that the authoritative zone gives for its
owner, which is no alias, together with all the records of the same type that this zone gives for the owner.
Only `answers` matters: a wrong or missing delegation can only lead the resolver to another honest name server.

`request_safe`, by induction on the counter, for `request` and `ask` together: from a cache that is `CacheOK`,
the cache stays `CacheOK`, and a result that is not `.failure` is the truth for SNAME and STYPE (`ResultOK`).
Step 1 of the resolver is where the completeness in `CacheOK` is used.

`lookup_sound` follows: if `lookup net limit choice host = some found`, then `a ∈ found ↔ db.HasAddress host a`.
Its hypotheses are `Database.WellFormed` and `Serves.only` alone.

### Part 5. Liveness (not proved; the hard part)

Proved so far, as pieces that part 5 needs: the levels below (`DNS/Lookup/Levels.lean`: `Network.ReachableAt`,
`Serves.level`), and what a name server's referral holds and what step 4 makes of every honest response
(`DNS/Lookup/Referral.lean`: `analyze_algorithm`, with `DelegationOK` for the records of a delegation). The
invariant on the cache, the bound on the work and the induction are not written.

Levels. `Network.Reachable` is inductive, so each zone has a least level: the root has level 0, and a zone
reached through the name server `host` has a level above that of its parent and, if the parent has no address
for `host`, above those of the zones on the way to `host`. A name is *within* level `m` if all zones on the way
to it are.

The invariant on the cache, relative to a set `H` of names whose AAAA request is in progress:

- `answers` holds, for a name outside `H`, either no address or all its addresses;
- `delegations` holds the NS records of a cut all together, with an address for each name server for which the
  parent zone has one;
- for each `Offers host a`, the addresses of `host` in `delegations` are none or include `a`.

`request_live m`, by strong induction on `m`: there is a number `E m` such that every request with a counter of
at least `E m`, for a name within level `m` (with the names that it is an alias for), from a cache with the
invariant for an `H` none of whose names is within a level below `m`, does not fail, and leaves the invariant.

- The work that a request does itself is bounded without reference to nested requests: each step of `ask`
  removes an entry of SLIST, or moves to a deeper zone, or follows an alias. Entries are added only when a
  nested request for a name server returns its addresses, once for each server of SLIST. The bound is a
  function of the sizes of the zones and of SBELT, which is why "enough" does not depend on the choices.
- SLIST for a reachable zone always has the address at which its chosen name server works, or the name of that
  server with no address known. In the second case the nested requests for the name server are for a name
  within a lower level, so they succeed by induction, with the counter that is left.
- A nested request that is not needed may fail or succeed. If it fails the cache is restored, and if it succeeds
  the name is complete, so the invariant is kept in both cases.
- The step that the algorithm's author flagged: during the AAAA request for a name server `h`, the cache has the
  A records of `h` alone. This is harmless: `h` is added to `H`, and a zone that this request needs is within
  the least level `m` of `h`, so it cannot have `h` as its chosen server without glue (that would put `h` within
  a level below `m`).

The top-level statement follows with `E` at the highest level among the zones, for the two requests of `lookup`.

## What was checked before proving

- By hand, each place where the hypotheses are used, looking for a network that meets them and on which some
  choice makes the lookup fail or return a wrong address. None was found. The attempts are the scenarios that
  part 5 answers: address records of one type cached alone, glue that leaves addresses out, circles among the
  names of name servers, name servers that hold other zones than the one they are listed for.
- By search: a version of `request` and `ask` that follows every choice (it reuses `analyze`, `bestServers` and
  the name server as they are) was run on seven small networks with wildcards, aliases across zones, circles,
  dead and lame servers and addresses of both types. With a limit of 20 and of 30 every choice gives the right
  addresses on the networks that meet the hypotheses, and on two networks that break one hypothesis each the
  search finds choices that fail. The program is not in the repository. This is evidence, not proof: the
  hypotheses of those networks were checked by hand.

## Not decided here

Nothing in parts 1 to 4 needed a change to a definition, a hypothesis or an algorithm. If part 5 does, the
counterexample goes to the owner of the repository first.

Two changes to the algorithms are under discussion elsewhere (the name error at the end of an alias chain, RFC
6604, and caching only the records at SNAME in step 4c, RFC 2181, 5.4.1). The first would change the second case
of `search_spec` and the alias case of `analyze_respond`. The second would shorten `Chain.cacheOK` and change the
alias case of `request_safe`. Neither changes the plan.
