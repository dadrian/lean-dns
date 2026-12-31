# Plan of the proof of `lookup_eq_addresses`

This describes the proof of the top-level statement, whose definitions are in [DNS/Host.lean](DNS/Host.lean). The
statement and the last step are in [DNS/Lookup.lean](DNS/Lookup.lean), and the lemmas are under `DNS/Lookup`. The
document began as the plan and keeps its five parts.

**State: all five parts are proved, and the theorem with them.** No declaration rests on `sorry`, and
`#print axioms DNS.lookup_eq_addresses` shows only `propext`, `Classical.choice` and `Quot.sound`. The statement is
the one that was in `DNS/Host.lean`, unchanged, and no definition, hypothesis or algorithm was changed for the proof.
The theorem moved to `DNS/Lookup.lean` because Lean needs it after its lemmas, which import `DNS/Host.lean`.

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
- A name is an alias for at most one name, up to the case of its letters (`alias_unique`), an alias has the addresses of its canonical name
  (`hasAddress_of_alias`), and a name that is no alias has the addresses in the records that its authoritative
  zone gives (`hasAddress_iff_gives`).
- `HasAddress`, `IsAlias`, `IsAuthority` and `Zone.Gives` do not depend on the case of the name.

### Part 2. The name server (proved: `DNS/Lookup/NameServer.lean`)

`search_spec`: whatever zones of a well-formed database a name server holds, steps 2 to 4 of RFC 1034, 4.3.2,
find one of four things for a name: nothing with authority (a referral, or no zone); that the authoritative
zone gives nothing (the name error); a CNAME record of the database, followed by what is found for the canonical
name (`Chain`), with a name error only if the database has nothing for the canonical name (`Missing`, RFC 6604, 3);
or exactly the records of the type that the authoritative zone gives (`DataAt`). Step 3c is
shown to compute the closest encloser and the source of synthesis of RFC 4592 (`sourceOfSynthesis_eq_some`).

### Part 3. What the resolver makes of a response (proved: `DNS/Lookup/Response.lean`)

`analyze_honest`: for `response = NameServer.algorithm zones (query SNAME STYPE n)` with STYPE one of A and AAAA,
from `search_spec` by cases on `analyze`:

- `.answer (.data rrs) _`: the addresses in `rrs` are exactly the addresses of SNAME of that type.
- `.answer .nameError _`: SNAME has no address. The name error may be that of a name that SNAME is an alias for
  (RFC 6604, 3): then the database has nothing for that name (`Missing.no_address`).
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

`lookup_sound` follows: if `lookup net limit ids choice host = some found`, then `a ∈ found ↔ db.HasAddress host a`.
Its hypotheses are `Database.WellFormed` and `Serves.only` alone.

### Part 5. Liveness (proved: `Levels`, `Referral`, `Bounds`, `Cached`, `Invariant`, `Servers`, `Liveness`)

`algorithm_live`: there is a limit from which the resolver's algorithm for the A or the AAAA records of a name does
not fail, whatever the resolver chooses.

Levels (`Levels.lean`). `Network.Reachable` is inductive, so each zone is reached within a level
(`Network.ReachableAt`): the root at every level, and a zone reached through the name server `host` at the level
above that of its parent and, if the parent has no address for `host`, of the zones on the way to `host`. A name
is *within* a level if all zones on the way to it are (`WayWithin`). All zones are within one level
(`Serves.level`), and so are the zones that a lookup needs (`Database.Needs`), which is what `algorithm_live` uses.

What a response adds (`Referral.lean`, `Bounds.lean`, `Cached.lean`). A referral holds the NS records of a cut and,
zone by zone, all the addresses that the name server has for their name servers; step 4 makes a delegation of it
exactly when the cut is closer than SLIST (`analyze_algorithm`). The records of an answer are records of the zones,
with their owners or with a name that a request can be for (`search_universe`), which makes the cache finite. The
answer for a name that is no alias is no longer than the zones (`search_plain`). An alias chain is no longer than
the number of names (`WellFormed.aliasDepth`, from `noLoop` by pigeonhole).

The invariant on the cache (`Invariant.lean`), `Inv`: the answers are true and none is an NS record; no record is
there twice, and each is one that the zones can give; an NS record among the delegations is one of a cut of a zone,
with all the NS records of that cut and an address for each of its name servers for which the zone has one; and if
the delegations have an address for a name server, they have each address that `Database.Offers` speaks of.
`request_keeps`: `request` and `ask` keep it, for every limit and choice, and for a name that is no alias a name
for which the cache has some addresses and not all afterwards (`Half`) was so before or is the name itself.

A good SLIST (`Servers.lean`). `bestServers_good`: from a cache with the invariant, for a name within level `m`,
step 2 gives an SLIST for a zone on the way to the name that has an address at which a name server works for the
zone, or the name of such a name server, which is then within a level below `m`. This needs `Cond m`: no name that
is `Half` in the cache is within a level below `m`. Two zones with a cut at the same name are one zone
(`cut_parent`).

The induction (`Liveness.lean`). `request_live`, by induction on the counter for `request` and `ask` together, at
a level `m`, given a limit that is enough at the lower levels: the request does not fail if the counter has that
limit and a measure of the request's own work. The measure counts the aliases left, the labels that the name has
more than the zone of SLIST, the weight of SLIST, in which a name server without an address counts for more
than the addresses that two requests can return, and the labels of the name that the name servers of SLIST have
not been asked for (RFC 9156). So each step lowers it: an address is tried and dropped, a name
server is replaced by its addresses or dropped, a delegation is closer to the name, an alias is one step along the
chain, an answer for a part of the name adds a label to the next query. `sure_exists` then gives a limit for every level, and the limit does not depend on the choices.

- The good entry of SLIST is never lost. An address at which a name server works for the zone gets an answer, an
  alias or a closer delegation. For a name server without an address whose requests must succeed, they do, by the
  lower levels, with the counter that is left.
- A nested request that is not needed may fail or succeed. If it fails the cache is restored, and if both succeed
  the name has all its addresses, so `Cond m` is kept in both cases.
- The step that the algorithm's author flagged: during the AAAA request for a name server `h`, the cache has the
  A records of `h` alone. This is harmless. The AAAA request is taken at the least level of `h`, and a zone that
  it needs is within that level, so it cannot have `h` as its chosen name server without glue: that would put `h`
  within a lower level.
- One case was not in the plan, and is gone since step 4c caches CNAME records alone (see the changes below): an
  alias chain received whole, with address records at its end for a name that then was `Half`.

The top-level statement follows with the level of all the zones, for the two requests of `lookup`.

## What was checked before proving

- By hand, each place where the hypotheses are used, looking for a network that meets them and on which some
  choice makes the lookup fail or return a wrong address. None was found. The attempts are the scenarios that
  part 5 answers: address records of one type cached alone, glue that leaves addresses out, circles among the
  names of name servers, name servers that hold other zones than the one they are listed for.
- By search: a version of `request` and `ask` that follows every choice (it reuses `analyze`, `bestServers` and
  the name server as they are) was run on seven small networks with wildcards, aliases across zones, circles,
  dead and lame servers and addresses of both types. With a limit of 20 and of 30 every choice gives the right
  addresses on the networks that meet the hypotheses, and on two networks that break one hypothesis each the
  search finds choices that fail. The program is not in the repository. This was evidence before the proof: the
  hypotheses of those networks were checked by hand.

## Changes to the algorithms since the proof

- The name error at the end of an alias chain (RFC 6604, 3, and RFC 2308, 2.1): the name server sets it for the
  name at which its search ends, also when CNAME records led there. This changed the third case of `search_spec`
  and the alias case of `analyze_respond`, as said above. The statement and the hypotheses did not change, and the
  later parts of the proof needed no change.

- A truncated response is ignored (RFC 1035, 7.4, and RFC 2181, 9): step 4 of the resolver takes a response with
  TC as 4d. No name server of the model sets TC, so only the case analyses of `analyze_answer` and `analyze_alias`
  got a case more.

- Only the records at SNAME are trusted (RFC 2181, 5.4.1): of an authoritative answer section, step 4 of the
  resolver returns and caches the data at SNAME, or the CNAME record at SNAME, and then asks for the canonical name
  itself. `analyze_alias` says so, and the alias case of `analyze_respond` keeps the CNAME record alone. The case
  of an alias chain received whole is gone from `request_live`, with `Leads`, `request_leads` and
  `analyze_alias_leads`: no name can get a part of its addresses from step 4c any more.

- A query is not sent again to an address that gave no response to it (RFC 9520, 3.1), and a response that does
  not match the query is as no response (RFC 5452, 9.1). `request_live` carries `Quiet`: no remembered address
  works for any zone (`request_quiet`), so the resolver never skips an address that the proof counts on.

- The query IDs are a parameter (RFC 5452, 9.2): the theorem holds for every `ids`, as for every `choice`. This
  changed its statement, on David's decision.

- A failed request for the addresses of a name server is remembered (RFC 9520, 3.2), and the server is dropped
  the next time without a try. A failure is not monotone in the cache, and a nested request can fail only for lack
  of counter, so remembering every failure would make lookups fail where the servers work. The resolver remembers
  a failure only if no counter ran out during the two requests (`State.ranOut`), and forgets all of them when the
  cache changes. `DNS/Lookup/Untainted.lean` shows that a run in which no counter ran out gives the same result
  with any larger counter (`untainted_request`). `request_live` carries `Honest`: no remembered name is one that
  the proof counts on, i.e. a server with a way at a level below the current one whose condition on the cache
  holds. `failed_entry` shows this for a new entry: were the name such a server, the request would succeed with a
  large enough counter (`Sure` at the lower level), and so, by `untainted_request`, with this one.
  `request_honest` keeps `Honest` through a run. The statement and the hypotheses did not change.

- The resolver's algorithm gives its client the records without the duplicates (RFC 2181, 5.5,
  `Rfc2181.distinct`), whatever the servers send. `algorithm_sound` goes through `distinct`, which keeps an
  address record for each address.

- A zone of which every name server was tried without a useful response is remembered (RFC 9520, 3.3), and a
  request for a name in it fails at step 2 with no query. This memory does not depend on the cache or on the
  counter: `Dead` says that each remembered zone cannot be reached at any level (`Network.ReachableAt`), so no
  name that the proof counts on is in one, and step 2 of `request_live` never takes the new branch. The resolver
  remembers a zone only while it knows that SLIST has every address at which it could reach the zone
  (`State.cut`, `wholeZone`, with the invariant `Whole`): `bestServers_whole` shows this for the SLIST of step 2,
  and `request_dead` keeps `Dead` through a run. A name server that is dropped because the request for its
  addresses failed ends the knowledge, since that failure may depend on the cache. `Honest` takes `Dead` of the
  state as a premise, and `dead_mono` shows that a run forgets no zone.

- The resolver minimises the names of its queries (RFC 9156). Step 3 sends the question of `Rfc9156.question`: the
  last labels of the name, one more than the zone of SLIST has and one more for each answer that the name servers
  of that zone gave without a referral (`SLIST.added`), with the type A, and the original question after that.
  Nothing of the response to a query for a part of the name is returned or cached, so safety, the invariant on the
  cache and the name error need only a case that changes nothing (`question_cases` in `DNS/Lookup/Names.lean`).
  For liveness, `analyze_algorithm` was already stated for any name: a name server that works for the zone of
  SLIST answers a query for a part of the name, or gives a closer delegation, which is one for the name too. That
  the part is in the zone needs the zone that `Good` and `Whole` speak of to have no more labels than the match
  count (`child_below`), which `bestServers_good` and `bestServers_whole` now give. The measure has a term more,
  `unasked`, and the limit that is enough is larger by the labels of the names. The statement and the hypotheses
  did not change.

## A weaker hypothesis since the proof

`lookup_eq_addresses` now takes `Network.ServesFor db host` in place of `Network.Serves db`: a name server that works
is asked only for the zones that a lookup of the host needs (RFC 1123, 6.1.3.7). The proof needed almost no change:
`request_live` was already stated for a set of names that is closed under aliases and whose ways are within the
level, and it used of `Serves` only that no name server holds a zone outside the database. `algorithm_live` takes
for these names those whose needs are among the needs of the host. The statement with `Network.Serves` follows
(`lookup_eq_addresses_of_serves`).

## The name error, since the proof

`DNS/Lookup/NameError.lean` shows that a lookup of a name that does not exist gives a name error (RFC 1034,
5.2.2), with the hypotheses of the top-level statement. `Database.NoName` is stated on the zone data alone: the
authoritative zone has no record at or below the name, nor at or below its source of synthesis (RFC 4592), or the
name is an alias for such a name. `dataFor_eq_none_iff` shows that this is exactly where step 3 of the name server
has no data. `request_noName` is a second safety induction: a request for
such a name returns no records, since step 4 takes none from an honest response (`analyze_noName`, from
`search_spec` and `search_noName`) and the cache has none. With `algorithm_live` the request does not fail, so
its result is the name error (`result_nameError`).

## DNAME, since the proof

RFC 6672 adds a second kind of alias. `Zone.Gives` has two forms: a record that the zone holds for the name
(`Zone.Holds`, the old definition), or the CNAME record that is synthesized for the name from a DNAME record of the
zone (`Zone.Synthesizes`). So `IsAlias`, `HasAddress`, `Needs` and the top-level statement keep their words, and
the theorem now covers aliases through DNAME records. `Database.WellFormed` has two new conditions, from RFC 6672,
2.4: no record is below the owner of a DNAME record, and a name owns at most one. With them a name gets at most
one alias (`alias_unique`), now up to the case of its letters, since the synthesized name keeps the case of the
name asked for.

- `search_spec` has a fifth case, a name that a DNAME record would make too long, for which the zones give nothing,
  and its alias case allows DNAME records before the CNAME record (`Spec`, `Chain.dname`).
- The cache invariant has a third form of record: a DNAME record of a zone of the database. Step 1 of the
  resolver makes the substitution from such a record, and `cache_alias` shows that the result is an alias of the
  database (`WellFormed.isAlias_of_redirected`).
- A chain of aliases through DNAME records is not bounded by the number of records: one DNAME record gives an
  alias to every name below its owner, and a chain without a loop can pass very many names. So the bound on a
  chain is the number of all names (`Name.all`, which is finite since a name has at most 255 octets), and the
  names that a request can be for are all names (`Database.spellings`). Nothing computes these numbers: the
  statement only says that some limit is enough.
- The name server follows at most as many aliases as it holds CNAME and DNAME records, so it may stop early on a
  long chain, with a CNAME record last. The resolver then asks for that name, as it does after every alias.
- `Database.NoName` has one more condition for a name that does not exist: no DNAME record of the zone leads from
  it to another name. A name that a DNAME record would make too long is such a name, and its lookup gives a name
  error.
- The theorems on the end of a chain of CNAME records in one response (RFC 2308, 2.1 and 3, and RFC 6604, 3) are
  now stated for a name server that holds no DNAME record. With DNAME records they are open: their proof counts
  the names that an answer passes against the CNAME records of the zones.

## The size of a message and TCP, since the proof

A name server now truncates a response that does not fit over UDP, and the resolver asks again over TCP (RFCs 6891,
7766 and 9210). The statement did not change, and the hypotheses changed in one place: a name server works
(`Network.Works`) if nothing goes wrong with a query over either transport.

- The proof does not look at a transport. `Network.send` is the exchange of the resolver with an address
  (`Resolver.exchange`): a query over UDP with an OPT record, and the same query over TCP if the response is
  truncated. `Resolver.request` and `Resolver.ask` take it as they took the network before.
- `DNS/Lookup/Transport.lean` has the two lemmas that the rest uses. `send_cases`: what the exchange gives is the
  answer of `NameServer.algorithm`, or a failure of the name server. `send_of_running`: a name server with which
  nothing goes wrong gives the answer of the algorithm. They hold for every payload size of the resolver and every
  size of a response.
- Both rest on two choices. The name server sets the TC flag whenever it leaves a record out, so a response over
  UDP without the flag is the whole response (`response_whole`). And a response of any size goes whole over TCP.
  If a name server could leave glue out of a referral without the flag, as RFC 9471, 3.2, allows for sibling
  domains, `send_cases` would be false, and `Network.Reachable` and `Database.Offers` would have to ask for more.
