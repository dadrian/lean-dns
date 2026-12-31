# Lean DNS: overview of the Lean model

The aim is a Lean model of the DNS standards that is enough to resolve a domain name to the addresses a socket
needs: NS, A, AAAA, CNAME and DNAME records, the name server's algorithm and the resolver's. DNSSEC is left out for now.

**State: the data, the messages, the two algorithms, and the proof of the top-level statement.** Names, resource
records and zones are transcribed, with what the RFCs require of the records in a zone, and so are the name
server's algorithm and the resolver's. The octets of a message are too, with compressed names, and the same octets
are proved to be at most one message. So are the ranking of received data and the forms of a negative answer, which
the two algorithms do not use yet. The top-level statement is written over the algorithms, with its hypotheses, and
is proved: none of the 774 declarations rests on `sorry`. [PROOF-PLAN.md](PROOF-PLAN.md) describes the proof. Its two
halves are `lookup_sound` in [DNS/Lookup/Safety.lean](DNS/Lookup/Safety.lean), that a lookup which does not fail
finds exactly the addresses that the zones give, and `algorithm_live` in
[DNS/Lookup/Liveness.lean](DNS/Lookup/Liveness.lean), that a lookup does not fail when the limit is large enough.

A message has a size, and the network has two transports. A name server truncates a response that does not fit in
what the resolver takes over UDP (RFC 6891), and the resolver then asks again over TCP (RFC 7766). The top-level
statement did not change for this.

`=` on names compares octets. The comparison of the DNS, which ignores the case of ASCII letters, is `≈`.

## The top-level statement

[DNS/Host.lean](DNS/Host.lean) defines what the model is meant to add up to, and [DNS/Lookup.lean](DNS/Lookup.lean)
states and proves it:

```lean
theorem lookup_eq_addresses (db : Database) (net : Network) (wf : db.WellFormed) (host : Name)
    (serves : net.ServesFor db host) :
    ∃ enough, ∀ limit ≥ enough, ∀ (ids : Rfc1034.Resolver.IDs) (choice : Rfc1034.Resolver.Choice),
      ∃ found, lookup net limit ids choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a
```

If the zones are well formed and the name servers serve them as far as the lookup needs, a lookup of a host's addresses finds exactly the
addresses that the zones give for the host, whatever the resolver chooses on the way, provided that the limit on
its work is large enough: there is a number, which does not depend on the choices or on the IDs of the queries (RFC 5452, 9.2), from which every limit is
enough. Some name servers may be broken: down, silent, failing, or without the zone they are listed for. None
gives wrong data.

- `lookup` is the resolver's algorithm (RFC 1034, 5.3.3) run for the A records and for the AAAA records, against
  name servers that answer by the name server's algorithm (RFC 1034, 4.3.2). The resolver counts its work down
  from `limit` and fails at zero (RFC 1035, 7.1), so `lookup` always ends and can be run. It minimises the names of
  its queries (RFC 9156): a name server is asked for one label more than the zone that it was found for, with the
  type A, and for the whole name with the original type only after it has answered for every part. Each query goes
  over UDP with an OPT record, which says how many octets the resolver takes there (`Network.payload`), and again
  over TCP if the response is truncated (RFC 6891; RFC 7766, 5). A name server truncates a response that has more
  octets than that, or than 512 for a query without the record. The statement holds for every payload size.
- `Database.HasAddress` says what the zones give for a host from the data alone, with no server, message or
  algorithm: delegations are followed down from the root, then aliases, and a wildcard gives its records to the
  names that it covers (RFC 4592). An alias is by a CNAME record of the zone, or by the CNAME record that RFC 6672
  synthesizes from a DNAME record of the zone, for each name below its owner (`Zone.Gives`).
- `Database.WellFormed` is the hypothesis on the zones. Glue may be any subset of a name server's addresses. Zones
  may need each other's name servers in a circle: a request for the address of a name server starts with a lower
  counter, so the requests on a circle run out. A loop of aliases is ruled out, also one through DNAME records. No
  record is below the owner of a DNAME record, and a name owns at most one (RFC 6672, 2.4).
- `Network.ServesFor` is the hypothesis on the name servers: none holds a zone that is not in the database, and for
  each zone that a lookup of the host needs (`Database.Needs`) the resolver can reach at least one that works. These
  are the zones on the way down to the host and to the names that it is an alias for, and `Network.Reachable` adds
  those on the way to a name server without glue. The name servers of the other zones may all be down (RFC 1123,
  6.1.3.7). A name server works if nothing goes wrong with a query over UDP or over TCP: one that answers over UDP
  alone does not work (RFC 9210, 3). `Network.Serves` asks this of every zone, and `lookup_eq_addresses_of_serves` is the statement with it.

The hypotheses were reasoned by hand from the texts, and that they are enough is not tested. They do not contradict
each other: [DNS/Example.lean](DNS/Example.lean) proves them of a small database with a wildcard alias and
incomplete glue, and of a network with a server that is down and one that fails. It also runs the two algorithms
there, for one host and one way of choosing, and on a second network whose zones need each other's name servers. The head of [DNS/Host.lean](DNS/Host.lean) lists what the hypotheses
require of the two algorithms, and which choices are provisional. The algorithms are written to meet them, and
the clause table of RFC 1034 records each place where that goes beyond the text of 4.3.2 and 5.3.3.

## Layout

```
DNS/
  Basic.lean          types that several documents define together
  Host.lean           ours: the definitions and hypotheses of the top-level statement
  Lookup.lean         ours: the top-level statement and its proof, from the lemmas of Lookup/
  Text.lean           ours: names written as text, for the examples of the documents
  Example.lean        ours: a database and a network that meet its hypotheses
  Lookup/             ours: the lemmas of the proof of the top-level statement, by the parts of PROOF-PLAN.md
  RFC/
    Rfc1034.lean      one module for each RFC, to follow the order of its text
    Rfc1034/
      Algorithms.lean a further part of the module, here the algorithms of the name server and the resolver
                      (Rfc1035/Message.lean is another, with the octets of a message)
      Requirements.lean  what the RFC requires of the algorithms, proved: in Rfc1034, Rfc1035, Rfc1123, Rfc2181,
                      Rfc2308, Rfc3425, Rfc4592, Rfc4697, Rfc5452, Rfc6604, Rfc6672, Rfc6891, Rfc7766, Rfc8767,
                      Rfc9156, Rfc9471 and Rfc9520
      Scenario.lean   the example zones, queries and resolution of its section 6, run through the algorithms
                      (Examples.lean in Rfc4592, Rfc4697, Rfc6672, Rfc9156 and Rfc9471 is the same for those texts, and
                      in Rfc9520 it is an example of ours)
      outline.tsv     the numbered clauses of the text, and the steps of its algorithms
      clauses.tsv     a row for each clause: its kind, the Lean names, the departure from the words, and the
                      clauses of other RFCs that amend it or that it amends
    Rfc1035.lean, Rfc1123.lean, Rfc2181.lean, Rfc2308.lean, Rfc3425.lean, Rfc3596.lean, Rfc4343.lean, Rfc4592.lean,
    Rfc4697.lean, Rfc5452.lean, Rfc6604.lean, Rfc6672.lean, Rfc6891.lean, Rfc7766.lean, Rfc8020.lean, Rfc8767.lean,
    Rfc9156.lean, Rfc9210.lean, Rfc9471.lean, Rfc9499.lean, Rfc9520.lean, Rfc9619.lean, each with its folder
tools/
  clauses.py          drafts an outline from an RFC's text, and checks a clause table
  Audit.lean          lists the declarations, and which of them rest on sorry
check.sh
```

What transcribes an RFC goes under `DNS/RFC`. What is ours, and transcribes no document, stays in `DNS`.

## How the Lean maps to the RFCs

Each RFC has a module that follows the order of its text. The comment of a definition begins with the number of
its clause (`/-- 4.3.2: … -/`), and each numbered step of an algorithm is marked by a comment (`-- 3a.`).

Each RFC also has a clause table, with a row for every numbered clause of the text. A row has a kind:

| Kind | Meaning |
|---|---|
| defined | the Lean names transcribe the clause |
| proved | the Lean names are theorems for what the clause asserts |
| required | a requirement on what the algorithms do, for which the Lean names are theorems; without a name, the Lean is written to meet it and that is not proved |
| not met | a requirement that the Lean breaks, in the way that the row gives |
| guidance | prose with nothing to define |
| elsewhere | covered by another clause or document, which the row names |
| omitted | left out, for the reason the row gives |
| pending | not transcribed yet; a name here is a placeholder |

A clause may have several rows, where parts of it are of different kinds. A requirement that the Lean is known to
break is never "pending", which would look like work that has not started.

The column `departure` records where the Lean departs from the words of the clause, or which reading was taken where
the text is unclear. The column `amendedBy` points to the clauses of later RFCs that change this one, and `amends` to
the clauses of earlier RFCs that this one changes.

`tools/clauses.py check` fails if a clause of the outline has no row, a step of a defined algorithm has no
comment, a named declaration does not exist or is of the wrong kind, a row calls a placeholder defined or proved,
or a declaration of the module is in no row. It also fails if a required row names anything but a theorem of the
RFC's `Requirements.lean`, or a link points to a clause that does not exist. The outline is drafted from the RFC Editor's text file, whose
SHA-256 heads it, and completed by hand.

## How requirements are kept track of

The behaviour of the DNS is spread over RFCs that amend each other, so an algorithm can follow its own text and
break a later one. RFC 1034, 4.3.2, does not ask for the SOA record in a negative answer, and RFC 2308, 3, does. The
top-level statement cannot show such a fault, because the resolver does not look at that record. So:

1. **Record each amendment in both tables.** The row of RFC 2308, 2.1, has `Rfc1034:4.3.2` in its column `amends`, and
   the row of RFC 1034, 4.3.2, has `Rfc2308:2.1` in its column `amendedBy`. An amendment by an RFC that is not in the
   repository is recorded in the earlier one alone. Before an algorithm is transcribed or changed, look for the later
   clauses that change each of its steps. The "Updated by" list of its RFC does not name them all.
2. **Say what is not met.** A requirement that the Lean breaks gets a row "not met" as soon as it is found, before
   it is repaired.
3. **Prove each requirement by itself.** A "must" on what the algorithms do gets a theorem of its own in
   `DNS/RFC/RfcN/Requirements.lean`, where N is the RFC that requires it, and a row "required" that names it. If the
   theorem turns out false, the row is "not met". The first are `nameError_carriesSOA` and `noData_carriesSOA` of
   RFC 2308: a negative answer of the name server carries the SOA record of the zone. `rcode_finalCycle` of RFC 6604
   is the first that repaired a row "not met": the name server gives a name error for an alias to a name that does
   not exist.

To add an RFC to the model:

1. Read it, and write its table with the links to the clauses that it amends. The rows may still be pending.
2. Commit. The check now warns of each amended clause whose row does not link back.
3. Take up the warnings: look at each amended clause and at what is transcribed from it, link back, and change a row
   to "not met" where the Lean breaks the new rule. This may give new warnings.
4. Commit, and go on until only the warnings are left that are meant to stay for now.

`check.sh` prints a line `WARN` for:

- a requirement that is not met or has no finished theorem;
- an amendment that is in only one of the two tables;
- a transcribed clause with an amendment that is pending, not met, or in an RFC that is not in the repository;
- an RFC whose text says at its head that it updates another one here, if no row amends a clause of that one. The
  numbers after "Updates:" are in the outline, in the line `# updates`. If the RFC was read and changes nothing that
  matters here, the outline says so and why: `# amends nothing in Rfc1035: REASON`.

These lines do not fail the check: they say what is true of the model and what is left to do, and a check that failed
on them would be a reason not to write them down. A link to a clause that does not exist fails.

What the check cannot see is an amendment that is in neither table, when the later RFC has another link to the same
RFC or does not name it at its head. RFC 9156 is such a one: its head says that it updates nothing, and it changes
what step 3 of the resolver sends. Nor can it tell whether a theorem says what its clause says. Both need a reader.

## RFCs that are left out

The RFC Editor lists, for each RFC, those that update it and those that it updates. In December 2026 the following
are on the lists of the RFCs here, and are not transcribed. An RFC that comes into the scope moves from this table
to `DNS/RFC`.

| RFCs | Reason |
|---|---|
| 2065, 2535, 3658, 4033, 4034, 4035 | DNSSEC is outside the scope. |
| 2672 | RFC 6672, which is transcribed, replaces it. |
| 3363 | It is about A6 records and the use of DNAME in the reverse tree, which RFC 6672, 4, allows again. Nothing here depends on where a DNAME record is used. |
| 1101, 1183, 1348, 1876 | They define or use types of records outside the scope. |
| 8482 | It is about the QTYPE `*`, which a `Question` does not have. |
| 1982, 1995, 1996, 5936, 9103 | Zone transfers are outside the scope, and nothing compares serial numbers. |
| 2136, 2137 | Zones do not change in the model. |
| 2671, 5966 | RFCs 6891 and 7766 replace them. |
| 1536 | It lists errors of implementations. RFC 9210 changes a sentence of its introduction, on TCP. |
| 2845, 8490 | TSIG and stateful operations need records or OPCODEs outside the scope. |
| 2673 | It defines binary labels, which RFC 6891 makes obsolete. |
| 5890 | Internationalized names are the concern of applications. A label here is any octets. |
| 8499 | RFC 9499 replaces it. |
| 822, 952, 1349, 5321 | They concern the parts of RFC 1123 that are not about the DNS. |

## Checking

    ./check.sh          # build, audit, clause tables
    ./check.sh texts    # also fetch each RFC and compare it with the head of its outline

This needs Lean, at the version in [lean-toolchain](lean-toolchain) and installed by
[elan](https://github.com/leanprover/elan), Python 3 and, for `texts`, curl.

To add an RFC, create `DNS/RFC/RfcN.lean`, draft its outline with `tools/clauses.py outline TEXT URL`, make its
table with `tools/clauses.py init RfcN`, and import the module in [DNS.lean](DNS.lean). Then follow the steps above.

## Credits

The layout by document, the clause tables and the two tools follow the note
[000014-standards](https://github.com/anthropics/crypto-notes/tree/main/notes/000014-standards) of
anthropics/crypto-notes, which does the same for cryptographic standards. `tools/clauses.py` and
`tools/Audit.lean` are adapted from it under the MIT License ([tools/LICENSE-crypto-notes](tools/LICENSE-crypto-notes)).
