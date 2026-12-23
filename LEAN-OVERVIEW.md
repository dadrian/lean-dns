# Lean DNS: overview of the Lean model

The aim is a Lean model of the DNS standards that is enough to resolve a domain name to the addresses a socket
needs: NS, A, AAAA and CNAME records, the name server's algorithm and the resolver's. DNSSEC is left out for now.

**State: the data, the messages, the two algorithms, and the proof of the top-level statement.** Names, resource
records and zones are transcribed, with what the RFCs require of the records in a zone, and so are the name
server's algorithm and the resolver's. The octets of a message are too, with compressed names, and the same octets
are proved to be at most one message. So are the ranking of received data and the forms of a negative answer, which
the two algorithms do not use yet. The top-level statement is written over the algorithms, with its hypotheses, and
is proved: none of the 407 declarations rests on `sorry`. [PROOF-PLAN.md](PROOF-PLAN.md) describes the proof. Its two
halves are `lookup_sound` in [DNS/Lookup/Safety.lean](DNS/Lookup/Safety.lean), that a lookup which does not fail
finds exactly the addresses that the zones give, and `algorithm_live` in
[DNS/Lookup/Liveness.lean](DNS/Lookup/Liveness.lean), that a lookup does not fail when the limit is large enough.

`=` on names compares octets. The comparison of the DNS, which ignores the case of ASCII letters, is `≈`.

## The top-level statement

[DNS/Host.lean](DNS/Host.lean) defines what the model is meant to add up to, and [DNS/Lookup.lean](DNS/Lookup.lean)
states and proves it:

```lean
theorem lookup_eq_addresses (db : Database) (net : Network) (wf : db.WellFormed) (serves : net.Serves db)
    (host : Name) :
    ∃ enough, ∀ limit ≥ enough, ∀ choice : Rfc1034.Resolver.Choice,
      ∃ found, lookup net limit choice host = some found ∧ ∀ a, a ∈ found ↔ db.HasAddress host a
```

If the zones are well formed and the name servers serve them, a lookup of a host's addresses finds exactly the
addresses that the zones give for the host, whatever the resolver chooses on the way, provided that the limit on
its work is large enough: there is a number, which does not depend on the choices, from which every limit is
enough. Some name servers may be broken: down, silent, failing, or without the zone they are listed for. None
gives wrong data.

- `lookup` is the resolver's algorithm (RFC 1034, 5.3.3) run for the A records and for the AAAA records, against
  name servers that answer by the name server's algorithm (RFC 1034, 4.3.2). The resolver counts its work down
  from `limit` and fails at zero (RFC 1035, 7.1), so `lookup` always ends and can be run.
- `Database.HasAddress` says what the zones give for a host from the data alone, with no server, message or
  algorithm: delegations are followed down from the root, then aliases, and a wildcard gives its records to the
  names that it covers (RFC 4592).
- `Database.WellFormed` is the hypothesis on the zones. Glue may be any subset of a name server's addresses. Zones
  may need each other's name servers in a circle: a request for the address of a name server starts with a lower
  counter, so the requests on a circle run out. A loop of aliases is ruled out.
- `Network.Serves` is the hypothesis on the name servers: none holds a zone that is not in the database, and for
  each zone the resolver can reach at least one that works.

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
  Example.lean        ours: a database and a network that meet its hypotheses
  Lookup/             ours: the lemmas of the proof of the top-level statement, by the parts of PROOF-PLAN.md
  RFC/
    Rfc1034.lean      one module for each RFC, to follow the order of its text
    Rfc1034/
      Algorithms.lean a further part of the module, here the algorithms of the name server and the resolver
                      (Rfc1035/Message.lean is another, with the octets of a message)
      outline.tsv     the numbered clauses of the text, and the steps of its algorithms
      clauses.tsv     a row for each clause: its kind, the Lean names, the departure from the words
    Rfc1035.lean, Rfc2181.lean, Rfc2308.lean, Rfc3596.lean, Rfc4343.lean, Rfc4592.lean, Rfc8020.lean, each with its folder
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
| guidance | prose with nothing to define |
| elsewhere | covered by another clause or document, which the row names |
| omitted | left out, for the reason the row gives |
| pending | not transcribed yet; a name here is a placeholder |

The last column records where the Lean departs from the words of the clause, or which reading was taken where
the text is unclear.

`tools/clauses.py check` fails if a clause of the outline has no row, a step of a defined algorithm has no
comment, a named declaration does not exist or is of the wrong kind, a row calls a placeholder defined or proved,
or a declaration of the module is in no row. The outline is drafted from the RFC Editor's text file, whose
SHA-256 heads it, and completed by hand.

## Checking

    ./check.sh          # build, audit, clause tables
    ./check.sh texts    # also fetch each RFC and compare it with the hash in its outline

This needs Lean, at the version in [lean-toolchain](lean-toolchain) and installed by
[elan](https://github.com/leanprover/elan), Python 3 and, for `texts`, curl.

To add an RFC, create `DNS/RFC/RfcN.lean`, draft its outline with `tools/clauses.py outline TEXT URL`, make its
table with `tools/clauses.py init RfcN`, and import the module in [DNS.lean](DNS.lean).

## Credits

The layout by document, the clause tables and the two tools follow the note
[000014-standards](https://github.com/anthropics/crypto-notes/tree/main/notes/000014-standards) of
anthropics/crypto-notes, which does the same for cryptographic standards. `tools/clauses.py` and
`tools/Audit.lean` are adapted from it under the MIT License ([tools/LICENSE-crypto-notes](tools/LICENSE-crypto-notes)).
