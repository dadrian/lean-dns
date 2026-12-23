#!/usr/bin/env python3
"""clauses.py outline TEXT URL   prints the numbered clauses of an RFC: a draft of DNS/RFC/DOC/outline.tsv, which is
                              completed by hand (the steps of an algorithm go in its second column)
clauses.py updates TEXT       prints the line of the outline that says which RFCs the text updates, by its own head
clauses.py init DOC           prints a clause table with a pending row for each clause of DOC's outline
clauses.py check DOC < AUDIT  checks DOC's clauses.tsv against its outline, the Lean source and Audit.lean's list.
                              A line that begins with WARN is about the RFCs and not a fault of the table: a
                              requirement that is not met or not proved, or an amendment that is not transcribed or
                              not recorded

Adapted from tools/clauses.py of the note 000014-standards in https://github.com/anthropics/crypto-notes
(MIT License, Copyright (c) 2026 Anthropic PBC; see tools/LICENSE-crypto-notes)."""
import csv, hashlib, os, re, sys

RFC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "DNS", "RFC")
ID = r"(?:\d+|[A-Z])(?:\.\d+)*"
# A heading starts its line: "3.1. Name space", "3.1.  Name space", "2.1 AAAA record type", "2.1 - Name Error".
HEADING = rf"(?:Appendix )?({ID})[.:]?  ?(?:- )?[A-Z\"].*"
KINDS = ("defined", "proved", "required", "not met", "guidance", "elsewhere", "omitted", "pending")

def updates(path):
    """The line for the outline with the numbers after "Updates:" at the head of the text."""
    # The authors are to the right of the list, which goes on in the next line after a comma.
    head = [re.split(r" {3,}", l.strip())[0] for l in open(path, encoding="utf-8").read().splitlines()[:40]]
    found = ""
    for line in head:
        if line.startswith("Updates:") or found.endswith(","):
            found += " " + line
    print("# updates " + (" ".join(re.findall(r"\d+", found)) or "none"))

def outline(path, url):
    data = open(path, "rb").read()
    print(f"# {url} sha256 {hashlib.sha256(data).hexdigest()}")
    updates(path)
    clauses = []
    for line in data.decode().splitlines():
        m = re.fullmatch(HEADING, line.rstrip())
        # A line of the table of contents has leaders, and a single letter is no appendix without the word.
        if m and not re.search(r"\.{3,}", line) and (m[1][0].isdigit() or line.startswith("Appendix")):
            if m[1] not in clauses:
                clauses.append(m[1])
    for clause in clauses:
        print(f"{clause}\t")

def listed(doc):
    return [l.rstrip("\n").split("\t") for l in open(f"{RFC}/{doc}/outline.tsv") if l[0] != "#"]

def table(doc):
    """The rows of DOC's clause table. A row may end before the last two columns, which few rows need."""
    lines = open(f"{RFC}/{doc}/clauses.tsv")
    return list(csv.DictReader(lines, delimiter="\t", quoting=csv.QUOTE_NONE, restval=""))

def links(doc, column):
    """The pairs of a clause of DOC and a clause that COLUMN, which is amendedBy or amends, points to."""
    return [(r["clause"], to) for r in table(doc) for to in r[column].split()]

def amendments(doc):
    """The faults and the warnings about the links between DOC's clauses and those of other RFCs, and about the RFCs
    that DOC's text says it updates. An amendment belongs in the tables of both RFCs, and one that is in a single table
    gives a warning, so that the links of a new RFC can be written before the rows that they point to are looked at."""
    faults, warnings = [], []
    kinds = {}
    for r in table(doc):
        kinds.setdefault(r["clause"], []).append(r["kind"])
    for column, other, says in (("amendedBy", "amends", "amended by"), ("amends", "amendedBy", "amends")):
        absent = {}
        for clause, to in links(doc, column):
            m = re.fullmatch(rf"(Rfc(\d+)):({ID})", to)
            if not m:
                faults.append(f"{clause}: {says} {to}, which is not of the form Rfc2308:3")
            elif (int(m[2]) <= int(doc[3:])) if column == "amendedBy" else (int(m[2]) >= int(doc[3:])):
                faults.append(f"{clause}: {says} {to}, which is not {'a later' if other == 'amends' else 'an earlier'}"
                              " RFC")
            elif not os.path.isdir(f"{RFC}/{m[1]}"):
                absent.setdefault(clause, []).append(to)
            elif m[3] not in [c for c, _ in listed(m[1])]:
                faults.append(f"{clause}: {says} {to}, which is not in the outline of {m[1]}")
            else:
                if (m[3], f"{doc}:{clause}") not in links(m[1], other):
                    warnings.append(f"{clause}: {says} {to}, whose row does not have {doc}:{clause} in the column "
                                    f"{other}")
                # Nothing rests on the amended clause as long as it is not transcribed itself.
                if column == "amendedBy" and set(kinds[clause]) != {"pending"}:
                    theirs = [r["kind"] for r in table(m[1]) if r["clause"] == m[3]]
                    warnings += [f"{clause}: amended by {to}, which is {k}" for k in ("not met", "pending")
                                 if k in theirs]
        warnings += [f"{c}: {says} {' '.join(to)}, not in the repository" for c, to in absent.items()]
    # The head of the outline has the RFCs that the text updates, and those of them that were checked in vain.
    head = [l.rstrip("\n") for l in open(f"{RFC}/{doc}/outline.tsv") if l[0] == "#"]
    updated = [l.split()[2:] for l in head if l.startswith("# updates ")]
    if len(updated) != 1:
        faults.append("the outline has no line \"# updates\", which clauses.py updates prints")
    updated = [f"Rfc{n}" for line in updated for n in line if n != "none"]
    amended = {to.split(":")[0] for _, to in links(doc, "amends")}
    checked = set()
    for line in head:
        if line.startswith("# amends nothing"):
            m = re.fullmatch(r"# amends nothing in (Rfc\d+): *(.*)", line)
            if not m or not m[2]:
                faults.append(f"{line[2:]}: not of the form \"amends nothing in Rfc1034: REASON\"")
            elif m[1] not in updated or m[1] in amended:
                faults.append(f"{line[2:]}: the text does not update {m[1]}, or a row amends it")
            else:
                checked.add(m[1])
    warnings += [f"updates {other}, and no row says which clause of it is amended" for other in updated
                 if os.path.isdir(f"{RFC}/{other}") and other not in amended | checked]
    return faults, warnings

def init(doc):
    print("clause\tkind\tleanNames\tdeparture\tamendedBy\tamends")
    for clause, _ in listed(doc):
        print(f"{clause}\tpending\t\t")

def check(doc):
    faults, warnings = [], []
    # A line of the audit: kind, name, module, whether it rests on sorry, operations that give a default.
    names = {r[1]: r for r in csv.reader(sys.stdin, delimiter="\t")}
    rows = table(doc)
    outline = listed(doc)
    # A document's module may have parts in its folder, such as DNS/RFC/Rfc1034/Algorithms.lean.
    parts = sorted(f for f in os.listdir(f"{RFC}/{doc}") if f.endswith(".lean"))
    source = "\n".join(open(path).read() for path in [f"{RFC}/{doc}.lean"] + [f"{RFC}/{doc}/{f}" for f in parts])
    # What the RFC requires of the algorithms is proved in a part of its own.
    requirements = f"DNS.RFC.{doc}.Requirements"
    modules = [f"DNS.RFC.{doc}"] + [f"DNS.RFC.{doc}.{f[:-5]}" for f in parts]
    for clause, steps in outline:
        # A clause numbered n follows one numbered n - 1, and a subsection follows its section.
        if m := re.fullmatch(r"(.*?)(\d+)", clause):
            before = m[1] + str(int(m[2]) - 1) if int(m[2]) > 1 else m[1].rstrip(".")
            if before and before not in [c for c, _ in outline]:
                faults.append(f"{before}: not in the outline, which has {clause}")
        if not any(r["clause"] == clause for r in rows):
            faults.append(f"{clause}: no row")
        if any(r["clause"] == clause and r["kind"] == "defined" for r in rows):
            # The steps are comments such as "-- 3a., 3b." under docstrings that begin with the clause.
            text = "".join(re.findall(rf"/--\s+{re.escape(clause)}(?!\w|\.\w).*?(?=\n/-|\Z)", source, re.S))
            marked = " ".join(re.findall(r"(?:^| )-- ((?:\w+\.,? ?)+)", text, re.M)).replace(",", "").split()
            whole = [s for s in steps.split() if s + "a" not in steps.split()]
            faults += [f"{clause}: no step {s}" for s in whole if s + "." not in marked]
    named, proved = set(), set()
    for r in rows:
        clause, kind, departure = r["clause"], r["kind"], r["departure"]
        # A name is the document's own, or that of a type that the documents share.
        these = [f"DNS.RFC.{doc}.{n}" if f"DNS.RFC.{doc}.{n}" in names or f"DNS.{n}" not in names else f"DNS.{n}"
                 for n in r["leanNames"].split()]
        named.update(these)
        if clause not in [c for c, _ in outline]:
            faults.append(f"{clause}: not in the outline")
        if kind not in KINDS:
            faults.append(f"{clause}: kind {kind}")
        if kind in ("defined", "proved") and not these:
            faults.append(f"{clause}: a row of kind {kind} names what is defined or proved")
        if kind in ("guidance", "elsewhere", "omitted") and these:
            faults.append(f"{clause}: names belong to the kinds defined, proved, required, not met and pending")
        if kind in ("elsewhere", "omitted", "not met") and not departure:
            faults.append(f"{clause}: no place or reason")
        if None in r:
            faults.append(f"{clause}: more columns than the head of the table")
        if kind == "not met":
            warnings.append(f"{clause}: not met: {departure}")
        if kind == "required" and not these:
            if departure:
                warnings.append(f"{clause}: required, without a theorem: {departure}")
            else:
                faults.append(f"{clause}: neither a theorem nor what is required")
        for n in these:
            if n not in names:
                faults.append(f"{clause}: {n} does not exist")
            elif kind in ("pending", "not met"):
                pass  # a placeholder, or what breaks the requirement, of either kind
            elif kind == "required":
                proved.add(n)
                if names[n][0] != "theorem" or names[n][2] != requirements:
                    faults.append(f"{clause}: {n} is not a theorem of {requirements}")
                elif names[n][3]:
                    warnings.append(f"{clause}: required, and {n} rests on sorry")
            elif names[n][3]:
                faults.append(f"{clause}: {n} rests on sorry, so the row is pending")
            elif kind == "proved" and names[n][0] != "theorem" and names[n][2] in modules:
                faults.append(f"{clause}: {n} is a definition")
            elif kind == "defined" and names[n][0] != "definition":
                faults.append(f"{clause}: {n} is a theorem")
            elif kind == "defined" and names[n][4] and not departure:
                faults.append(f"{clause}: {n} has a default ({names[n][4]}) and the row does not say why it is safe")
    for kind, n, module, *_ in names.values():
        if module in modules and n not in named:
            faults.append(f"{n}: in no row")
        elif module == requirements and kind == "theorem" and n not in proved:
            faults.append(f"{n}: a theorem of {requirements}, in no row of the kind required")
    more_faults, more_warnings = amendments(doc)
    faults += more_faults
    warnings += more_warnings
    count = {k: sum(r["kind"] == k for r in rows) for k in KINDS}
    print("".join(f"WARN {doc} {w}\n" for w in warnings), end="")
    print("\n".join(faults) or f"{doc}: {len(outline)} clauses, {len(rows)} rows ("
          + ", ".join(f"{v} {k}" for k, v in count.items() if v) + f"), {len(named)} names")
    sys.exit(bool(faults))

if __name__ == "__main__":
    {"outline": outline, "updates": updates, "init": init, "check": check}[sys.argv[1]](*sys.argv[2:])
