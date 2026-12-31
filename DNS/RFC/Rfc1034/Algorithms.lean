import DNS.RFC.Rfc2308
import DNS.RFC.Rfc4592
import DNS.RFC.Rfc6672
import DNS.RFC.Rfc7766
import DNS.RFC.Rfc9156

/-!
# RFC 1034: the algorithms of the name server (4.3.2) and of the resolver (5.3.3)

This file is part of the module of RFC 1034, and its clauses are in the same table. It is apart from
`DNS/RFC/Rfc1034.lean` because step 3 of the name server's algorithm is transcribed as RFC 4592 clarifies it, with
the definitions of that document.

The name server gives no recursive service and has no cache. The resolver starts from an empty cache, and no time
passes during a request. Its work on a request is limited by a counter, as RFC 1035, 7.1, requires. Its queries ask
for no more of a name than the name server needs (RFC 9156). Both algorithms are as RFC 6672, 3.2 and 3.4.1, revise
them for DNAME records. Where the text leaves something open, or the top-level
statement in `DNS/Host.lean` needs more than the text says, the clause table records the departure.
-/
namespace DNS.RFC.Rfc1034
open Rfc4592

/-- 4.3.2: the name of the server in an NS record, for the addresses that step 3b adds, and `none` for another type. -/
def NSDNAME? : RR → Option Name
  | ⟨_, _, _, .NS host⟩ => some host
  | _ => none

/-- 4.3.2: the canonical name in a CNAME record, to which step 3a changes QNAME, and `none` for another type. -/
def CNAME? : RR → Option Name
  | ⟨_, _, _, .CNAME target⟩ => some target
  | _ => none

/-! ## The name server -/

namespace NameServer

/-- 4.3.2: what the steps 2 to 4 put in the response. -/
structure Found where
  /-- The matching ended in the node or in its absence, within the authoritative data of a zone (steps 3a, 3c). -/
  authoritative : Bool := false
  /-- An authoritative name error is set (step 3c). -/
  nameError : Bool := false
  /-- The substitution by a DNAME record would overflow the legal size of a domain name (step 3c; RFC 6672, 3.2). -/
  tooLong : Bool := false
  Answer : List RR := []
  Authority : List RR := []
  Additional : List RR := []

/--
4.3.2: the zone which is the nearest ancestor to QNAME, among the zones of the class that the name server holds
(step 2).
-/
def nearestZone (zones : List Zone) (QCLASS : CLASS) (QNAME : Name) : Option Zone :=
  (ancestors QNAME).findSome? fun name => zones.find? fun zone => zone.CLASS = QCLASS ∧ zone.origin ≈ name

/--
4.3.2: address records without those that repeat an earlier one: a record with the name and address of an earlier
record is left out, whatever its TTL. A name server may hold the same glue in two zones, and a response has a
record only once (RFC 2181, 5.5).
-/
def once : List RR → List RR
  | [] => []
  | rr :: rest => rr :: (once rest).filter fun other => ¬ (other.NAME ≈ rr.NAME ∧ other.address? = rr.address?)

/--
4.3.2: the addresses that are available for a name server, for the additional section (steps 3b and 6): those in
the authoritative data of a zone that the name server holds or, if there are none, the glue. Each address is there
once (RFC 2181, 5.5), with the TTL of the first zone that has it.
-/
def addresses (zones : List Zone) (QCLASS : CLASS) (host : Name) : List RR :=
  let held (zone : Zone) := zone.RRs.filter fun rr => zone.CLASS = QCLASS ∧ rr.NAME ≈ host ∧ rr.address?.isSome
  let authoritative := zones.flatMap fun zone => if Zone.IsAuthoritativeFor zone host then held zone else []
  once (if authoritative.isEmpty then zones.flatMap held else authoritative)

/--
4.3.2: the SOA record of the zone, for the authority section of a response which says that the name does not
exist or has no data of the type. RFC 2308, 3, requires it there, with the TTL of a negative answer.
-/
def negativeAuthority (zone : Zone) : List RR :=
  (zone.RRs.filter fun rr => rr.NAME ≈ zone.origin).filterMap Rfc2308.negativeSOA

/--
4.3.2: the source of synthesis for a QNAME that does not exist in the zone, as the labels of its name after case
folding: the asterisk label below the closest encloser (RFC 4592, 3.3.1). It is `none` if no name at or above
QNAME exists in the zone, which is the case only when the zone has no records.
-/
def sourceOfSynthesis (zone : Zone) (QNAME : Name) : Option (List (List UInt8)) :=
  ((ancestors QNAME).find? fun name => Zone.Exists zone name).map fun encloser =>
    Rfc4343.foldLabel asterisk :: Rfc4343.foldName encloser

/--
4.3.2, as RFC 6672, 3.2, revises step 3c: the DNAME record at the last label matched, for a QNAME that does not
exist in the zone. The last label matched is the closest encloser of RFC 4592, 3.3.1. The search for it need not go
on above the first name that exists: nothing exists below the owner of a DNAME record (RFC 6672, 2.4).
-/
def redirection (zone : Zone) (QNAME : Name) : Option RR :=
  if Zone.Exists zone QNAME then none
  else ((ancestors QNAME).find? fun name => Zone.Exists zone name).bind fun encloser =>
    zone.RRs.find? fun rr => rr.TYPE = .DNAME ∧ rr.NAME ≈ encloser

/--
4.3.2: the number of CNAME records that the name server may follow for one query: as many as it holds CNAME and
DNAME records. The text has no limit, and RFC 6672, 2.2, asks a server to be cautious in devoting resources to a
query.
-/
def aliasLimit (zones : List Zone) : Nat :=
  (zones.flatMap (·.RRs)).countP fun rr => rr.TYPE = .CNAME ∨ rr.TYPE = .DNAME

/--
4.3.2: steps 2 to 4 of the algorithm, for the QNAME of the query or for a name that it has reached by a CNAME
record. `aliases` is the number of CNAME records that the name server may still follow.

Step 3 is taken as RFC 4592, 3.2 and 3.3, clarify it. The matching ends in exactly one of the three parts and does
not depend on QTYPE. The node of part a is a name that exists in the zone, so it may own no record. Part c looks
for records only at the source of synthesis, and it follows a CNAME record there as part a does (RFC 4592, 3.3.3).

The name error of part c is set for the name at which the search ends, also when CNAME records led to it: the
RCODE of the response is that of the last round (RFC 6604, 3, and the example of RFC 2308, 2.1). The text of step
3c sets it only if the name is the original QNAME.

Step 3c is also as RFC 6672, 3.2, revises it: if QNAME does not exist and the last label matched has a DNAME
record, the record is copied, with the CNAME record that is synthesized from it (RFC 6672, 3.1), and the search
goes on with the name to which the DNAME record redirects QNAME. This comes before the look for the "*" label. If
that name would be too long, the search ends, for the RCODE YXDOMAIN.

The text has no end for a loop of aliases. Here the search stops where the CNAME records come back to a name that
it has been at, and the answer has each record of the loop once (RFC 2181, 5.5). It also stops where it comes back
to a DNAME record that it has used, so that the answer has no DNAME record twice: the rest is for the resolver to
ask for.
-/
def search (zones : List Zone) (QTYPE : TYPE) (QCLASS : CLASS) (aliases : Nat) (QNAME : Name) : Found :=
  -- 2.
  match nearestZone zones QCLASS QNAME with
  | some zone =>
    -- 3b. The first cut on the way down from the top of the zone to QNAME, if there is one.
    match (ancestors QNAME).reverse.find? fun name => Zone.IsCut zone name with
    | some cut =>
      let NS := zone.RRs.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ cut
      -- 4. There is no cache, so step 4 adds nothing to the referral.
      { Authority := NS, Additional := (NS.filterMap NSDNAME?).flatMap (addresses zones QCLASS) }
    | none =>
      -- 3c. A match is impossible, and the last label matched has a DNAME record (RFC 6672, 3.2).
      match redirection zone QNAME with
      | some dname =>
        match Rfc6672.redirected QNAME dname, aliases with
        -- 3c. The substitution would overflow the legal size for a domain name: YXDOMAIN, with the DNAME record.
        | none, _ => { authoritative := true, tooLong := true, Answer := [dname] }
        -- 3c. Copy the DNAME record, synthesize a CNAME record, perform the substitution and go back to step 1.
        | some target, aliases + 1 =>
          let alias := Rfc6672.synthesize dname QNAME target
          -- A query for the CNAME record itself is answered with the synthesized one (RFC 6672, 3.1).
          if QTYPE = .CNAME then { authoritative := true, Answer := [dname, alias] }
          else
            let rest := search zones QTYPE QCLASS aliases target
            -- The rest comes back to this name, or to this DNAME record: the answer ends before that.
            let again := fun (rr : RR) => rr.NAME ≈ QNAME ∨ (rr.TYPE = .DNAME ∧ rr.NAME ≈ dname.NAME)
            if rest.Answer.any fun rr => again rr then
              { authoritative := true
                Answer := dname :: alias :: rest.Answer.takeWhile fun rr => ¬ again rr }
            -- The RCODE is that of the last round (RFC 6604, 3).
            else { rest with authoritative := true, Answer := dname :: alias :: rest.Answer }
        | some target, 0 => { authoritative := true, Answer := [dname, Rfc6672.synthesize dname QNAME target] }
      | none =>
      let data : Option (List RR) :=
        -- 3a. The whole of QNAME is matched: the data is the records at the node.
        if Zone.Exists zone QNAME then
          some (zone.RRs.filter fun rr => rr.NAME ≈ QNAME)
        -- 3c. A match is impossible: the data is the records at the source of synthesis, with QNAME as owner.
        else
          (sourceOfSynthesis zone QNAME).bind fun source =>
            if zone.RRs.any fun rr => source <:+ Rfc4343.foldName rr.NAME then
              some ((zone.RRs.filter fun rr => Rfc4343.foldName rr.NAME = source).map ({ · with NAME := QNAME }))
            else none
      match data with
      -- 3c. The "*" label does not exist: a name error, also for a name that a CNAME led to (RFC 6604, 3).
      | none => { authoritative := true, nameError := true, Authority := negativeAuthority zone }
      | some data =>
        -- 3a., 3c. If the data is a CNAME, and QTYPE doesn't match CNAME, copy it and go back to step 1.
        match if QTYPE = .CNAME then none else data.find? (·.TYPE = .CNAME), aliases with
        | some alias, aliases + 1 =>
          match CNAME? alias with
          | some target =>
            let rest := search zones QTYPE QCLASS aliases target
            -- A loop of aliases: the rest comes back to this name. The answer ends before the first record that
            -- is at this name again, so each CNAME record of the loop is there once (RFC 2181, 5.5).
            if rest.Answer.any fun rr => rr.NAME ≈ alias.NAME then
              { authoritative := true, Answer := alias :: rest.Answer.takeWhile fun rr => ¬ rr.NAME ≈ alias.NAME }
            -- The RCODE is that of the last round (RFC 6604, 3), so a name error of the rest stays.
            else { rest with authoritative := true, Answer := alias :: rest.Answer }
          | none => { authoritative := true, Answer := [alias] }
        | some alias, 0 => { authoritative := true, Answer := [alias] }
        -- 3a., 3c. Otherwise, copy all RRs which match QTYPE.
        | none, _ =>
          let Answer := data.filter (·.TYPE = QTYPE)
          { authoritative := true, Answer, Authority := if Answer.isEmpty then negativeAuthority zone else [] }
  -- 4. No zone is an ancestor of QNAME. There is no cache, so nothing is found.
  | none => {}

/--
4.3.2: the algorithm by which a name server that holds `zones` answers `query`. The name server gives no recursive
service and has no cache.
-/
def algorithm (zones : List Zone) (query : Message) : Message :=
  let question := query.Question
  -- 1., 5. Recursive service is not available, so the algorithm goes to step 2 and never to step 5.
  let header := { query.Header with QR := true, AA := false, TC := false, RA := false, RCODE := .NoError }
  if query.Header.OPCODE ≠ .QUERY then
    { Header := { header with RCODE := .NotImplemented }, Question := question,
      Answer := [], Authority := [], Additional := [] }
  else
    -- The name server follows at most as many CNAME records as it holds CNAME and DNAME records. The search stops
    -- at a loop before that.
    let found := search zones question.QTYPE question.QCLASS (aliasLimit zones) question.QNAME
    -- 6. The addresses of the name servers that the answer section names.
    let more := ((found.Answer.filterMap NSDNAME?).flatMap (addresses zones question.QCLASS))
    -- The RCODE is YXDOMAIN if a DNAME record would make a name too long (RFC 6672, 2.2).
    let RCODE := if found.nameError then .NameError else if found.tooLong then .YXDomain else .NoError
    { Header := { header with AA := found.authoritative, RCODE }
      Question := question
      Answer := found.Answer
      Authority := found.Authority
      Additional := found.Additional ++ more }

/--
4.3.2: the response that the name server sends to `query` over a transport. It is that of `algorithm`, with what
two later documents add.

A query with an OPT record gets a response with one, and a query without gets one without (RFC 6891, 6.1.1 and 7).
A query whose OPT record has a version that the name server does not implement, which is any but 0, gets BADVERS
(RFC 6891, 6.1.3).

Over TCP the response is sent whole. Over UDP it is sent whole if it fits within the payload size of the query's
OPT record, or within 512 octets for a query without one. If not, the name server sends the header with the TC flag
set, the question and its OPT record (RFC 7766, 4; RFC 6891, 7).
-/
def response (zones : List Zone) (transport : Rfc7766.Transport) (query : Message) : Message :=
  let whole : Message :=
    match query.OPT with
    | none => algorithm zones query
    | some opt =>
      if Rfc6891.IsVersion0 opt then
        { algorithm zones query with OPT := some (Rfc6891.opt Rfc6891.responderPayload) }
      else Rfc6891.badVersion query
  Rfc7766.sent transport query.OPT whole

end NameServer

/-! ## The resolver -/

namespace Resolver

/--
5.3.3: what the algorithm leaves to the resolver: which address of the servers it knows to ask next, or which
server without a known address to look for. The resolver numbers its choices from zero, and at choice `n` among
`k` things it takes the one of index `choice n % k`.
-/
abbrev Choice : Type := Nat → Nat

/--
5.3.3: the IDs of the queries that the resolver sends, which the algorithm leaves open too: the query that is sent
as choice `n` has the ID `ids n`. The resolver does not compute them, so nothing about them can be foreseen from
the algorithm, as RFC 5452, 9.2, requires of an ID.
-/
abbrev IDs : Type := Nat → BitVec 16

/--
5.3.2: CACHE, which stores the results from previous responses. The two parts differ in how far they are trusted
(RFC 2181, 5.4.1): only the first may answer a request.
-/
structure CACHE where
  /-- The records of the answer sections of authoritative responses. -/
  answers : List RR := []
  /-- The NS records of delegations, and the address records that came with them. -/
  delegations : List RR := []

/-- 5.3.2: the cache with more records. A record that is there already is not added again. -/
def CACHE.add (cached more : List RR) : List RR :=
  more.foldl (fun cached rr => if rr ∈ cached then cached else cached ++ [rr]) cached

/-- 5.3.2: what the resolver has in SLIST for one name server. -/
inductive SLIST.Entry where
  /-- A known address of a name server, which has not been tried. -/
  | address (address : Address)
  /-- The name of a name server for which no address is known. -/
  | server (NSDNAME : Name)
deriving DecidableEq, Repr

/--
5.3.2: SLIST, which describes the name servers and the zone which the resolver is currently trying to query.
-/
structure SLIST where
  /--
  The match count: the number of labels of the zone, all of which SNAME has in common with it, or -1 if the name
  servers are those of SBELT.
  -/
  count : Int
  entries : List SLIST.Entry
  /--
  The number of queries for a part of SNAME that the name servers of this zone answered without a referral: each
  adds a label to the name that the next query asks for (RFC 9156, 3, step 4).
  -/
  added : Nat := 0

/-- 5.3.2: the state of a request in progress, beside SNAME, STYPE and SLIST. -/
structure State where
  CACHE : Resolver.CACHE := {}
  /-- The number of choices made so far. -/
  choices : Nat := 0
  /--
  The addresses that gave no response, each with the name and type of the query: such a query is not sent to the
  address again during the request (RFC 9520, 3.1).
  -/
  silent : List (Address × Name × TYPE) := []
  /--
  The name servers for which the requests for their addresses failed (RFC 9520, 3.2), since the cache last
  changed: with other records in the cache such a request may not fail.
  -/
  failed : List Name := []
  /-- The counter of a request ran out, so a failure since then may be for lack of work and is not remembered. -/
  ranOut : Bool := false
  /--
  The zones whose name servers were all tried without a useful response (RFC 9520, 3.3): a request for a name in
  such a zone fails without a query, also to the servers of the parent zone.
  -/
  dead : List Name := []
  /--
  The zone of the name servers in SLIST, while the resolver knows that it tries every one of them: it is `none`
  once a name server was dropped because its addresses were not found, or if SLIST may lack an address.
  -/
  cut : Option Name := none

/-- 5.3.3: what a request returns to the client. -/
inductive Result where
  /-- The records that answer the request. There are none if the name exists and has no data of the type. -/
  | data (rrs : List RR)
  /-- The name does not exist. -/
  | nameError
  /--
  A temporary failure (5.2.3): no name server that the resolver could ask gave a response that it could use, or
  the work on the request reached its limit.
  -/
  | failure
deriving DecidableEq, Repr

/--
5.3.3: the best servers to ask for SNAME, from the cache: the name servers of the nearest domain at or above
SNAME for which NS records are known, with the addresses that are known for them, or else those of SBELT.
-/
def bestServers (SBELT : List Address) (cache : CACHE) (SNAME : Name) : SLIST :=
  let known := (cache.answers ++ cache.delegations).filter (·.CLASS = .IN)
  -- 2. Look for NS RRs at SNAME, then at its parent, and so on toward the root.
  let found := (ancestors SNAME).findSome? fun zone =>
    let NS := known.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone
    if NS.isEmpty then none else some (zone, NS)
  match found with
  | some (zone, NS) =>
    { count := zone.labels.length
      entries := (NS.filterMap NSDNAME?).flatMap fun (host : Name) =>
        let addresses := (known.filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?
        if addresses.isEmpty then [.server host] else addresses.map .address }
  | none => { count := -1, entries := SBELT.map .address }

/--
5.3.3, with RFC 9520, 3.3: the zone whose name servers step 2 gives for SNAME, if SLIST is sure to have every
address at which the resolver could reach them. This is so if, for each name server, the cache has addresses that
came with the delegation, or has no address at all, so that SLIST has the name. Addresses that are in the cache
only as the answer to a request may be those of one type alone. There is no such zone for the servers of SBELT.
-/
def wholeZone (cache : CACHE) (SNAME : Name) : Option Name :=
  let known := (cache.answers ++ cache.delegations).filter (·.CLASS = .IN)
  let found := (ancestors SNAME).findSome? fun zone =>
    let NS := known.filter fun rr => rr.TYPE = .NS ∧ rr.NAME ≈ zone
    if NS.isEmpty then none else some (zone, NS)
  match found with
  | some (zone, NS) =>
    if (NS.filterMap NSDNAME?).all fun (host : Name) =>
        ((known.filter fun (rr : RR) => rr.NAME ≈ host).filterMap RR.address?).isEmpty ∨
          cache.delegations.any fun rr => rr.NAME ≈ host ∧ rr.address?.isSome
    then some zone else none
  | none => none

/--
5.3.3, as RFC 6672, 3.4.1, revises step 1: the name to which a DNAME record in the cache redirects SNAME, if there
is such a record and the name is not too long.
-/
def cachedRedirection (cache : CACHE) (SNAME : Name) : Option Name :=
  (cache.answers.filter (·.CLASS = .IN)).findSome? (Rfc6672.redirected SNAME)

/-- 5.3.3: what step 4 makes of a response. -/
inductive Analysis where
  /-- 4a: the response answers the question or contains a name error. `answers` are the records to cache. -/
  | answer (result : Result) (answers : List RR)
  /-- 4b: the response contains a better delegation, of which these are the records to cache. -/
  | delegation (rrs : List RR)
  /--
  4c: the response shows a CNAME that is not the answer itself. `answers` are the CNAME records to cache. Also 4d of
  RFC 6672, 3.4.1: the response shows a DNAME that is not the answer itself, and `answers` are the DNAME records.
  -/
  | alias (target : Name) (answers : List RR)
  /-- 4d: the response shows a server failure or other bizarre contents. -/
  | bizarre

/--
5.3.3: the analysis of the response to `query`, which asked for the records of type STYPE at SNAME, from a name
server of an SLIST with the match count `count`.
-/
def analyze (SNAME : Name) (STYPE : TYPE) (count : Int) (query response : Message) : Analysis :=
  let header := response.Header
  -- 4d. The response does not match the query that was sent.
  if header.ID ≠ query.Header.ID ∨ header.QR = false ∨ response.Question ≠ query.Question then .bizarre
  -- 4d. A truncated response may have a part of a set of records, so nothing of it is used or cached (RFC 1035,
  -- 7.4, and RFC 2181, 9). Step 3 has asked again over TCP for a response that was truncated over UDP (`exchange`),
  -- so this one is truncated over TCP too, and the resolver goes on with the other addresses.
  else if header.TC then .bizarre
  else if header.AA then
    let Answer := response.Answer.filter (·.CLASS = .IN)
    -- Of the answer section of an authoritative response, only the records at SNAME are taken to be authoritative:
    -- when SNAME is an alias, the other records may have come from the server's cache (RFC 2181, 5.4.1).
    -- The DNAME records above SNAME (RFC 6672, 3.4.1, step 4d). Such a record is taken before a CNAME record at
    -- SNAME, which a name server synthesizes from it (RFC 6672, 3.1): the resolver makes the substitution itself.
    let DNAMEs := Answer.filter fun rr => rr.TYPE = .DNAME ∧ Rfc6672.IsBelow SNAME rr.NAME
    let alias := (DNAMEs.findSome? (Rfc6672.redirected SNAME)).or
      ((Answer.filter fun rr => rr.NAME ≈ SNAME).findSome? CNAME?)
    let CNAMEs := if DNAMEs.isEmpty then Answer.filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = .CNAME else DNAMEs
    match header.RCODE with
    -- YXDOMAIN is the name error of a name that a DNAME record would make too long (RFC 6672, 2.2).
    | .NameError | .YXDomain =>
      match alias with
      -- 4c, 4d. The error is that of the canonical name (RFC 6604, 3), for which the resolver asks again.
      | some target => .alias target CNAMEs
      -- 4a. A name error from an authoritative server. 4d. The substitution would overflow the legal size for
      -- a domain name: the error that the resolver returns for it is the name error.
      | none => .answer .nameError []
    | .NoError =>
      let data := Answer.filter fun rr => rr.NAME ≈ SNAME ∧ rr.TYPE = STYPE
      -- 4a. The required data from an authoritative server.
      if ¬ data.isEmpty then .answer (.data data) data
      else match alias with
        -- 4c, 4d.
        | some target => .alias target CNAMEs
        -- 4a. The name exists and has no data of the type, on the word of an authoritative server.
        | none => if response.Answer.isEmpty then .answer (.data []) [] else .bizarre
    -- 4d.
    | _ => .bizarre
  else if header.RCODE = .NoError ∧ response.Answer.isEmpty then
    match response.Authority.find? fun rr => rr.TYPE = .NS ∧ rr.CLASS = .IN with
    | some ns =>
      let NS := response.Authority.filter fun rr => rr.TYPE = .NS ∧ rr.CLASS = .IN ∧ rr.NAME ≈ ns.NAME
      let hosts := NS.filterMap NSDNAME?
      -- 4b. The delegation is "closer" to the answer than the servers in SLIST are.
      if IsSubdomain SNAME ns.NAME ∧ count < ns.NAME.labels.length then
        .delegation (NS ++ response.Additional.filter fun rr =>
          rr.CLASS = .IN ∧ rr.address?.isSome ∧ hosts.any fun host => rr.NAME ≈ host)
      -- 4d. If not, the reply is bogus and is ignored.
      else .bizarre
    | none => .bizarre
  -- 4d. A server failure, or an empty response from a server that is not authoritative.
  else .bizarre

/-- 5.3.3: the query that step 3 sends for the records of type STYPE at SNAME, with an ID. -/
def query (SNAME : Name) (STYPE : TYPE) (ID : BitVec 16) : Message where
  Header := { ID, QR := false, OPCODE := .QUERY, AA := false, TC := false, RD := false,
              RA := false, RCODE := .NoError }
  Question := { QNAME := SNAME, QTYPE := STYPE, QCLASS := .IN }
  Answer := []
  Authority := []
  Additional := []

/--
5.3.3: how step 3 sends a query to an address and receives the response, when `carry` takes a message to an address
over a transport and gives what comes back.

The query has an OPT record, which says that the resolver takes `payload` octets over UDP (RFC 6891, 6.1.1 and
6.2.3), and is sent over UDP. If the response is truncated, the resolver ignores it and sends the same query to the
same address over TCP (RFC 2181, 9; RFC 7766, 5).

The OPT record of the response is control information for this exchange, and is not kept (RFC 6891, 6.1.1). A
response whose OPT record has an extended RCODE is an error of a kind that the header does not show: it is taken as
no response.
-/
def exchange (payload : BitVec 16) (carry : Rfc7766.Transport → Address → Message → Option Message)
    (address : Address) (query : Message) : Option Message :=
  let query := { query with OPT := some (Rfc6891.opt payload) }
  let received :=
    match carry .UDP address query with
    | some response => if response.Header.TC then carry .TCP address query else some response
    | none => none
  (received.filter fun response => response.OPT.all (·.EXTENDED_RCODE = 0)).map ({ · with OPT := none })

mutual

/--
5.3.3: the algorithm from step 1, for the records of type STYPE at SNAME. The value is what the request returns,
with the state that it leaves.

`counter` limits the work on the request (RFC 1035, 7.1): it is decremented at each action, and at zero the
request ends with a temporary failure.
-/
def request (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs)
    (choice : Choice) :
    (counter : Nat) → (SNAME : Name) → (STYPE : TYPE) → State → Result × State
  | 0, _, _, state => (.failure, { state with ranOut := true })
  | counter + 1, SNAME, STYPE, state =>
    let here := state.CACHE.answers.filter fun rr => rr.CLASS = .IN ∧ rr.NAME ≈ SNAME
    -- 1. See if the answer is in local information.
    let data := here.filter (·.TYPE = STYPE)
    if ¬ data.isEmpty then (.data data, state)
    else match (here.findSome? CNAME?).or (cachedRedirection state.CACHE SNAME) with
      -- 1. A CNAME that an earlier response showed (4c), or one that can be synthesized from a cached DNAME (RFC
      -- 6672, 3.4.1, step 1): change SNAME to the canonical name.
      | some target => request SBELT send ids choice counter target STYPE state
      -- 2. Find the best servers to ask.
      | none =>
        -- The servers of a zone that SNAME is in were all tried without a useful response: the request fails
        -- without a query to them or to the servers of a parent zone (RFC 9520, 3.3).
        if state.dead.any fun zone => IsSubdomain SNAME zone then (.failure, state)
        else ask SBELT send ids choice counter SNAME STYPE (bestServers SBELT state.CACHE SNAME)
          { state with cut := wholeZone state.CACHE SNAME }

/--
5.3.3: the algorithm from step 3, with the servers of SLIST. `counter` limits the work, as in `request`.

The query of step 3 has the question of RFC 9156: a part of SNAME with the type A, until the name servers of the
zone of SLIST have answered for the whole of SNAME, and then SNAME with STYPE. Steps 4a and 4c return and cache
only what the response to that last query has.
-/
def ask (SBELT : List Address) (send : Address → Message → Option Message) (ids : IDs)
    (choice : Choice) :
    (counter : Nat) → (SNAME : Name) → (STYPE : TYPE) → SLIST → State → Result × State
  | 0, _, _, _, state => (.failure, { state with ranOut := true })
  | counter + 1, SNAME, STYPE, SLIST, state =>
    let index := choice state.choices % SLIST.entries.length
    let rest := { SLIST with entries := SLIST.entries.eraseIdx index }
    let next := { state with choices := state.choices + 1 }
    match SLIST.entries[index]? with
    -- 3. No server is left to ask: the request fails. If every server of the zone was tried, the zone is
    -- remembered (RFC 9520, 3.3).
    | none =>
      (.failure, { state with dead := match state.cut with
                                      | some zone => zone :: state.dead
                                      | none => state.dead })
    -- 2. The addresses of a name server are not available: look for them, and go on with the other servers.
    -- The two requests for them start with a lower counter than this one had (RFC 1035, 7.1).
    | some (.server host) =>
      -- The requests for the addresses of the server failed before, with this cache: it is dropped without
      -- another try (RFC 9520, 3.2).
      if host ∈ state.failed then ask SBELT send ids choice counter SNAME STYPE rest { next with cut := none }
      else
      let (A, found) := request SBELT send ids choice counter host .A { next with ranOut := false }
      let (AAAA, found) := request SBELT send ids choice counter host .AAAA found
      match A, AAAA with
      -- A request for the addresses failed. The server is dropped, and so is what the two requests cached:
      -- addresses of one type alone could hide the address at which the server works. The addresses that gave
      -- no response are kept. The failure is remembered, unless a counter ran out during the two requests.
      | .failure, _ | _, .failure =>
        ask SBELT send ids choice counter SNAME STYPE rest
          { next with choices := found.choices, silent := found.silent,
                      failed := if found.ranOut then next.failed else host :: next.failed,
                      ranOut := next.ranOut || found.ranOut,
                      dead := found.dead, cut := none }
      | A, AAAA =>
        let records : Result → List RR
          | .data rrs => rrs
          | _ => []
        let addresses := (records A ++ records AAAA).filterMap RR.address?
        ask SBELT send ids choice counter SNAME STYPE
          { rest with entries := rest.entries ++ addresses.map .address }
          { found with ranOut := next.ranOut || found.ranOut, cut := next.cut }
    -- 3. Send a query to an address that has not been tried.
    | some (.address address) =>
      -- The query asks for no more of SNAME than a server of this zone needs for a referral, and for a type that
      -- does not depend on STYPE, until the servers have answered for the whole of SNAME (RFC 9156, 2).
      let asking := Rfc9156.question SNAME STYPE SLIST.count.toNat SLIST.added
      let query := query asking.1 asking.2 (ids state.choices)
      -- A query that got no response from the address is not sent to it again (RFC 9520, 3.1).
      let asked := state.silent.any fun entry => entry.1 = address ∧ entry.2.1 ≈ asking.1 ∧ entry.2.2 = asking.2
      -- A response that does not match the query is as no response (RFC 5452, 9.1).
      let received := (send address query).filter fun response =>
        ¬ (response.Header.ID ≠ query.Header.ID ∨ response.Header.QR = false ∨ response.Question ≠ query.Question)
      match if asked then none else received with
      -- 3. No response: go on with the other addresses, and remember the address for this query.
      | none =>
        ask SBELT send ids choice counter SNAME STYPE rest
          { next with silent := (address, asking.1, asking.2) :: next.silent }
      -- 4. Analyze the response.
      | some response =>
        match analyze asking.1 asking.2 SLIST.count query response with
        -- 4a. Cache the data and return it to the client. The cache changes, so the failures are forgotten.
        | .answer result answers =>
          -- The servers of this zone have answered for a part of SNAME, and not with a referral: they are asked
          -- for one label more (RFC 9156, 3, steps 6c, 6d and 4). Nothing of such a response is returned or cached.
          if asking ≠ (SNAME, STYPE) then
            ask SBELT send ids choice counter SNAME STYPE { SLIST with added := SLIST.added + 1 } next
          else (result, { next with CACHE.answers := CACHE.add next.CACHE.answers answers, failed := [] })
        -- 4b. Cache the delegation information, and go to step 2.
        | .delegation rrs =>
          let state := { next with CACHE.delegations := CACHE.add next.CACHE.delegations rrs, failed := [] }
          ask SBELT send ids choice counter SNAME STYPE (bestServers SBELT state.CACHE SNAME)
            { state with cut := wholeZone state.CACHE SNAME }
        -- 4c. Cache the CNAME, change SNAME to the canonical name and go to step 1. Nothing is cached for the
        -- canonical name (RFC 2181, 5.4.1), so step 1 finds at most CNAME records for it, and step 2 asks.
        | .alias target answers =>
          -- An alias at a part of SNAME is not followed: the servers are asked for one label more (RFC 9156, 3,
          -- step 6c).
          if asking ≠ (SNAME, STYPE) then
            ask SBELT send ids choice counter SNAME STYPE { SLIST with added := SLIST.added + 1 } next
          else request SBELT send ids choice counter target STYPE
            { next with CACHE.answers := CACHE.add next.CACHE.answers answers, failed := [] }
        -- 4d. Delete the address from SLIST and go back to step 3.
        | .bizarre => ask SBELT send ids choice counter SNAME STYPE rest next

end

/--
5.3.3: what a request for the records of type `STYPE` at `SNAME` returns, in the Internet class and from an
empty cache. `SBELT` is the servers that the resolver knows at the start (5.3.2), and `send` gives the response
of the name server at an address to a query, if one comes: with a network that has transports, it is `exchange`. `limit` is the initial value of the counter that
limits the work on the request (RFC 1035, 7.1).
-/
def result (SBELT : List Address) (send : Address → Message → Option Message) (limit : Nat) (ids : IDs)
    (choice : Choice)
    (SNAME : Name) (STYPE : TYPE) : Result :=
  (request SBELT send ids choice limit SNAME STYPE {}).1

/--
5.3.3: the resolver's algorithm for the records of type `STYPE` at `SNAME`, as `result`, for a client that wants
only the records. The value is the records that answer the request, which are none if the name does not exist or
has no data of the type. It is `none` if the request fails, as it does when the work reaches the limit.
-/
def algorithm (SBELT : List Address) (send : Address → Message → Option Message) (limit : Nat) (ids : IDs)
    (choice : Choice)
    (SNAME : Name) (STYPE : TYPE) : Option (List RR) :=
  match result SBELT send limit ids choice SNAME STYPE with
  -- A record that the servers gave twice is given to the client once (RFC 2181, 5.5).
  | .data rrs => some (Rfc2181.distinct rrs)
  | .nameError => some []
  | .failure => none

end Resolver

end DNS.RFC.Rfc1034
