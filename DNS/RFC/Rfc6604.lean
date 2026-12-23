import DNS.RFC.Rfc2308

/-!
# RFC 6604, xNAME RCODE and Status Bits Clarification (April 2012)

How the RCODE and the AA bit of a response relate to the rounds of a query that CNAME records redirect. Of the
records that redirect a query, the model has only CNAME. What the text requires of the name server is proved in
`DNS/RFC/Rfc6604/Requirements.lean`.
-/
namespace DNS.RFC.Rfc6604

/--
1: the query, restarted with the name to which it was redirected. The last name of a chain of CNAME records in an
answer is `Rfc2308.IsQNAME`, and the query restarted with it is the final query cycle.
-/
def restart (query : Message) (name : Name) : Message :=
  { query with Question := { query.Question with QNAME := name } }

end DNS.RFC.Rfc6604
