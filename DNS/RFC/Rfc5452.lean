import DNS.RFC.Rfc1034

/-!
# RFC 5452, Measures for Making DNS More Resilient against Forged Answers (January 2009)

When a response belongs to a query. The name servers of the model are honest and nothing forges a response, so the
chances of an attack (4 to 8) are not transcribed. What the document requires of the resolver is in
`DNS/RFC/Rfc5452/Requirements.lean`.
-/
namespace DNS.RFC.Rfc5452

/--
3, 9.1: the response matches the query in all of the attributes that a message has: the ID, and the name, class and
type of the question. The addresses and ports are not in a message.
-/
structure Matches (query response : Message) : Prop where
  ID : response.Header.ID = query.Header.ID
  QNAME : response.Question.QNAME = query.Question.QNAME
  QTYPE : response.Question.QTYPE = query.Question.QTYPE
  QCLASS : response.Question.QCLASS = query.Question.QCLASS

instance (query response : Message) : Decidable (Matches query response) :=
  decidable_of_iff (response.Header.ID = query.Header.ID ∧ response.Question.QNAME = query.Question.QNAME ∧
    response.Question.QTYPE = query.Question.QTYPE ∧ response.Question.QCLASS = query.Question.QCLASS)
    ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

end DNS.RFC.Rfc5452
