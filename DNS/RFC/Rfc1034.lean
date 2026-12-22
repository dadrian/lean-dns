import DNS.Basic

/-!
# RFC 1034, Domain Names - Concepts and Facilities (November 1987)

Nothing is transcribed yet. The two algorithms are declared, without bodies, so that the top-level statement in
`DNS/Host.lean` can be written against them.
-/
namespace DNS.RFC.Rfc1034

/--
4.3.2: the algorithm by which a name server that holds `zones` answers `query`. The server gives no recursive
service and has no cache.
-/
def NameServer.algorithm (zones : List Zone) (query : Message) : Message := sorry

/-- 5.3.3: what the algorithm leaves to the resolver, such as which of the servers it knows to ask next. -/
def Resolver.Choice : Type := sorry

/--
5.3.3: the resolver's algorithm for the records of type `STYPE` at `SNAME`, in the Internet class and from an
empty cache. `SBELT` is the servers it knows at the start (5.3.2), and `send` gives the response of the name
server at an address to a query, if one comes.

The value is the records that answer the request, which are none if the name does not exist or has no data of
the type. It is `none` if the request fails or the algorithm does not end. The transcription will tell these
cases apart.
-/
def Resolver.algorithm (SBELT : List Address) (send : Address → Message → Option Message)
    (choice : Resolver.Choice) (SNAME : Name) (STYPE : TYPE) : Option (List RR) := sorry

end DNS.RFC.Rfc1034
