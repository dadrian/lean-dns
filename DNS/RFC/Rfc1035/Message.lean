import DNS.RFC.Rfc1035
import DNS.RFC.Rfc8767

/-!
# RFC 1035: the octets of a message (4.1)

This file is part of the module of RFC 1035, and its clauses are in the same table. `messageOctets` gives a message
without compression, which a program is free to send. `IsMessage` says which octets are a message, with its names
compressed or not.
-/
namespace DNS.RFC.Rfc1035

/-- 4.1.1: the code of a kind of query. -/
def opcodeValue : OPCODE → BitVec 4
  | .QUERY => 0
  | .IQUERY => 1
  | .STATUS => 2

/-- 4.1.1: the code of a response code. -/
def rcodeValue : RCODE → BitVec 4
  | .NoError => 0
  | .FormatError => 1
  | .ServerFailure => 2
  | .NameError => 3
  | .NotImplemented => 4
  | .Refused => 5
  | .YXDomain => 6

/-- 4.1.1: the 16 bits of the header after ID, from QR to RCODE. The three bits of Z are zero. -/
def flags (header : Header) : BitVec 16 :=
  BitVec.ofBool header.QR ++ opcodeValue header.OPCODE ++ BitVec.ofBool header.AA ++ BitVec.ofBool header.TC ++
    BitVec.ofBool header.RD ++ BitVec.ofBool header.RA ++ 0#3 ++ rcodeValue header.RCODE

/-- 4.1.1: the 12 octets of the header, with the numbers of entries in the four sections after it. -/
def headerOctets (header : Header) (QDCOUNT ANCOUNT NSCOUNT ARCOUNT : BitVec 16) : List UInt8 :=
  octets 2 header.ID ++ octets 2 (flags header) ++ octets 2 QDCOUNT ++ octets 2 ANCOUNT ++ octets 2 NSCOUNT ++
    octets 2 ARCOUNT

/-- 4.1.2: a question as octets, without compression. -/
def questionOctets (question : Question) : List UInt8 :=
  nameOctets question.QNAME ++ (octets 2 question.QTYPE.value ++ octets 2 question.QCLASS.value)

/--
4.1: a message as octets, without compression. The value is `none` if a section has more records than its count of 16
bits can say. The OPT record of RFC 6891 is not written: its octets are `Rfc6891.optOctets`.
-/
def messageOctets (message : Message) : Option (List UInt8) :=
  if h : message.Answer.length < 2 ^ 16 ∧ message.Authority.length < 2 ^ 16 ∧ message.Additional.length < 2 ^ 16 then
    some (headerOctets message.Header 1 (BitVec.ofNatLT _ h.1) (BitVec.ofNatLT _ h.2.1) (BitVec.ofNatLT _ h.2.2) ++
      questionOctets message.Question ++ message.Answer.flatMap rrOctets ++ message.Authority.flatMap rrOctets ++
      message.Additional.flatMap rrOctets)
  else none

/-- 4.1: the octets `part` are in the data at the offset `start`. -/
def HasAt (data : List UInt8) (start : Nat) (part : List UInt8) : Prop :=
  data.extract start (start + part.length) = part

/-- 4.1.3: the octets from `start` up to `stop` are the data of a record. A name in it may be compressed. -/
def IsRDATA (data : List UInt8) (start stop : Nat) {c : CLASS} : RDATA c → Prop
  | .A ADDRESS => stop = start + 4 ∧ HasAt data start (octets 4 ADDRESS)
  | .NS NSDNAME => Represents data start stop NSDNAME.labels
  | .CNAME CNAME => Represents data start stop CNAME.labels
  | .SOA MNAME RNAME SERIAL REFRESH RETRY EXPIRE MINIMUM => ∃ next numbers,
    Represents data start next MNAME.labels ∧ Represents data next numbers RNAME.labels ∧ stop = numbers + 20 ∧
      HasAt data numbers
        (octets 4 SERIAL ++ octets 4 REFRESH ++ octets 4 RETRY ++ octets 4 EXPIRE ++ octets 4 MINIMUM)
  | .AAAA ADDRESS => stop = start + 16 ∧ HasAt data start (octets 16 ADDRESS)
  | .DNAME target => Represents data start stop target.labels

/--
4.1.3: the octets from `start` up to `stop` are a resource record. Its names may be compressed, and RDLENGTH is the
length of the record's data as it is in the message. The TTL is read as RFC 8767, 4, says, with the highest cap that
a `TTL` can have.
-/
def IsRR (data : List UInt8) (start stop : Nat) (rr : RR) : Prop :=
  ∃ (fields : Nat) (TTL : BitVec 32) (RDLENGTH : BitVec 16),
    Represents data start fields rr.NAME.labels ∧ rr.TTL = Rfc8767.ttlOfField Rfc8767.highestCap TTL ∧
      HasAt data fields (octets 2 rr.TYPE.value ++ octets 2 rr.CLASS.value ++ octets 4 TTL ++ octets 2 RDLENGTH) ∧
      stop = fields + 10 + RDLENGTH.toNat ∧ IsRDATA data (fields + 10) stop rr.RDATA

/-- 4.1.3: the octets from `start` up to `stop` are the records of a section, one after the other. -/
def IsSection (data : List UInt8) (start stop : Nat) : List RR → Prop
  | [] => stop = start
  | rr :: rrs => ∃ next, IsRR data start next rr ∧ IsSection data next stop rrs

/-- 4.1.2: the octets from `start` up to `stop` are a question. -/
def IsQuestion (data : List UInt8) (start stop : Nat) (question : Question) : Prop :=
  ∃ fields, Represents data start fields question.QNAME.labels ∧ stop = fields + 4 ∧
    HasAt data fields (octets 2 question.QTYPE.value ++ octets 2 question.QCLASS.value)

/--
4.1: the octets `data` are the message. Different octets can be the same message, because a program is free to use
pointers for names or not. A message with an OPT record is not read.
-/
def IsMessage (data : List UInt8) (message : Message) : Prop :=
  ∃ (ANCOUNT NSCOUNT ARCOUNT : BitVec 16) (answer authority additional : Nat),
    HasAt data 0 (headerOctets message.Header 1 ANCOUNT NSCOUNT ARCOUNT) ∧
      message.Answer.length = ANCOUNT.toNat ∧ message.Authority.length = NSCOUNT.toNat ∧
      message.Additional.length = ARCOUNT.toNat ∧
      IsQuestion data 12 answer message.Question ∧ IsSection data answer authority message.Answer ∧
      IsSection data authority additional message.Authority ∧
      IsSection data additional data.length message.Additional ∧ message.OPT = none

/-! ## The form without compression is read back -/

private theorem hasAt_append (before part after : List UInt8) :
    HasAt (before ++ part ++ after) before.length part := by
  simp [HasAt, List.extract_eq_take_drop]

private theorem isRDATA_rdataOctets {c : CLASS} (data : RDATA c) (before after : List UInt8) :
    IsRDATA (before ++ rdataOctets data ++ after) before.length (before.length + (rdataOctets data).length) data := by
  cases data with
  | A => exact ⟨by simp [rdataOctets, octets_length], hasAt_append ..⟩
  | AAAA => exact ⟨by simp [rdataOctets, octets_length], hasAt_append ..⟩
  | NS name => exact represents_nameOctets ..
  | CNAME name => exact represents_nameOctets ..
  | DNAME name => exact represents_nameOctets ..
  | SOA m r a b c d e =>
    let numbers := octets 4 a ++ octets 4 b ++ octets 4 c ++ octets 4 d ++ octets 4 e
    have h₁ := represents_nameOctets m before (nameOctets r ++ numbers ++ after)
    have h₂ := represents_nameOctets r (before ++ nameOctets m) (numbers ++ after)
    have h₃ := hasAt_append (before ++ nameOctets m ++ nameOctets r) numbers after
    refine ⟨before.length + (nameOctets m).length, before.length + (nameOctets m).length + (nameOctets r).length,
      ?_, ?_, ?_, ?_⟩
    · simpa [rdataOctets, numbers] using h₁
    · simpa [rdataOctets, numbers] using h₂
    · simp [rdataOctets, octets_length]; omega
    · simpa [rdataOctets, numbers, Nat.add_assoc] using h₃

private theorem isRR_rrOctets (rr : RR) (before after : List UInt8) :
    IsRR (before ++ rrOctets rr ++ after) before.length (before.length + (rrOctets rr).length) rr := by
  let length := BitVec.ofNatLT (rdataOctets rr.RDATA).length (rdataOctets_length_lt rr.RDATA)
  generalize hf : octets 2 rr.TYPE.value ++ octets 2 rr.CLASS.value ++ octets 4 (Rfc2181.fieldOfTTL rr.TTL) ++
    octets 2 length = fields
  have len : fields.length = 10 := by simp [← hf, octets_length]
  have whole : rrOctets rr = nameOctets rr.NAME ++ fields ++ rdataOctets rr.RDATA := by
    simp [rrOctets, ← hf, length]
  have h₁ := represents_nameOctets rr.NAME before (fields ++ rdataOctets rr.RDATA ++ after)
  have h₂ := hasAt_append (before ++ nameOctets rr.NAME) fields (rdataOctets rr.RDATA ++ after)
  have h₃ := isRDATA_rdataOctets rr.RDATA (before ++ nameOctets rr.NAME ++ fields) after
  rw [whole]
  refine ⟨before.length + (nameOctets rr.NAME).length, Rfc2181.fieldOfTTL rr.TTL, length, ?_,
    (Rfc8767.ttlOfField_fieldOfTTL (Rfc8767.le_highestCap _)).symm, ?_, ?_, ?_⟩
  · simpa using h₁
  · rw [hf]; simpa using h₂
  · simp [len, length]; omega
  · simpa [len, Nat.add_assoc] using h₃

private theorem isSection_flatMap (rrs : List RR) (before after : List UInt8) :
    IsSection (before ++ rrs.flatMap rrOctets ++ after) before.length
      (before.length + (rrs.flatMap rrOctets).length) rrs := by
  induction rrs generalizing before with
  | nil => simp [IsSection]
  | cons rr rrs ih =>
    have h₁ := isRR_rrOctets rr before (rrs.flatMap rrOctets ++ after)
    have h₂ := ih (before ++ rrOctets rr)
    refine ⟨before.length + (rrOctets rr).length, ?_, ?_⟩
    · simpa using h₁
    · simpa [Nat.add_assoc] using h₂

/-- 4.1: the form of a message without compression is read as the message. -/
theorem isMessage_messageOctets {message : Message} {data : List UInt8} (h : messageOctets message = some data)
    (plain : message.OPT = none) : IsMessage data message := by
  unfold messageOctets at h
  split at h
  · rename_i lengths
    obtain rfl := Option.some.inj h
    generalize hh : headerOctets message.Header 1 (BitVec.ofNatLT _ lengths.1) (BitVec.ofNatLT _ lengths.2.1)
      (BitVec.ofNatLT _ lengths.2.2) = header
    have len : header.length = 12 := by simp [← hh, headerOctets, octets_length]
    have h₃ := isSection_flatMap message.Answer (header ++ questionOctets message.Question)
      (message.Authority.flatMap rrOctets ++ message.Additional.flatMap rrOctets)
    have h₄ := isSection_flatMap message.Authority
      (header ++ questionOctets message.Question ++ message.Answer.flatMap rrOctets)
      (message.Additional.flatMap rrOctets)
    have h₅ := isSection_flatMap message.Additional (header ++ questionOctets message.Question ++
      message.Answer.flatMap rrOctets ++ message.Authority.flatMap rrOctets) []
    generalize message.Answer.flatMap rrOctets = answer at *
    generalize message.Authority.flatMap rrOctets = authority at *
    generalize message.Additional.flatMap rrOctets = additional at *
    have h₀ := hasAt_append [] header (questionOctets message.Question ++ answer ++ authority ++ additional)
    generalize hc : octets 2 message.Question.QTYPE.value ++ octets 2 message.Question.QCLASS.value = codes
    have lenc : codes.length = 4 := by simp [← hc, octets_length]
    have hq : questionOctets message.Question = nameOctets message.Question.QNAME ++ codes := by
      rw [questionOctets, hc]
    rw [hq]
    have h₁ := represents_nameOctets message.Question.QNAME header (codes ++ answer ++ authority ++ additional)
    have h₂ := hasAt_append (header ++ nameOctets message.Question.QNAME) codes (answer ++ authority ++ additional)
    refine ⟨BitVec.ofNatLT _ lengths.1, BitVec.ofNatLT _ lengths.2.1, BitVec.ofNatLT _ lengths.2.2,
      12 + (nameOctets message.Question.QNAME ++ codes).length,
      12 + (nameOctets message.Question.QNAME ++ codes ++ answer).length,
      12 + (nameOctets message.Question.QNAME ++ codes ++ answer ++ authority).length, ?_, rfl, rfl, rfl,
      ⟨12 + (nameOctets message.Question.QNAME).length, ?_, ?_, ?_⟩, ?_, ?_, ?_, plain⟩
    · rw [hh]; simpa [hq] using h₀
    · simpa [len] using h₁
    · simp [lenc]; omega
    · rw [hc]; simpa [len] using h₂
    · simpa [len, hq, Nat.add_assoc] using h₃
    · simpa [len, hq, Nat.add_assoc] using h₄
    · simpa [len, hq, Nat.add_assoc] using h₅
  · simp at h

/-! ## The octets are at most one message -/

/-- 2.3.2: two numbers with the same octets are equal. -/
theorem octets_inj {n : Nat} {a b : BitVec (8 * n)} (h : octets n a = octets n b) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i lt
  have hn : i / 8 < n := by omega
  have := (List.map_inj_left.1 h) (i / 8) (by simpa using hn)
  have := congrArg (·.toBitVec.getLsbD (i % 8)) this
  simpa [BitVec.getLsbD_extractLsb', Nat.mod_lt, Nat.div_add_mod] using this

private theorem HasAt.inj {data a b : List UInt8} {start : Nat} (h : HasAt data start a) (h' : HasAt data start b)
    (len : a.length = b.length) : a = b := by
  unfold HasAt at h h'; rw [len] at h; exact h.symm.trans h'

private theorem append_octets_inj {n : Nat} {x y : List UInt8} {a b : BitVec (8 * n)}
    (h : x ++ octets n a = y ++ octets n b) : x = y ∧ a = b :=
  have := List.append_inj' h (by simp [octets_length])
  ⟨this.1, octets_inj this.2⟩

private theorem name_ext {a b : Name} (h : a.labels = b.labels) : a = b := by
  cases a; cases b; cases h; rfl

private theorem type_inj {a b : TYPE} (h : a.value = b.value) : a = b := by
  revert h; cases a <;> cases b <;> decide

private theorem class_inj {a b : CLASS} (h : a.value = b.value) : a = b := by
  revert h; cases a <;> cases b <;> decide

private theorem opcode_inj {a b : OPCODE} (h : opcodeValue a = opcodeValue b) : a = b := by
  revert h; cases a <;> cases b <;> decide

private theorem rcode_inj {a b : RCODE} (h : rcodeValue a = rcodeValue b) : a = b := by
  revert h; cases a <;> cases b <;> decide

private theorem bits_inj {n m : Nat} {a b : BitVec n} {c d : BitVec m} (h : a ++ c = b ++ d) : a = b ∧ c = d := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i lt
  · have := congrArg (·.getLsbD (i + m)) h
    simpa [BitVec.getLsbD_append, show ¬ i + m < m by omega] using this
  · simpa [BitVec.getLsbD_append, lt] using congrArg (·.getLsbD i) h

private theorem ofBool_inj {a b : Bool} (h : BitVec.ofBool a = BitVec.ofBool b) : a = b := by
  revert h; cases a <;> cases b <;> decide

private theorem flags_inj {a b : Header} (id : a.ID = b.ID) (h : flags a = flags b) : a = b := by
  obtain ⟨_, qr, op, aa, tc, rd, ra, rc⟩ := a
  obtain ⟨_, qr', op', aa', tc', rd', ra', rc'⟩ := b
  simp only [flags] at h id
  obtain ⟨h, hr⟩ := bits_inj h
  obtain ⟨h, _⟩ := bits_inj h
  obtain ⟨h, ra⟩ := bits_inj h
  obtain ⟨h, rd⟩ := bits_inj h
  obtain ⟨h, tc⟩ := bits_inj h
  obtain ⟨h, aa⟩ := bits_inj h
  obtain ⟨qr, op⟩ := bits_inj h
  cases ofBool_inj qr; cases ofBool_inj aa; cases ofBool_inj tc; cases ofBool_inj rd; cases ofBool_inj ra
  cases opcode_inj op; cases rcode_inj hr; cases id; rfl

private theorem isRDATA_unique {data : List UInt8} {start stop : Nat} {c : CLASS} {a b : RDATA c}
    (type : a.TYPE = b.TYPE) (h : IsRDATA data start stop a) (h' : IsRDATA data start stop b) : a = b := by
  cases a <;> cases b <;> simp only [RDATA.TYPE, reduceCtorEq] at type
  · rw [octets_inj (h.2.inj h'.2 (by simp [octets_length]))]
  · rw [name_ext (Represents.unique h h').2]
  · rw [name_ext (Represents.unique h h').2]
  · obtain ⟨_, _, m, r, _, n⟩ := h
    obtain ⟨_, _, m', r', _, n'⟩ := h'
    obtain ⟨rfl, em⟩ := m.unique m'
    obtain ⟨rfl, er⟩ := r.unique r'
    have e := n.inj n' (by simp [octets_length])
    obtain ⟨e, e₅⟩ := append_octets_inj e
    obtain ⟨e, e₄⟩ := append_octets_inj e
    obtain ⟨e, e₃⟩ := append_octets_inj e
    obtain ⟨e, e₂⟩ := append_octets_inj e
    rw [octets_inj e, e₂, e₃, e₄, e₅, name_ext em, name_ext er]
  · rw [octets_inj (h.2.inj h'.2 (by simp [octets_length]))]
  · rw [name_ext (Represents.unique h h').2]

private theorem isRR_unique {data : List UInt8} {start stop stop' : Nat} {a b : RR} (h : IsRR data start stop a)
    (h' : IsRR data start stop' b) : stop = stop' ∧ a = b := by
  obtain ⟨_, ttl, len, n, t, f, rfl, d⟩ := h
  obtain ⟨_, ttl', len', n', t', f', rfl, d'⟩ := h'
  obtain ⟨rfl, en⟩ := n.unique n'
  have e := f.inj f' (by simp [octets_length])
  obtain ⟨e, el⟩ := append_octets_inj e
  obtain ⟨e, ett⟩ := append_octets_inj e
  obtain ⟨e, ec⟩ := append_octets_inj e
  have ec := class_inj ec
  have et := type_inj (octets_inj e)
  subst el ett
  obtain ⟨na, c, ta, ra⟩ := a
  obtain ⟨nb, c', tb, rb⟩ := b
  obtain rfl : c = c' := ec
  obtain rfl : na = nb := name_ext en
  obtain rfl : ta = tb := t.trans t'.symm
  obtain rfl : ra = rb := isRDATA_unique et d d'
  exact ⟨rfl, rfl⟩

private theorem isSection_unique {data : List UInt8} {rrs rrs' : List RR} {start stop stop' : Nat}
    (len : rrs.length = rrs'.length) (h : IsSection data start stop rrs) (h' : IsSection data start stop' rrs') :
    stop = stop' ∧ rrs = rrs' := by
  induction rrs generalizing rrs' start with
  | nil =>
    cases rrs' with
    | nil => exact ⟨h.trans h'.symm, rfl⟩
    | cons => simp at len
  | cons rr rrs ih =>
    cases rrs' with
    | nil => simp at len
    | cons rr' rrs' =>
      obtain ⟨_, r, s⟩ := h
      obtain ⟨_, r', s'⟩ := h'
      obtain ⟨rfl, rfl⟩ := isRR_unique r r'
      obtain ⟨rfl, rfl⟩ := ih (by simpa using len) s s'
      exact ⟨rfl, rfl⟩

/-- 4.1: the same octets are at most one message. -/
theorem IsMessage.unique {data : List UInt8} {a b : Message} (h : IsMessage data a) (h' : IsMessage data b) :
    a = b := by
  obtain ⟨_, _, _, _, _, _, h, la, lb, lc, ⟨_, n, rfl, q⟩, sa, sb, sc, oa⟩ := h
  obtain ⟨_, _, _, _, _, _, h', la', lb', lc', ⟨_, n', rfl, q'⟩, sa', sb', sc', ob⟩ := h'
  have e := h.inj h' (by simp [headerOctets, octets_length])
  obtain ⟨e, e₃⟩ := append_octets_inj e
  obtain ⟨e, e₂⟩ := append_octets_inj e
  obtain ⟨e, e₁⟩ := append_octets_inj e
  obtain ⟨e, _⟩ := append_octets_inj e
  obtain ⟨e, ef⟩ := append_octets_inj e
  have eh := flags_inj (octets_inj e) ef
  subst e₁ e₂ e₃
  obtain ⟨rfl, en⟩ := n.unique n'
  have e := q.inj q' (by simp [octets_length])
  obtain ⟨e, ec⟩ := append_octets_inj e
  have et := type_inj (octets_inj e)
  have ec := class_inj ec
  have en := name_ext en
  obtain ⟨rfl, ea⟩ := isSection_unique (la.trans la'.symm) sa sa'
  obtain ⟨rfl, eb⟩ := isSection_unique (lb.trans lb'.symm) sb sb'
  obtain ⟨_, ec'⟩ := isSection_unique (lc.trans lc'.symm) sc sc'
  obtain ⟨_, ⟨_, _, _⟩, _, _, _, _⟩ := a
  obtain ⟨_, ⟨_, _, _⟩, _, _, _, _⟩ := b
  simp_all

/-! ## The size of a message -/

/-- 2.3.4, 4.2.1: the octets are few enough for a message that UDP carries, which is restricted to 512 of them. -/
def FitsUDP (data : List UInt8) : Prop := data.length ≤ 512

end DNS.RFC.Rfc1035
