import DNS.RFC.Rfc2181

/-!
# RFC 1035, Domain Names - Implementation and Specification (November 1987)

The octets of numbers, domain names and resource records, and how a name is read from a message that is compressed.
The fields of resource records are types of `DNS/Basic.lean`, which this document shares with others. The format of a
whole message is in `DNS/RFC/Rfc1035/Message.lean`.
-/
namespace DNS.RFC.Rfc1035

/-- 2.3.2: a number of `n` octets in the order of transmission, the most significant octet first. -/
def octets (n : Nat) (number : BitVec (8 * n)) : List UInt8 :=
  (List.range n).reverse.map fun i => ⟨number.extractLsb' (8 * i) 8⟩

theorem octets_length (n : Nat) (number : BitVec (8 * n)) : (octets n number).length = n := by simp [octets]

-- 2.3.2: the octet that the text shows represents the value 170.
example : octets 1 0b10101010 = [170] := by decide

/-- 3.1: a label as a length octet and that number of octets. The two high order bits of the length octet are zero. -/
def labelOctets (label : Label) : List UInt8 :=
  UInt8.ofNatLT label.octets.length (Nat.lt_of_le_of_lt label.length_le (by decide)) :: label.octets

/--
3.1: a domain name as octets, without compression: its labels, and the null label of the root, which ends the name.
-/
def nameOctets (name : Name) : List UInt8 := name.labels.flatMap labelOctets ++ [0]

/-- 3.1: the total length of a domain name, its label octets and length octets, is 255 octets or less. -/
theorem nameOctets_length_le (name : Name) : (nameOctets name).length ≤ 255 := by
  simpa [nameOctets, labelOctets, List.length_flatMap] using name.length_le

/--
4.1.1: the response codes by which a name server reports that it did not process a query: Server failure (2) and
Refused (5).
-/
inductive Failure where
  | ServerFailure | Refused
deriving DecidableEq, Repr

/-- 4.1.1: the response to `query` that carries the response code and no records. -/
def Failure.response (failure : Failure) (query : Message) : Message where
  Header := { query.Header with
    QR := true, AA := false, TC := false, RA := false
    RCODE := match failure with
      | .ServerFailure => .ServerFailure
      | .Refused => .Refused }
  Question := query.Question
  Answer := []
  Authority := []
  Additional := []

/-- 4.1.3: the data of a record as octets, by the formats of 3.3 and 3.4 and of RFC 3596, 2.2, without compression. -/
def rdataOctets {c : CLASS} : RDATA c → List UInt8
  | .A ADDRESS => octets 4 ADDRESS
  | .NS NSDNAME => nameOctets NSDNAME
  | .CNAME CNAME => nameOctets CNAME
  | .SOA MNAME RNAME SERIAL REFRESH RETRY EXPIRE MINIMUM =>
    nameOctets MNAME ++ nameOctets RNAME ++ octets 4 SERIAL ++ octets 4 REFRESH ++ octets 4 RETRY ++
      octets 4 EXPIRE ++ octets 4 MINIMUM
  | .AAAA ADDRESS => octets 16 ADDRESS
  | .DNAME target => nameOctets target

/-- 4.1.3: the length of the data fits in the 16 bits of RDLENGTH. -/
theorem rdataOctets_length_lt {c : CLASS} (data : RDATA c) : (rdataOctets data).length < 2 ^ 16 := by
  cases data with
  | A => simp [rdataOctets, octets_length]
  | NS name => have := nameOctets_length_le name; simp only [rdataOctets]; omega
  | CNAME name => have := nameOctets_length_le name; simp only [rdataOctets]; omega
  | SOA m r =>
    have := nameOctets_length_le m
    have := nameOctets_length_le r
    simp only [rdataOctets, List.length_append, octets_length]
    omega
  | AAAA => simp [rdataOctets, octets_length]
  | DNAME name => have := nameOctets_length_le name; simp only [rdataOctets]; omega

/-- 4.1.3: a resource record as octets, without compression: NAME, TYPE, CLASS, TTL, RDLENGTH and RDATA. -/
def rrOctets (rr : RR) : List UInt8 :=
  nameOctets rr.NAME ++ octets 2 rr.TYPE.value ++ octets 2 rr.CLASS.value ++ octets 4 (Rfc2181.fieldOfTTL rr.TTL) ++
    octets 2 (BitVec.ofNatLT (rdataOctets rr.RDATA).length (rdataOctets_length_lt rr.RDATA)) ++ rdataOctets rr.RDATA

/-- 4.1.4: a pointer: two bits that are ones, and the offset from the start of the message. -/
def pointerOctets (OFFSET : BitVec 14) : List UInt8 := octets 2 (0b11#2 ++ OFFSET)

/--
4.1.4: the octets of `message` from `start` up to `stop` represent the domain name with the labels `labels`. They are
a sequence of labels that ends in a zero octet or in a pointer, or a pointer alone. A pointer stands for the labels
that are represented at its offset, which is before the pointer.
-/
inductive Represents (message : List UInt8) : (start stop : Nat) → (labels : List Label) → Prop
  | zero {start} : message[start]? = some 0 → Represents message start (start + 1) []
  | label {start stop label labels} :
      message.extract start (start + 1 + label.octets.length) = labelOctets label →
      Represents message (start + 1 + label.octets.length) stop labels →
      Represents message start stop (label :: labels)
  | pointer {start stop labels} {OFFSET : BitVec 14} :
      message.extract start (start + 2) = pointerOctets OFFSET → OFFSET.toNat < start →
      Represents message OFFSET.toNat stop labels → Represents message start (start + 2) labels

/-- 4.1.4: a name without compression is read back from any message that contains its octets. -/
theorem represents_nameOctets (name : Name) (before after : List UInt8) :
    Represents (before ++ nameOctets name ++ after) before.length (before.length + (nameOctets name).length)
      name.labels := by
  simp only [nameOctets]
  induction name.labels generalizing before with
  | nil => exact .zero (by simp)
  | cons label labels ih =>
    have h := ih (before ++ labelOctets label)
    have len : (labelOctets label).length = 1 + label.octets.length := by simp [labelOctets]; omega
    apply Represents.label
    · rw [Nat.add_assoc, ← len]
      simp [List.extract_eq_take_drop]
    · simpa [len, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem getElem?_of_extract {message rest : List UInt8} {start stop : Nat} {octet : UInt8}
    (h : message.extract start stop = octet :: rest) : message[start]? = some octet := by
  have := congrArg List.head? h
  rw [List.extract_eq_take_drop, List.head?_take, List.head?_drop] at this
  split at this <;> simp_all

private theorem pointerOctets_eq (OFFSET : BitVec 14) :
    ∃ high low, pointerOctets OFFSET = [high, low] ∧ 192 ≤ high.toNat ∧
      OFFSET.toNat = (high.toNat - 192) * 256 + low.toNat := by
  have sum := Nat.two_pow_add_eq_or_of_lt OFFSET.isLt 3
  have := OFFSET.isLt
  refine ⟨_, _, rfl, ?_, ?_⟩ <;>
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_append, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← sum] <;>
    omega

/-- 4.1.4: the octets from an offset represent at most one name, and end at one place. -/
theorem Represents.unique {message : List UInt8} {start stop stop' : Nat} {labels labels' : List Label}
    (h : Represents message start stop labels) (h' : Represents message start stop' labels') :
    stop = stop' ∧ labels = labels' := by
  -- The two high order bits of the first octet tell the three forms apart.
  have first (label : Label) : 0 < (UInt8.ofNatLT label.octets.length
      (Nat.lt_of_le_of_lt label.length_le (by decide))).toNat ∧ label.octets.length < 64 := by
    have := label.length_pos
    have := label.length_le
    simp; omega
  induction h generalizing stop' labels' with
  | zero h =>
    cases h' with
    | zero => exact ⟨rfl, rfl⟩
    | @label _ _ label _ e =>
      have := (getElem?_of_extract e).symm.trans h
      have := first label
      simp [← UInt8.toNat_inj] at *
      simp_all
    | @pointer _ _ _ OFFSET e =>
      obtain ⟨high, low, eq, le, _⟩ := pointerOctets_eq OFFSET
      have := (getElem?_of_extract (e.trans eq)).symm.trans h
      simp_all
  | @label start _ label _ e _ ih =>
    cases h' with
    | zero h =>
      have := (getElem?_of_extract e).symm.trans h
      have := first label
      simp [← UInt8.toNat_inj] at *
      simp_all
    | @label _ _ label' _ e' r' =>
      have len : label.octets.length = label'.octets.length := by
        have := (getElem?_of_extract e).symm.trans (getElem?_of_extract e')
        simpa [← UInt8.toNat_inj] using this
      have eq : label = label' := by
        rw [← len, e] at e'
        have := (List.cons.inj e').2
        cases label; cases label'; simp_all
      subst eq
      obtain ⟨rfl, rfl⟩ := ih r'
      exact ⟨rfl, rfl⟩
    | @pointer _ _ _ OFFSET e' =>
      obtain ⟨high, low, eq, le, _⟩ := pointerOctets_eq OFFSET
      have := (getElem?_of_extract e).symm.trans (getElem?_of_extract (e'.trans eq))
      have := first label
      simp [← UInt8.toNat_inj] at *
      omega
  | @pointer start _ _ OFFSET e _ _ ih =>
    obtain ⟨high, low, eq, le, value⟩ := pointerOctets_eq OFFSET
    cases h' with
    | zero h =>
      have := (getElem?_of_extract (e.trans eq)).symm.trans h
      simp_all
    | @label _ _ label _ e' =>
      have := (getElem?_of_extract e').symm.trans (getElem?_of_extract (e.trans eq))
      have := first label
      simp [← UInt8.toNat_inj] at *
      omega
    | @pointer _ _ _ OFFSET' e' _ r' =>
      obtain ⟨high', low', eq', _, value'⟩ := pointerOctets_eq OFFSET'
      have both := (eq.symm.trans e.symm).trans (e'.trans eq')
      have same : OFFSET = OFFSET' := by
        apply BitVec.eq_of_toNat_eq
        simp_all
      subst same
      exact ⟨rfl, (ih r').2⟩

section Example
/-! 4.1.4: the example of the text, with the domain names F.ISI.ARPA, FOO.F.ISI.ARPA, ARPA and the root. -/

private def F : Label := ⟨[0x46], by decide, by decide⟩
private def ISI : Label := ⟨[0x49, 0x53, 0x49], by decide, by decide⟩
private def ARPA : Label := ⟨[0x41, 0x52, 0x50, 0x41], by decide, by decide⟩
private def FOO : Label := ⟨[0x46, 0x4F, 0x4F], by decide, by decide⟩

/-- The octets at 20, 40, 64 and 92 are those of the text, and the others are zero. -/
private def message : List UInt8 :=
  List.replicate 20 0 ++ [1, 0x46, 3, 0x49, 0x53, 0x49, 4, 0x41, 0x52, 0x50, 0x41, 0] ++ List.replicate 8 0 ++
  [3, 0x46, 0x4F, 0x4F, 0b11000000, 20] ++ List.replicate 18 0 ++ [0b11000000, 26] ++ List.replicate 27 0

private theorem at26 : Represents message 26 32 [ARPA] := .label (by decide) (.zero (by decide))
private theorem at20 : Represents message 20 32 [F, ISI, ARPA] := .label (by decide) (.label (by decide) at26)

example : Represents message 40 46 [FOO, F, ISI, ARPA] :=
  .label (by decide) (.pointer (OFFSET := 20) (by decide) (by decide) at20)
example : Represents message 64 66 [ARPA] := .pointer (OFFSET := 26) (by decide) (by decide) at26
example : Represents message 92 93 [] := .zero (by decide)

end Example

end DNS.RFC.Rfc1035
