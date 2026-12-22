import DNS.Basic

/-!
# RFC 4343, Domain Name System (DNS) Case Insensitivity Clarification (January 2006)

The comparison of labels and names. On both, `≈` is the comparison of this document, and `=` compares the octets.
-/
namespace DNS.RFC.Rfc4343

/-- 3: "case folding", which subtracts 0x20 from the octets of the lowercase ASCII letters. -/
def foldCase (octet : UInt8) : UInt8 :=
  if 0x61 ≤ octet ∧ octet ≤ 0x7A then octet - 0x20 else octet

/-- 3: the octets of a label, as they are compared. -/
def foldLabel (label : Label) : List UInt8 := label.octets.map foldCase

/-- 3: the labels of a name, as they are compared. -/
def foldName (name : Name) : List (List UInt8) := name.labels.map foldLabel

/-- 3: two labels match if they are equal once their case is folded. -/
instance : Setoid Label where
  r a b := foldLabel a = foldLabel b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance (a b : Label) : Decidable (a ≈ b) := inferInstanceAs (Decidable (foldLabel a = foldLabel b))

/-- 3: two names match if they have as many labels, and the labels match one by one. -/
instance : Setoid Name where
  r a b := foldName a = foldName b
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

instance (a b : Name) : Decidable (a ≈ b) := inferInstanceAs (Decidable (foldName a = foldName b))

/--
3: the rule that case folding is one way to implement. An octet matches the identical value and, if it is an ASCII
letter, the value of the same letter in the other case. It matches nothing else.
-/
theorem foldCase_eq_iff (a b : UInt8) :
    foldCase a = foldCase b ↔
      a = b ∨ (0x41 ≤ a ∧ a ≤ 0x5A ∧ b = a + 0x20) ∨ (0x61 ≤ a ∧ a ≤ 0x7A ∧ a = b + 0x20) := by
  simp only [foldCase, UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
  have := a.toNat_lt
  have := b.toNat_lt
  split <;> split <;> simp_all [UInt8.toNat_sub, UInt8.toNat_add] <;> omega

-- 3: the octets 0xDD and 0xFD do not match.
example : foldCase 0xDD ≠ foldCase 0xFD := by decide

end DNS.RFC.Rfc4343
