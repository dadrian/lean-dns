import DNS.RFC.Rfc1034

/-!
# RFC 9156, DNS Query Name Minimisation to Improve Privacy (November 2021)

The document describes how a resolver sends a name server only as much of the name as that server needs to answer
with a delegation. This module has the question that such a query asks. The resolver of RFC 1034, 5.3.3, in
`DNS/RFC/Rfc1034/Algorithms.lean`, sends it at its step 3 and goes through the steps of section 3 there.
`DNS/RFC/Rfc9156/Requirements.lean` has what is proved of that resolver, and `DNS/RFC/Rfc9156/Examples.lean` runs
the examples of section 4.
-/
namespace DNS.RFC.Rfc9156
open Rfc1034

/--
2.1: the QTYPE of the queries that do not have the original question. It is the same for every request, so it has
no relation to the original QTYPE.
-/
def selected : TYPE := .A

/--
3: CHILD, for the original QNAME: the name of its last labels, of which there are one more than `ANCESTOR`, the
number of labels of the closest delegation point that is known, and `added` more (step 4). It is `none` when QNAME
has fewer labels.
-/
def CHILD (QNAME : Name) (ANCESTOR added : Nat) : Option Name := (ancestors QNAME).reverse[ANCESTOR + 1 + added]?

/--
2: the name and the type of the question that the resolver sends to a name server of the zone with `ANCESTOR`
labels, for the original QNAME and QTYPE, after `added` queries that the servers of this zone answered without a
referral: CHILD with the selected QTYPE (3, step 6) or, once CHILD has been the whole of QNAME, the original
question (3, step 3).
-/
def question (QNAME : Name) (QTYPE : TYPE) (ANCESTOR added : Nat) : Name × TYPE :=
  match CHILD QNAME ANCESTOR added with
  | some child => (child, selected)
  | none => (QNAME, QTYPE)

private theorem ancestorsOf_length (labels : List Label) (h) : (ancestorsOf labels h).length = labels.length + 1 := by
  induction labels with
  | nil => rfl
  | cons x xs ih => simp [ancestorsOf, ih]

private theorem ancestorsOf_drop {labels : List Label} {h} {i : Nat} {a : Name}
    (at_index : (ancestorsOf labels h)[i]? = some a) : a.labels = labels.drop i := by
  induction labels generalizing i with
  | nil =>
    cases i with
    | zero =>
      simp only [ancestorsOf, List.getElem?_cons_zero, Option.some.injEq] at at_index
      subst at_index
      rfl
    | succ i => simp [ancestorsOf] at at_index
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [ancestorsOf, List.getElem?_cons_zero, Option.some.injEq] at at_index
      subst at_index
      rfl
    | succ i =>
      simp only [ancestorsOf, List.getElem?_cons_succ] at at_index
      simpa using ih at_index

/--
3: CHILD is QNAME stripped to one label more than ANCESTOR has, and the labels added since: it has the last
`ANCESTOR + 1 + added` labels of QNAME, which has at least as many.
-/
theorem CHILD_labels {QNAME child : Name} {ANCESTOR added : Nat} (h : CHILD QNAME ANCESTOR added = some child) :
    child.labels = QNAME.labels.drop (QNAME.labels.length - (ANCESTOR + 1 + added)) ∧
      ANCESTOR + 1 + added ≤ QNAME.labels.length := by
  unfold CHILD at h
  obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.length_reverse] at lt
  rw [List.getElem?_reverse lt] at h
  have length : (ancestors QNAME).length = QNAME.labels.length + 1 := ancestorsOf_length QNAME.labels QNAME.length_le
  refine ⟨?_, by omega⟩
  rw [ancestorsOf_drop h, length]
  rfl

/--
2: a query that does not have the original question asks for CHILD with the selected QTYPE, whatever the original
QTYPE is.
-/
theorem question_part {QNAME child : Name} (QTYPE : TYPE) {ANCESTOR added : Nat}
    (h : CHILD QNAME ANCESTOR added = some child) : question QNAME QTYPE ANCESTOR added = (child, selected) := by
  simp [question, h]

/--
2: such a query shows the name server CHILD and nothing more: two requests with the same CHILD send the same
question, whatever the further labels of their names and whatever their types.
-/
theorem question_hides {QNAME QNAME' child : Name} (QTYPE QTYPE' : TYPE) {ANCESTOR added : Nat}
    (h : CHILD QNAME ANCESTOR added = some child) (h' : CHILD QNAME' ANCESTOR added = some child) :
    question QNAME QTYPE ANCESTOR added = question QNAME' QTYPE' ANCESTOR added := by
  rw [question_part QTYPE h, question_part QTYPE' h']

/--
3: the query has the original question once CHILD would be longer than QNAME (step 3): the name servers have then
been asked for the whole of QNAME with the selected QTYPE, or the closest delegation point is QNAME itself.
-/
theorem question_original (QNAME : Name) (QTYPE : TYPE) {ANCESTOR added : Nat}
    (h : QNAME.labels.length < ANCESTOR + 1 + added) : question QNAME QTYPE ANCESTOR added = (QNAME, QTYPE) := by
  have length : (ancestors QNAME).length = QNAME.labels.length + 1 := ancestorsOf_length QNAME.labels QNAME.length_le
  have none : CHILD QNAME ANCESTOR added = none := by
    unfold CHILD
    rw [List.getElem?_eq_none_iff, List.length_reverse]
    omega
  simp [question, none]

end DNS.RFC.Rfc9156
