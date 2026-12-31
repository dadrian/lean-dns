import DNS.Host

/-!
# Lemmas on names, for the proof of the lookup theorem

This file is ours. It has what the proof of `lookup_eq_addresses` needs of names: the order of subdomains, and
the list of the ancestors of a name, which both algorithms search. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS.RFC.Rfc1034

theorem equiv_iff {a b : Name} : a ≈ b ↔ Rfc4343.foldName a = Rfc4343.foldName b := Iff.rfl

theorem IsSubdomain.refl (name : Name) : IsSubdomain name name := List.suffix_refl _

theorem IsSubdomain.trans {a b c : Name} (ab : IsSubdomain a b) (bc : IsSubdomain b c) : IsSubdomain a c :=
  List.IsSuffix.trans bc ab

theorem IsSubdomain.of_equiv {a b : Name} (h : a ≈ b) : IsSubdomain a b := by
  unfold IsSubdomain
  rw [equiv_iff.1 h]
  exact List.suffix_refl _

/-- Every name is in the domain of the root. -/
theorem IsSubdomain.root (name : Name) : IsSubdomain name Name.root := List.nil_suffix

theorem IsSubdomain.congr_left {a b c : Name} (h : a ≈ b) (ac : IsSubdomain a c) : IsSubdomain b c :=
  (IsSubdomain.of_equiv (Setoid.symm h)).trans ac

theorem IsSubdomain.congr_right {a b c : Name} (h : b ≈ c) (ab : IsSubdomain a b) : IsSubdomain a c :=
  ab.trans (IsSubdomain.of_equiv h)

/-- Two domains that are in each other have the same name. -/
theorem IsSubdomain.antisymm {a b : Name} (ab : IsSubdomain a b) (ba : IsSubdomain b a) : a ≈ b :=
  (List.IsSuffix.eq_of_length_le ba ab.length_le)

/-- The domains that a name is in are in line: of two of them, one is in the other. -/
theorem IsSubdomain.total {name a b : Name} (ha : IsSubdomain name a) (hb : IsSubdomain name b) :
    IsSubdomain a b ∨ IsSubdomain b a := by
  unfold IsSubdomain at *
  rcases Nat.le_total (Rfc4343.foldName a).length (Rfc4343.foldName b).length with le | le
  · exact .inr (List.suffix_of_suffix_length_le ha hb le)
  · exact .inl (List.suffix_of_suffix_length_le hb ha le)

/-- A subdomain has at least as many labels. -/
theorem IsSubdomain.length_le {a b : Name} (ab : IsSubdomain a b) : b.labels.length ≤ a.labels.length := by
  simpa [Rfc4343.foldName] using List.IsSuffix.length_le ab

theorem length_eq_of_equiv {a b : Name} (h : a ≈ b) : a.labels.length = b.labels.length := by
  simpa [Rfc4343.foldName] using congrArg List.length (equiv_iff.1 h)

/-- A proper subdomain has more labels. -/
theorem IsSubdomain.length_lt {a b : Name} (ab : IsSubdomain a b) (ne : ¬ a ≈ b) :
    b.labels.length < a.labels.length := by
  rcases Nat.lt_or_ge b.labels.length a.labels.length with lt | ge
  · exact lt
  · refine absurd (Setoid.symm (List.IsSuffix.eq_of_length_le ab ?_) : a ≈ b) ne
    simpa [Rfc4343.foldName] using ge

/-- A name is the root's if it has the root in its domain. -/
theorem equiv_root_of_isSubdomain {name : Name} (h : IsSubdomain Name.root name) : name ≈ Name.root :=
  IsSubdomain.antisymm (IsSubdomain.root name) h

/-! ## The ancestors of a name -/

theorem mem_ancestorsOf {labels : List Label} {h} {l : List Label} (suffix : l <:+ labels) :
    ∃ a ∈ ancestorsOf labels h, a.labels = l := by
  induction labels with
  | nil =>
    obtain rfl := List.suffix_nil.1 suffix
    exact ⟨⟨[], h⟩, by simp [ancestorsOf], rfl⟩
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 suffix with rfl | below
    · exact ⟨⟨x :: xs, h⟩, by simp [ancestorsOf], rfl⟩
    · obtain ⟨a, mem, eq⟩ := ih (h := by simp at h; omega) below
      exact ⟨a, by simp [ancestorsOf, mem], eq⟩

theorem labels_of_mem_ancestorsOf {labels : List Label} {h} {a : Name} (mem : a ∈ ancestorsOf labels h) :
    a.labels <:+ labels := by
  induction labels with
  | nil =>
    simp only [ancestorsOf, List.mem_singleton] at mem
    subst mem
    exact List.suffix_refl _
  | cons x xs ih =>
    simp only [ancestorsOf, List.mem_cons] at mem
    rcases mem with rfl | mem
    · exact List.suffix_refl _
    · exact (ih mem).trans (List.suffix_cons x xs)

theorem ancestorsOf_pairwise (labels : List Label) (h) :
    (ancestorsOf labels h).Pairwise fun a b => b.labels <:+ a.labels := by
  induction labels with
  | nil => simp [ancestorsOf]
  | cons x xs ih =>
    simp only [ancestorsOf, List.pairwise_cons]
    exact ⟨fun b mem => (labels_of_mem_ancestorsOf mem).trans (List.suffix_cons x xs), ih _⟩

theorem isSubdomain_of_labels {a b : Name} (h : b.labels <:+ a.labels) : IsSubdomain a b := by
  obtain ⟨t, eq⟩ := h
  exact ⟨t.map Rfc4343.foldLabel, by simp [Rfc4343.foldName, ← eq]⟩

/-- The name is in the domain of each of its ancestors. -/
theorem isSubdomain_of_mem_ancestors {name a : Name} (mem : a ∈ ancestors name) : IsSubdomain name a :=
  isSubdomain_of_labels (labels_of_mem_ancestorsOf mem)

/-- Each domain that the name is in has its name among the ancestors, up to the case of the letters. -/
theorem exists_mem_ancestors {name b : Name} (h : IsSubdomain name b) : ∃ a ∈ ancestors name, a ≈ b := by
  obtain ⟨t, eq⟩ := h
  obtain ⟨l₁, l₂, split, -, fold⟩ := List.map_eq_append_iff.1 eq.symm
  obtain ⟨a, mem, labels⟩ := mem_ancestorsOf (h := name.length_le) (l := l₂) ⟨l₁, split.symm⟩
  exact ⟨a, mem, by simp [equiv_iff, Rfc4343.foldName, labels, fold]⟩

/--
The ancestors are listed from the name up to the root: where the list is split at one of them, the name is in the
domains before it, which are in its domain, and it is in the domains after it.
-/
theorem ancestors_split {name a : Name} {before after : List Name} (eq : ancestors name = before ++ a :: after) :
    (∀ x ∈ before, IsSubdomain x a) ∧ (∀ x ∈ after, IsSubdomain a x) := by
  have pairwise := ancestorsOf_pairwise name.labels name.length_le
  rw [show ancestorsOf name.labels name.length_le = before ++ a :: after from eq, List.pairwise_append] at pairwise
  obtain ⟨-, tail, cross⟩ := pairwise
  exact ⟨fun x mem => isSubdomain_of_labels (cross x mem a (by simp)),
    fun x mem => isSubdomain_of_labels ((List.pairwise_cons.1 tail).1 x mem)⟩

/-! ## The question of a query (RFC 9156) -/

/-- CHILD is a domain that the name is in, and has the labels that were asked for. -/
theorem child_spec {QNAME child : Name} {ANCESTOR added : Nat}
    (h : Rfc9156.CHILD QNAME ANCESTOR added = some child) :
    IsSubdomain QNAME child ∧ child.labels.length = ANCESTOR + 1 + added := by
  have mem : child ∈ ancestors QNAME := List.mem_reverse.1 (List.mem_of_getElem? h)
  obtain ⟨labels, le⟩ := Rfc9156.CHILD_labels h
  refine ⟨isSubdomain_of_mem_ancestors mem, ?_⟩
  rw [labels, List.length_drop]
  omega

/--
The question of a query is the original one, or it asks for the type A at a domain that the name is in, which has
more labels than the zone of the name servers.
-/
theorem question_cases (QNAME : Name) (QTYPE : TYPE) (ANCESTOR added : Nat) :
    Rfc9156.question QNAME QTYPE ANCESTOR added = (QNAME, QTYPE) ∨
    ∃ child, Rfc9156.question QNAME QTYPE ANCESTOR added = (child, .A) ∧ (child, TYPE.A) ≠ (QNAME, QTYPE) ∧
      IsSubdomain QNAME child ∧ child.labels.length = ANCESTOR + 1 + added := by
  unfold Rfc9156.question
  split
  · next child found =>
    by_cases whole : (child, Rfc9156.selected) = (QNAME, QTYPE)
    · exact .inl whole
    · exact .inr ⟨child, rfl, whole, child_spec found⟩
  · exact .inl rfl

/-- A zone at or above the name, with no more labels than the zone of the name servers, is at or above CHILD. -/
theorem child_below {QNAME child origin : Name} {ANCESTOR added : Nat} (below : IsSubdomain QNAME child)
    (labels : child.labels.length = ANCESTOR + 1 + added) (sub : IsSubdomain QNAME origin)
    (le : origin.labels.length ≤ ANCESTOR) : IsSubdomain child origin := by
  rcases IsSubdomain.total below sub with h | h
  · exact h
  · have := h.length_le
    omega

/-- The resolver goes on as RFC 1034, 5.3.3, has it when the question is the original one. -/
theorem ite_whole {α : Sort _} (x : Name × TYPE) (a b : α) : (if x ≠ x then a else b) = b := by simp

end DNS.RFC.Rfc1034

namespace DNS

/-- A response that the resolver got came from the address: a query that it does not send gets none. -/
theorem of_asked {α : Type} {c : Prop} [Decidable c] {x : Option α} {p : α → Bool} {r : α}
    (h : (if c then none else x.filter p) = some r) : x = some r := by
  split at h
  · cases h
  · cases x with
    | none => cases h
    | some y =>
      simp only [Option.filter] at h
      split at h
      · exact h
      · cases h

end DNS

/-! ## The substitution of a DNAME record (RFC 6672, 2.2) -/

namespace DNS.RFC.Rfc6672
open Rfc1034

theorem IsBelow.congr_left {a b owner : Name} (h : a ≈ b) (below : IsBelow a owner) : IsBelow b owner :=
  ⟨below.1.congr_left h, fun eq => below.2 (Setoid.trans h eq)⟩

theorem IsBelow.congr_right {a owner other : Name} (h : owner ≈ other) (below : IsBelow a owner) :
    IsBelow a other :=
  ⟨below.1.congr_right h, fun eq => below.2 (Setoid.trans eq (Setoid.symm h))⟩

/-- A name below a name has more labels. -/
theorem IsBelow.length_lt {a owner : Name} (below : IsBelow a owner) : owner.labels.length < a.labels.length :=
  below.1.length_lt below.2

/-- A name in the domain of a name below the owner is below the owner. -/
theorem IsBelow.of_subdomain {a b owner : Name} (sub : IsSubdomain a b) (below : IsBelow b owner) :
    IsBelow a owner :=
  ⟨sub.trans below.1, fun eq => by
    have := sub.length_le
    have := below.length_lt
    have := length_eq_of_equiv eq
    omega⟩

/-- Of two names that have a name in their domains, one is below the other, or they are the same. -/
theorem IsBelow.total {name a b : Name} (ha : IsSubdomain name a) (hb : IsSubdomain name b) :
    a ≈ b ∨ IsBelow a b ∨ IsBelow b a := by
  by_cases eq : a ≈ b
  · exact .inl eq
  · rcases IsSubdomain.total ha hb with sub | sub
    · exact .inr (.inl ⟨sub, eq⟩)
    · exact .inr (.inr ⟨sub, fun h => eq (Setoid.symm h)⟩)

theorem substitute_eq_some {name owner target result : Name} (h : substitute name owner target = some result) :
    IsBelow name owner ∧
      result.labels = name.labels.take (name.labels.length - owner.labels.length) ++ target.labels := by
  unfold substitute at h
  split at h
  · next below =>
    dsimp only at h
    split at h
    · cases h
      exact ⟨below, rfl⟩
    · cases h
  · cases h

private theorem lengths_of_equiv {a b : Name} (h : a ≈ b) :
    a.labels.map (·.octets.length + 1) = b.labels.map (·.octets.length + 1) := by
  have := congrArg (List.map fun l : List UInt8 => l.length + 1) (equiv_iff.1 h)
  simpa [Rfc4343.foldName, Rfc4343.foldLabel, Function.comp_def] using this

/--
The substitution does not depend on the case of the name: for the same name in another case it gives the same
name, in another case, and it is too long for both or for neither.
-/
theorem substitute_congr {a b owner target result : Name} (eq : a ≈ b)
    (h : substitute a owner target = some result) :
    ∃ other, substitute b owner target = some other ∧ result ≈ other := by
  obtain ⟨below, labels⟩ := substitute_eq_some h
  have length := length_eq_of_equiv eq
  have sum : (((b.labels.take (b.labels.length - owner.labels.length) ++ target.labels).map
      (·.octets.length + 1)).sum + 1 ≤ 255) := by
    have := result.length_le
    rw [labels, length] at this
    rw [List.map_append, List.map_take] at this ⊢
    rwa [← lengths_of_equiv eq]
  refine ⟨⟨_, sum⟩, ?_, ?_⟩
  · unfold substitute
    simp only [below.congr_left eq, ↓reduceIte, sum, ↓reduceDIte]
  · rw [equiv_iff]
    simp only [Rfc4343.foldName, labels, List.map_append, List.map_take, length]
    have := equiv_iff.1 eq
    simp only [Rfc4343.foldName] at this
    rw [this]

theorem type_of_dname? {rr : RR} {target : Name} (h : DNAME? rr = some target) : rr.TYPE = .DNAME := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> first | rfl | cases h

theorem dname?_of_type {rr : RR} (h : rr.TYPE = .DNAME) : ∃ target, DNAME? rr = some target := by
  obtain ⟨_, _, _, data⟩ := rr
  cases data <;> first | exact ⟨_, rfl⟩ | cases h

/-- A record that redirects a name is a DNAME record above it, and the name is that of the substitution. -/
theorem redirected_eq_some {name result : Name} {rr : RR} (h : redirected name rr = some result) :
    rr.TYPE = .DNAME ∧ IsBelow name rr.NAME ∧
      ∃ target, DNAME? rr = some target ∧ substitute name rr.NAME target = some result := by
  obtain ⟨target, dname, sub⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨type_of_dname? dname, (substitute_eq_some sub).1, target, dname, sub⟩

theorem redirected_congr {a b result : Name} {rr : RR} (eq : a ≈ b) (h : redirected a rr = some result) :
    ∃ other, redirected b rr = some other ∧ result ≈ other := by
  obtain ⟨target, dname, sub⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨other, sub', same⟩ := substitute_congr eq sub
  exact ⟨other, by simp [redirected, dname, sub'], same⟩

/-- The record that is synthesized for a name: a CNAME record at the name, for the name of the substitution. -/
theorem synthesized_eq_some {name : Name} {dname rr : RR} (h : synthesized dname name = some rr) :
    ∃ target, redirected name dname = some target ∧ rr = synthesize dname name target := by
  obtain ⟨target, redirected, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨target, redirected, rfl⟩

end DNS.RFC.Rfc6672
