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
