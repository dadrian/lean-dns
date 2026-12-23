import DNS.Lookup.Zones

/-!
# The levels of `Network.Reachable`, for the proof of the lookup theorem

This file is ours. `Network.Reachable` is inductive, so a zone is reached in a number of steps. The proof that a
lookup does not fail is by induction on that number, which this file makes explicit: `Network.ReachableAt` is
`Network.Reachable` within a level. `PROOF-PLAN.md` has the plan of the proof.
-/
namespace DNS
open RFC Rfc1034 Rfc4592

/--
`Network.Reachable`, within a level. The root zone is reached at every level. A zone is reached at the level
above that of its parent and, if the parent has no address for the name server, of the zones on the way to the
name of the name server.
-/
inductive Network.ReachableAt (net : Network) (db : Database) : Nat → Zone → Prop
  | root {level zone a} : zone ∈ db.zones → zone.origin ≈ Name.root → a ∈ net.SBELT → net.Works a zone →
      net.ReachableAt db level zone
  | delegated {level parent zone ns host a} : net.ReachableAt db level parent → zone ∈ db.zones →
      Zone.IsCut parent zone.origin → ns ∈ parent.RRs → ns.NAME ≈ zone.origin → ns.RDATA = .NS host →
      db.Offers host a → net.Works a zone →
      ((¬ ∃ rr ∈ parent.RRs, IsAddressFor rr ns) →
        ∀ other, db.Reaches host other → net.ReachableAt db level other) →
      net.ReachableAt db (level + 1) zone

theorem Network.ReachableAt.mem {net : Network} {db : Database} {level : Nat} {zone : Zone}
    (h : net.ReachableAt db level zone) : zone ∈ db.zones := by
  cases h <;> assumption

/-- A zone that is reached within a level is reached within every higher level. -/
theorem Network.ReachableAt.mono {net : Network} {db : Database} {level higher : Nat} {zone : Zone}
    (h : net.ReachableAt db level zone) (le : level ≤ higher) : net.ReachableAt db higher zone := by
  induction h generalizing higher with
  | root mem top sbelt works => exact .root mem top sbelt works
  | delegated _ mem cut ns_mem at_cut data offers works _ ih_parent ih_way =>
    obtain ⟨higher, rfl⟩ : ∃ k, higher = k + 1 := ⟨higher - 1, by omega⟩
    exact .delegated (ih_parent (by omega)) mem cut ns_mem at_cut data offers works
      fun none other reaches => ih_way none other reaches (by omega)

theorem Network.ReachableAt.reachable {net : Network} {db : Database} {level : Nat} {zone : Zone}
    (h : net.ReachableAt db level zone) : net.Reachable db zone := by
  induction h with
  | root mem top sbelt works => exact .root mem top sbelt works
  | delegated _ mem cut ns_mem at_cut data offers works _ ih_parent ih_way =>
    exact .delegated ih_parent mem cut ns_mem at_cut data offers works ih_way

/-- Zones of a list that are each reached within some level are all reached within one level. -/
theorem Network.ReachableAt.uniform {net : Network} {db : Database} (zones : List Zone) (p : Zone → Prop)
    (h : ∀ zone ∈ zones, p zone → ∃ level, net.ReachableAt db level zone) :
    ∃ level, ∀ zone ∈ zones, p zone → net.ReachableAt db level zone := by
  induction zones with
  | nil => exact ⟨0, fun _ mem => absurd mem List.not_mem_nil⟩
  | cons zone rest ih =>
    obtain ⟨level, all⟩ := ih fun zone mem => h zone (List.mem_cons_of_mem _ mem)
    by_cases holds : p zone
    · obtain ⟨level', first⟩ := h zone List.mem_cons_self holds
      refine ⟨max level level', fun other mem p_other => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact first.mono (Nat.le_max_right _ _)
      · exact (all other mem p_other).mono (Nat.le_max_left _ _)
    · refine ⟨level, fun other mem p_other => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact absurd p_other holds
      · exact all other mem p_other

/-- A zone that can be reached is reached within some level. -/
theorem Network.Reachable.level {net : Network} {db : Database} {zone : Zone} (h : net.Reachable db zone) :
    ∃ level, net.ReachableAt db level zone := by
  induction h with
  | root mem top sbelt works => exact ⟨0, .root mem top sbelt works⟩
  | @delegated parent zone ns host a _ mem cut ns_mem at_cut data offers works _ ih_parent ih_way =>
    obtain ⟨level, to_parent⟩ := ih_parent
    by_cases glue : ∃ rr ∈ parent.RRs, IsAddressFor rr ns
    · exact ⟨level + 1, .delegated to_parent mem cut ns_mem at_cut data offers works fun none => absurd glue none⟩
    · obtain ⟨level', way⟩ := Network.ReachableAt.uniform db.zones (db.Reaches host)
        fun other _ reaches => ih_way glue other reaches
      exact ⟨max level level' + 1, .delegated (to_parent.mono (Nat.le_max_left _ _)) mem cut ns_mem at_cut data
        offers works fun _ other reaches => (way other reaches.mem reaches).mono (Nat.le_max_right _ _)⟩

/-- If the name servers serve the zones, all the zones are reached within one level. -/
theorem Network.Serves.level {net : Network} {db : Database} (serves : net.Serves db) :
    ∃ level, ∀ zone ∈ db.zones, net.ReachableAt db level zone := by
  obtain ⟨level, all⟩ := Network.ReachableAt.uniform db.zones (fun _ => True)
    fun zone mem _ => (serves.reachable zone mem).level
  exact ⟨level, fun zone mem => all zone mem trivial⟩

/-- All the zones on the way down to a name are reached within the level. -/
def Network.WayWithin (net : Network) (db : Database) (level : Nat) (name : Name) : Prop :=
  ∀ zone, db.Reaches name zone → net.ReachableAt db level zone

theorem Network.WayWithin.mono {net : Network} {db : Database} {level higher : Nat} {name : Name}
    (h : net.WayWithin db level name) (le : level ≤ higher) : net.WayWithin db higher name :=
  fun zone reaches => (h zone reaches).mono le

theorem Network.WayWithin.congr {net : Network} {db : Database} {level : Nat} {a b : Name} (eq : a ≈ b)
    (h : net.WayWithin db level a) : net.WayWithin db level b :=
  fun zone reaches => h zone (reaches.congr (Setoid.symm eq))

/-- A property of numbers that holds of one holds of a least one. -/
theorem exists_least {p : Nat → Prop} {n : Nat} (h : p n) : ∃ least, p least ∧ ∀ k < least, ¬ p k := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases below : ∃ k < n, p k
    · obtain ⟨k, lt, holds⟩ := below
      exact ih k lt holds
    · exact ⟨n, h, fun k lt holds => below ⟨k, lt, holds⟩⟩

end DNS
