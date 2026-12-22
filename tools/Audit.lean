import Lean
/-!
`lake env lean --run tools/Audit.lean MODULE…` prints one line for each constant that the modules, or the modules
of `DNS` that they import, declare and that `listed` keeps: its kind (`theorem` or `definition`), name and module,
`sorry` if it rests on `sorry`, and the operations in its body that give a default where a text gives nothing.
It fails if a constant is an axiom, opaque, partial or unsafe, is replaced in compiled code without proof, or
rests on an axiom other than Lean's three and `sorry`.

Adapted from tools/Audit.lean of the note 000014-standards in https://github.com/anthropics/crypto-notes
(MIT License, Copyright (c) 2026 Anthropic PBC; see tools/LICENSE-crypto-notes).
-/
open Lean

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx]

/-- The axioms under `c`. The state holds those of the constants already visited. -/
partial def axioms (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do
  if let some s := (← get).find? c then return s
  modify (·.insert c {})
  let some info := env.find? c | return {}
  let mut s : NameSet := if info.isAxiom then NameSet.empty.insert c else {}
  let ctors := if let .inductInfo i := info then i.ctors.toArray else #[]
  for d in info.getUsedConstantsAsSet.toArray ++ ctors do
    for a in ← axioms env d do s := s.insert a
  modify (·.insert c s)
  return s

/-- Which of these operations the body of `c`, or of an auxiliary definition under its name, applies. -/
def defaults (env : Environment) (c : Name) (body : Expr) : List String :=
  let aux := body.getUsedConstants.toList.filter c.isPrefixOf |>.filterMap fun d => do
    let .defnInfo v ← env.find? d | none
    some v.value
  let uses (p : Expr → Bool) := (body :: aux).any fun e => (e.find? p).isSome
  let named (s : List String) := uses fun
    | .const (.str p t) _ => s.contains t && p != ``OfNat && p != ``Int
    | _ => false
  let on (op : Name) (types : List Name) :=
    uses fun x => x.isAppOfArity op 6 && types.any (x.getArg! 0).isConstOf
  [("index", named ["getElem!", "getD", "get!", "headD", "head!", "getLastD", "getLast!", "default"]),
   ("cut", named ["take", "drop", "extract", "zip", "zipWith", "setWidth", "ofNat", "set!", "setIfInBounds"]),
   ("toNat", uses (·.isConstOf ``Int.toNat)),
   ("sub", on ``HSub.hSub [``Nat]), ("div", uses (·.isAppOfArity ``HDiv.hDiv 6)),
   ("inv", uses (·.isAppOfArity ``Inv.inv 3))
  ].filterMap fun (s, b) => if b then some s else none

/-- Written by hand, and neither notation nor an instance nor a part of a structure. -/
def listed (env : Environment) (info : ConstantInfo) : Bool :=
  (declRangeExt.find? env info.name).isSome && !isPrivateName info.name && !info.isCtor &&
  !env.isProjectionFn info.name &&
  !info.name.components.any (fun c => c.toString.startsWith "inst" && (c.toString.toList[4]?.any (·.isUpper))) &&
  !info.type.getAppFn.constName?.any (`Lean).isPrefixOf

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map ({module := ·})) {} (loadExts := true)
  let mut seen : NameMap NameSet := {}
  let mut ok := true
  for m in env.header.moduleNames.filter fun m => mods.contains m || m.getRoot == `DNS do
    for info in env.header.moduleData[(env.getModuleIdx? m).get!]!.constants do
      let c := info.name
      -- The compiler's own copy of a definition by well-founded recursion or partial_fixpoint.
      if let .str _ "_unsafe_rec" := c then continue
      -- The index of a constructor, which Lean derives for each inductive type and compiles apart.
      if c matches .str _ "ctorIdx" | .str (.str _ "ctorIdx") "_impl" then continue
      let (ax, seen') := (axioms env c).run seen
      seen := seen'
      let bad := ax.toList.filter (!allowed.contains ·)
      let faults := [("opaque", info matches .opaqueInfo _), ("partial", info.isPartial), ("unsafe", info.isUnsafe),
        ("implemented_by", (Compiler.getImplementedBy? env c).isSome), ("extern", isExtern env c),
        (s!"axiom {bad}", !bad.isEmpty)].filter (·.2)
      for (f, _) in faults do IO.eprintln s!"{c}: {f}"; ok := false
      if listed env info then
        let d := if let .defnInfo v := info then defaults env c v.value else []
        let kind := if info.isTheorem then "theorem" else "definition"
        IO.println s!"{kind}\t{c}\t{m}\t{if ax.contains ``sorryAx then "sorry" else ""}\t{",".intercalate d}"
  return if ok then 0 else 1
