import Lean

/-!
# leanmin-deps

Elaborates `FILE` (normally a copy of the project's root files with every
`example` turned into a named declaration, so its dependencies are
recorded), then prints, one JSON object per line, every constant of the
modules whose name starts with `PREFIX` and of `FILE` itself: its kind, its
module, the constants its type and value use directly, a hash of its type
(and of its value, for a definition), and where it is declared.

`leanmin.py` uses this for dead-lemma elimination (a theorem nothing
reachable from the roots uses) and to check that minimization left every
statement and every definition exactly as it was.
-/

open Lean Elab

def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

unsafe def main (args : List String) : IO UInt32 := do
  let [file, pfx] := args | IO.eprintln "usage: leanmin-deps FILE PREFIX"; return 2
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let opts := Elab.async.set ({} : Options) false
  let (env, msgs) ← Elab.runFrontend input opts file `LeanMinRoots |>.map fun e => (e, ())
  let some env := env | IO.eprintln "elaboration failed"; return 1
  let _ := msgs
  let pfxName := pfx.toName
  let mods := env.header.moduleNames
  for (n, ci) in env.constants.toList do
    let modName : Name := match env.getModuleIdxFor? n with
      | some i => mods[i.toNat]!
      | none => `LeanMinRoots
    unless pfxName.isPrefixOf modName || modName == `LeanMinRoots do continue
    let used := (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
    let used := used.foldl (fun (acc : Array Name) u => if acc.contains u then acc else acc.push u) #[]
    let range ← findDeclarationRanges? (m := CoreM) n |>.run' {fileName := file, fileMap := default} {env} |>.toIO (fun _ => IO.userError "ranges")
      |>.catchExceptions (fun _ => pure none)
    let line := match range with
      | some r => r.range.pos.line
      | none => 0
    let valHash : UInt64 := match ci with
      | .defnInfo d => hash d.value
      | _ => 0
    let j := Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson (kindOf ci)), ("module", toJson modName.toString),
      ("line", toJson line), ("internal", toJson (n.isInternalDetail)),
      ("type_hash", toJson (toString (hash ci.type))), ("value_hash", toJson (toString valHash)),
      ("used", toJson (used.map (·.toString)))]
    IO.println j.compress
  return 0
