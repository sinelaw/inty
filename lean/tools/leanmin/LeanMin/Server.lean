import Lean

/-!
# leanmin-server

Elaborates one Lean file once, remembering the command state before every
command, then answers requests on stdin (one JSON object per line):

* `{"op":"try","cmd":i,"text":"..."}` elaborates `text` (a replacement for
  command `i`) in the state just before command `i`, and answers whether it
  elaborates with no error and no warning (the project builds with
  `warningAsError`), how long it took, and the messages.
* `{"op":"quit"}` exits.

On start it prints one JSON line describing every command of the file: its
byte range, syntax kind, declared name and elaboration time.

The candidate is checked exactly as `lake build` checks it: the same
elaborator, the same options (`warningAsError`), the same linters, and the
kernel, since `Elab.async` is off and the declaration is added to the
environment before we look at the messages.
-/

open Lean Elab

instance : MonadEnv (StateT Environment IO) where
  getEnv := get
  modifyEnv f := modify f

/-- The axioms used by the constants `st'` declares that `st` hasn't. -/
def newAxioms (st st' : Command.State) : IO (Array String) := do
  let mut out : Array String := #[]
  for (n, _) in st'.env.constants.map₂.toList do
    if st.env.contains n then continue
    let (axs, _) ← (collectAxioms n : StateT Environment IO (Array Name)).run st'.env
    for a in axs do
      if !out.contains a.toString then out := out.push a.toString
  return out.qsort (· < ·)

structure CmdInfo where
  start : Nat
  stop : Nat        -- end of the last token (no trailing whitespace)
  next : Nat        -- where the next command starts
  kind : String
  name : String
  ms : Nat
  ok : Bool
  axioms : Array String
deriving ToJson

def baseOpts : Options :=
  let o : Options := {}
  let o := Elab.async.set o false
  let o := warningAsError.set o true
  o

/-- The name a declaration command declares, if any. -/
def declName (stx : Syntax) : String :=
  if stx.getKind == ``Lean.Parser.Command.declaration then
    let d := stx[1]
    -- `theorem declId declSig val`, `def declId ...`, etc.
    match d[1].getOptional? with
    | _ =>
      let idStx := d[1]
      if idStx.getKind == ``Lean.Parser.Command.declId then toString idStx[0].getId
      else ""
  else ""

def declKind (stx : Syntax) : String :=
  if stx.getKind == ``Lean.Parser.Command.declaration then
    toString stx[1].getKind
  else toString stx.getKind

def hasProblems (msgs : MessageLog) : Bool :=
  msgs.toList.any fun m => m.severity == .error || m.severity == .warning

def msgsToJson (msgs : MessageLog) (limit : Nat := 5) : IO Json := do
  let mut out := #[]
  for m in msgs.toList.take limit do
    let s ← m.data.toString
    out := out.push (Json.mkObj [("sev", toJson (match m.severity with | .error => "error" | .warning => "warning" | _ => "info")),
      ("line", toJson m.pos.line), ("msg", toJson (s.take 400).copy)])
  return Json.arr out

/-- Elaborate one command (already parsed) in `st`. -/
def elabIn (ictx : Parser.InputContext) (st : Command.State) (stx : Syntax) (cmdPos : String.Pos.Raw)
    (tk? : Option IO.CancelToken := none) : IO Command.State := do
  let ctx : Command.Context := {
    cmdPos, fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none, cancelTk? := tk? }
  match (← ((Command.elabCommandTopLevel stx) ctx |>.run st).toIO') with
  | Except.ok ((), st') => return st'
  | Except.error e => throw <| IO.userError s!"internal error: {← e.toMessageData.toString}"

/-- Parse and elaborate every command of `text` in `st`. -/
def runText (fileName : String) (text : String) (st : Command.State)
    (tk? : Option IO.CancelToken := none) : IO (Command.State × MessageLog) := do
  let ictx := Parser.mkInputContext text fileName
  let mut ps : Parser.ModuleParserState := {}
  let mut st := { st with messages := {} }
  let mut all : MessageLog := {}
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let startPos := ps.pos
    let (cmd, ps', pmsgs) := Parser.parseCommand ictx pmctx ps {}
    all := all ++ pmsgs
    ps := ps'
    if Parser.isTerminalCommand cmd then break
    st ← elabIn ictx { st with messages := {} } cmd startPos tk?
    all := all ++ st.messages
    if hasProblems all then break
  return (st, all)

unsafe def main (args : List String) : IO UInt32 := do
  let [file, modName] := args | IO.eprintln "usage: leanmin-server FILE MODULE"; return 2
  let input ← IO.FS.readFile file
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let ictx := Parser.mkInputContext input file
  let (header, ps0, msgs0) ← Parser.parseHeader ictx
  let (env, msgs) ← processHeader header baseOpts msgs0 ictx (mainModule := modName.toName)
  if msgs.hasErrors then
    IO.println (toJson (Json.mkObj [("op", "error"), ("msgs", ← msgsToJson msgs)])).compress
    return 1
  let mut st := Command.mkState env {} baseOpts
  let mut ps := ps0
  let mut states : Array Command.State := #[]
  let mut infos : Array CmdInfo := #[]
  let mut nerr := 0
  repeat
    let scope := st.scopes.head!
    let pmctx := { env := st.env, options := scope.opts, currNamespace := scope.currNamespace,
                   openDecls := scope.openDecls }
    let startPos := ps.pos
    let (cmd, ps', pmsgs) := Parser.parseCommand ictx pmctx ps {}
    if Parser.isTerminalCommand cmd then break
    states := states.push st
    let t0 ← IO.monoMsNow
    let st' ← elabIn ictx { st with messages := {} } cmd startPos
    let t1 ← IO.monoMsNow
    let bad := hasProblems (pmsgs ++ st'.messages)
    if bad then nerr := nerr + 1
    let tokStart := (cmd.getPos? (canonicalOnly := false)).getD startPos
    let tokStop := (cmd.getTailPos? (canonicalOnly := false)).getD ps'.pos
    infos := infos.push {
      start := tokStart.byteIdx, stop := tokStop.byteIdx, next := ps'.pos.byteIdx,
      kind := declKind cmd, name := declName cmd, ms := t1 - t0, ok := !bad,
      axioms := ← newAxioms st st' }
    st := st'
    ps := ps'
  IO.println (toJson (Json.mkObj [("op", "ready"), ("errors", toJson nerr),
    ("cmds", toJson infos)])).compress
  (← IO.getStdout).flush
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some j := (Json.parse line).toOption | continue
    let op := (j.getObjValAs? String "op").toOption.getD ""
    if op == "quit" then break
    if op == "try" then
      let i := (j.getObjValAs? Nat "cmd").toOption.getD 0
      let text := (j.getObjValAs? String "text").toOption.getD ""
      let some st0 := states[i]? | continue
      let timeout := (j.getObjValAs? Nat "timeout").toOption.getD 0
      let tk ← IO.CancelToken.new
      let done ← IO.mkRef false
      if timeout > 0 then
        let _ ← IO.asTask (prio := .dedicated) do
          let mut waited := 0
          while waited < timeout && !(← done.get) do
            IO.sleep 20
            waited := waited + 20
          unless (← done.get) do tk.set
      let t0 ← IO.monoMsNow
      let res ← try
          let (st', msgs) ← runText file text st0 (some tk)
          pure (some (msgs, ← newAxioms st0 st'))
        catch e =>
          IO.eprintln s!"exception: {e}"
          pure none
      let t1 ← IO.monoMsNow
      done.set true
      let res := if ← tk.isSet then none else res
      let resp ← match res with
        | some (msgs, axs) => pure <| Json.mkObj [("ok", toJson !(hasProblems msgs)), ("ms", toJson (t1 - t0)),
            ("axioms", toJson axs),
            ("msgs", ← msgsToJson msgs)]
        | none => pure <| Json.mkObj [("ok", toJson false), ("ms", toJson (t1 - t0)),
            ("msgs", Json.arr #[toJson "exception"])]
      IO.println resp.compress
      (← IO.getStdout).flush
  return 0
