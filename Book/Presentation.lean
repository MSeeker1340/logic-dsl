import VersoManual

open Lean Verso.Genre Verso.Doc Verso.Doc.Elab VersoLiterate
open Lean.Doc.Syntax PartElabM
open SubVerso.Highlighting

namespace Book.Presentation

private def docStart? (input : Parser.InputContext) (env : Environment)
    (start stop : String.Pos.Raw) : Option String.Pos.Raw := Id.run do
  let source := input.inputString
  let mut pos := stop
  while pos > start do
    pos := pos.prev source
    if String.Pos.Raw.substrEq source pos "/--" 0 3 then
      let state := (Parser.mkParserState source).setPos ⟨pos.byteIdx + 2⟩
      let parsed := (Parser.finishCommentBlock false 1).run input { env, options := {} }
        (Parser.getTokenTable env) state
      if !parsed.hasError && parsed.pos == stop then
        return some pos
  return none

/-- Rejoin Verso's highlighted fragments with the exact declaration comments from the source. -/
private def restoreDocComments (input : Parser.InputContext) (env : Environment)
    (item : ModuleItem') : Except String ModuleItem' := do
  unless item.code.any (fun | .markdown .. | .verso .. => true | _ => false) do
    return item
  let some (start, stop) := item.range | throw "missing source range for a declaration comment"
  let start := input.fileMap.ofPosition start
  let mut pos := input.fileMap.ofPosition stop
  let mut listing := Highlighted.empty
  for fragment in item.code.reverse do
    match fragment with
    | .highlighted code =>
      let text := code.toString
      -- Highlighting can normalize identifiers, so align whitespace before the first newline
      -- from the source line boundary when the doc comment ends on its own line.
      pos := match text.splitOn "\n" with
        | first :: next :: rest =>
          if first.trimAscii.isEmpty then
            let line := (input.fileMap.toPosition pos).line - (next :: rest).length
            (input.fileMap.lineStart (line + 1)).unoffsetBy ⟨1 + first.utf8ByteSize⟩
          else pos.unoffsetBy ⟨text.utf8ByteSize⟩
        | _ => pos.unoffsetBy ⟨text.utf8ByteSize⟩
      listing := code ++ listing
    | .markdown .. | .verso .. =>
      let some begin := docStart? input env start pos
        | throw s!"cannot recover declaration comment ending at {repr (input.fileMap.toPosition pos)}"
      let comment := String.Pos.Raw.extract input.inputString begin pos
      listing := Highlighted.token ⟨.blockComment, comment⟩ ++ listing
      pos := begin
    | _ => throw "unexpected prose inside a declaration listing"
  return { item with code := #[.highlighted listing] }

@[instance_reducible]
private def tutorialLiterate : LoadLiterate Manual :=
  let manualLiterate : LoadLiterate Manual := inferInstance
  { manualLiterate with
    block := fun goI goB container contents =>
      match container with
      | .highlighted _ => manualLiterate.block goI goB container contents
      | .data data =>
        if let .ok message := data.getObjVal? "commandOutput" >>= fromJson? then
          Verso.Code.External.ExternalCode.leanOutputBlock message
        else manualLiterate.block goI goB container contents }

/-- Render Lean's output below each evaluation or DSL document. -/
def tutorialListing (source title : String) (hideSetup : Bool) : VersoDoc Manual :=
  let mod := loadJsonString! source
  let setup := #[`Lean.Parser.Module.header, `Lean.Parser.Command.set_option,
    `Lean.Parser.Command.namespace, `Lean.Parser.Command.open, `Lean.Parser.Command.end]
  let contents := mod.contents.filterMap fun item =>
    if hideSetup && setup.contains item.kind then none
    else if item.kind != `Lean.Parser.Command.eval && !item.kind.getString!.startsWith "commandDsl" then
      some item
    else
      let messages := item.code.flatMap fun
        | .highlighted code => (Verso.Code.External.allInfo code).filterMap fun (message, _) =>
            if message.severity == .info then some message else none
        | _ => #[]
      if messages.isEmpty then some item
      else
        let output : LitVersoModuleDocs.Snippet := {
          text := messages.map fun message =>
            .other (.data (Json.mkObj [("commandOutput", toJson message)])) #[] }
        some { item with code := item.code.push (.modDoc output) }
  letI := tutorialLiterate
  modToPage! { mod with contents }
    #[.text title] title none

@[part_command Lean.Doc.Syntax.command]
meta def includeTutorial : PartCommand := fun stx => do
    let (args, hideSetup) ← match stx with
      | `(block|command{includeTutorial $args* }) => pure (args, true)
      | `(block|command{includeListing $args* }) => pure (args, false)
      | _ => Lean.Elab.throwUnsupportedSyntax
    let {path, level, modName, title} ← Verso.ArgParse.parseThe Manual.IncludeLiterateConfig (← parseArgs args)
    let source ← loadModuleJson path.getString modName.getId.toString
    let module := loadJsonString! source
    let sourcePath := Lean.modToFilePath ⟨path.getString⟩ modName.getId "lean"
    let input := Parser.mkInputContext (← IO.FS.readFile sourcePath) sourcePath.toString
    let env ← getEnv
    let contents ← module.contents.mapM fun item =>
      match restoreDocComments input env item with
      | .ok item => pure item
      | .error message => throwErrorAt modName "{sourcePath}: {message}"
    let source := (Json.mkObj [
      ("module", toJson module.name.toString),
      ("items", toJson (exportItems contents)),
      ("images", toJson module.images)]).compress
    let name ← mkFreshUserName (modName.getId ++ `tutorial)
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``VersoDoc) (mkConst ``Manual)
      value := mkApp3 (mkConst ``tutorialListing) (mkStrLit source) (mkStrLit title.getString)
        (toExpr hideSetup)
      hints := .regular 0, safety := .safe }
    if let some n := level then
      closePartsUntil n.getNat (← getRef).getHeadInfo.getPos!
    addPart <| .included (mkIdentFrom modName name)

end Book.Presentation
