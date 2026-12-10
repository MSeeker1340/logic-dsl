import VersoManual

open Lean Verso.Genre Verso.Doc Verso.Doc.Elab VersoLiterate
open Lean.Doc.Syntax PartElabM
open SubVerso.Highlighting

namespace Book.Presentation

private partial def stripComments : Highlighted → StateM Bool Highlighted
  | .token token => do
    if token.kind.isComment then
      set true
      return .text " "
    return .token token
  | .seq code => .seq <$> code.mapM stripComments
  | .span messages code => .span messages <$> stripComments code
  | .tactics goals start stop code => .tactics goals start stop <$> stripComments code
  | other => pure other

/-- Remove source comments and the lines they occupy on their own. -/
private def withoutComments (code : Highlighted) : Highlighted :=
  if !(stripComments code |>.run false).2 then code
  else
    code.lines.foldl (init := .empty) fun listing line =>
      let (line, hadComment) := (stripComments line).run false
      if hadComment && line.toString.trimAscii.isEmpty then listing
      else listing ++ line

@[instance_reducible]
private def tutorialLiterate : LoadLiterate Manual :=
  let manualLiterate : LoadLiterate Manual := inferInstance
  { manualLiterate with
    block := fun goI goB container contents =>
      match container with
      | .highlighted code => manualLiterate.block goI goB (.highlighted (withoutComments code)) contents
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
