import VersoManual

open Lean Verso.Genre Verso.Doc Verso.Doc.Elab VersoLiterate
open Lean.Doc.Syntax PartElabM

namespace Book.Presentation

@[instance_reducible]
private def tutorialLiterate : LoadLiterate Manual :=
  let manualLiterate : LoadLiterate Manual := inferInstance
  { manualLiterate with
    block := fun goI goB container contents =>
      if let .data data := container then
        if let .ok message := data.getObjVal? "evalOutput" >>= fromJson? then
          Verso.Code.External.ExternalCode.leanOutputBlock message
        else manualLiterate.block goI goB container contents
      else manualLiterate.block goI goB container contents }

/-- Omit file setup and render each evaluation's Lean messages below the command. -/
def tutorialListing (source title : String) : VersoDoc Manual :=
  let mod := loadJsonString! source
  let setup := #[`Lean.Parser.Module.header, `Lean.Parser.Command.set_option,
    `Lean.Parser.Command.namespace, `Lean.Parser.Command.open, `Lean.Parser.Command.end]
  let contents := mod.contents.filterMap fun item =>
    if setup.contains item.kind then none
    else if item.kind != `Lean.Parser.Command.eval then some item
    else
      let messages := item.code.flatMap fun
        | .highlighted code => (Verso.Code.External.allInfo code).filterMap fun (message, _) =>
            if message.severity == .info then some message else none
        | _ => #[]
      if messages.isEmpty then some item
      else
        let output : LitVersoModuleDocs.Snippet := {
          text := messages.map fun message =>
            .other (.data (Json.mkObj [("evalOutput", toJson message)])) #[] }
        some { item with code := item.code.push (.modDoc output) }
  letI := tutorialLiterate
  modToPage! { mod with contents }
    #[.text title] title none

@[part_command Lean.Doc.Syntax.command]
meta def includeTutorial : PartCommand
  | `(block|command{includeTutorial $args* }) => do
    let {path, level, modName, title} ← Verso.ArgParse.parseThe Manual.IncludeLiterateConfig (← parseArgs args)
    let source ← loadModuleJson path.getString modName.getId.toString
    let name ← mkFreshUserName (modName.getId ++ `tutorial)
    addAndCompile <| .defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``VersoDoc) (mkConst ``Manual)
      value := mkApp2 (mkConst ``tutorialListing) (mkStrLit source) (mkStrLit title.getString)
      hints := .regular 0, safety := .safe }
    if let some n := level then
      closePartsUntil n.getNat (← getRef).getHeadInfo.getPos!
    addPart <| .included (mkIdentFrom modName name)
  | _ => Lean.Elab.throwUnsupportedSyntax

end Book.Presentation
