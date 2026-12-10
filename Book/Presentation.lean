import VersoManual

open Lean Verso.Genre Verso.Doc Verso.Doc.Elab VersoLiterate
open Lean.Doc.Syntax PartElabM

namespace Book.Presentation

/-- Render a tutorial listing with the commands that set up its Lean file omitted. -/
def tutorialListing (source title : String) : VersoDoc Manual :=
  let mod := loadJsonString! source
  let setup := #[`Lean.Parser.Module.header, `Lean.Parser.Command.set_option,
    `Lean.Parser.Command.namespace, `Lean.Parser.Command.open, `Lean.Parser.Command.end]
  modToPage! { mod with contents := mod.contents.filter fun item => !setup.contains item.kind }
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
