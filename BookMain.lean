import VersoManual
import Book

open Verso.Genre Manual

private def declarationDocStyle : String := r#"
.literate-docstring {
  background: color-mix(in srgb, currentColor 5%, transparent);
  border-inline-start: 3px solid color-mix(in srgb, currentColor 30%, transparent);
  margin-block: 1rem 0.375rem;
  padding: 0.625rem 0.875rem;
}
.literate-docstring > :first-child { margin-block-start: 0; }
.literate-docstring > :last-child { margin-block-end: 0; }
"#

def main := manualMain (%doc Book) (config := {
  htmlDepth := 1
  extraCss := { ⟨declarationDocStyle⟩ }
})
