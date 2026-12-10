import VersoManual
import Book

open Verso.Genre Manual
open Verso.Output.Html

private def themeStyles : Array Verso.Output.Html := #[
  {{<link rel="stylesheet" href="theme/theme.css"/>}},
  {{<link rel="stylesheet" href="theme/fonts/source-serif/source-serif-text.css"/>}},
  {{<link rel="stylesheet" href="theme/fonts/source-code-pro/source-code-pro.css"/>}},
  {{<link rel="stylesheet" href="theme/fonts/source-sans/source-sans-3.css"/>}},
  {{<link rel="stylesheet" href="theme/fonts/noto-sans-mono/noto-sans-mono.css"/>}}
]

-- Apply the upstream message spacing and color to Verso's standalone output blocks.
private def outputStyle : String := r#"
pre.lean-output {
  overflow-x: auto;
  margin: 0.5em 0.85em;
  padding: 0 0.45em;
}
.lean-output.information { --verso-output-info-color: #0000c0; }
"#

def main := manualMain (%doc Book) (config := {
  htmlDepth := 1
  extraFilesHtml := [("Book/Theme", "theme")]
  extraHead := themeStyles
  extraCss := { ⟨outputStyle⟩ }
})
