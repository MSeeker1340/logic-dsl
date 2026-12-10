import VersoManual
import Book

open Verso.Genre Manual

def main := manualMain (%doc Book) (config := {htmlDepth := 1})
