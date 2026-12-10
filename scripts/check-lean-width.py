#!/usr/bin/env python3
"""Check the line width of Lean source used by the book."""

import argparse
import re
import subprocess
import sys
from pathlib import Path


MAX_COLUMNS = 72
PROSE_LINK = re.compile(r"\[[^\]\n]+\]\(https?://\S+\)")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--staged", action="store_true", help="check Git's index")
    args = parser.parse_args()

    files = subprocess.check_output(
        ["git", "ls-files", "-z", "--", "LogicDsl/*.lean"], text=True
    ).split("\0")
    failed = False
    for name in filter(None, files):
        if args.staged:
            source = subprocess.check_output(["git", "show", f":{name}"], text=True)
        else:
            source = Path(name).read_text()
        for number, line in enumerate(source.splitlines(), 1):
            columns = len(line.expandtabs(4))
            if columns > MAX_COLUMNS and not PROSE_LINK.fullmatch(line.strip()):
                print(f"{name}:{number}: {columns} columns (maximum {MAX_COLUMNS})")
                failed = True
    return int(failed)


if __name__ == "__main__":
    sys.exit(main())
