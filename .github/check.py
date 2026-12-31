#!/usr/bin/env python3
"""Repository checks run by CI.

  check.py sources      absence of sorry / admit / custom axiom
  check.py log FILE     fail on Lean warnings in a build log
"""
import re
import subprocess
import sys


def strip(src):
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        two = src[i:i + 2]
        c = src[i]
        if depth:
            if two == "/-":
                depth += 1; out.append("  "); i += 2
            elif two == "-/":
                depth -= 1; out.append("  "); i += 2
            else:
                out.append("\n" if c == "\n" else " "); i += 1
        elif two == "/-":
            depth = 1; out.append("  "); i += 2
        elif two == "--":
            while i < n and src[i] != "\n":
                out.append(" "); i += 1
        elif c == '"':
            out.append(" "); i += 1
            while i < n and src[i] != '"':
                if src[i] == "\\":
                    out.append(" "); i += 1
                if i < n:
                    out.append("\n" if src[i] == "\n" else " "); i += 1
            out.append(" "); i += 1
        else:
            out.append(c); i += 1
    return "".join(out)


SORRY = re.compile(r"(?<![\w.'])(?:sorry|admit|sorryAx)(?![\w'!?])")
AXIOM = re.compile(r"(?<![\w.'])axiom\s")


def sources():
    errs = []
    files = subprocess.run(["git", "ls-files", "*.lean"], check=True,
                           capture_output=True, text=True).stdout.split()
    for f in files:
        src = open(f, encoding="utf-8").read()
        for k, line in enumerate(strip(src).splitlines(), 1):
            if f != "Anthony2026Comparator/Challenge.lean" and SORRY.search(line):
                errs.append(f"{f}:{k}: sorry is not allowed")
            if AXIOM.search(line):
                errs.append(f"{f}:{k}: axiom is not allowed")
    return errs


CHALLENGE_SORRY_WARN = re.compile(
    r"^\s*warning:\s+Anthony2026Comparator/Challenge\.lean:\d+:\d+:\s+declaration uses .sorry.\s*$"
)


def log(path):
    errs = []
    for line in open(path, encoding="utf-8", errors="replace"):
        if re.match(r"\s*warning:", line) and not CHALLENGE_SORRY_WARN.match(line):
            errs.append(line.rstrip())
    return errs


if __name__ == "__main__":
    errs = sources() if sys.argv[1] == "sources" else log(sys.argv[2])
    for e in errs:
        print(e)
    sys.exit(1 if errs else 0)
