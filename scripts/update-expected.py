#!/usr/bin/env python3
"""Rewrite expected `#guard_msgs` docstrings for `#assay` commands."""

from __future__ import annotations

import glob
import json
import os
import stat
import subprocess
import sys
import tempfile
from dataclasses import dataclass

DIFF_MARKER = "Docstring on `#guard_msgs` does not match generated message:\n\n"


@dataclass(frozen=True)
class Token:
    kind: str  # "doc", "comment", "ws", "string", "code"
    start: int
    end: int
    text: str


def tokenize(src: str) -> list[Token]:
    tokens: list[Token] = []
    n = len(src)
    i = 0
    while i < n:
        ch = src[i]
        if ch in " \t\r\n":
            j = i + 1
            while j < n and src[j] in " \t\r\n":
                j += 1
            tokens.append(Token("ws", i, j, src[i:j]))
            i = j
            continue
        if src.startswith("--", i):
            j = src.find("\n", i + 2)
            j = n if j < 0 else j
            tokens.append(Token("comment", i, j, src[i:j]))
            i = j
            continue
        if src.startswith("/-", i):
            is_doc = src.startswith("/--", i) and not src.startswith("/---", i)
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            kind = "doc" if is_doc else "comment"
            tokens.append(Token(kind, i, j, src[i:j]))
            i = j
            continue
        if ch == '"':
            j = i + 1
            while j < n:
                if src[j] == "\\":
                    j += 2
                elif src[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            tokens.append(Token("string", i, j, src[i:j]))
            i = j
            continue
        j = i + 1
        while (
            j < n
            and src[j] not in ' \t\r\n"'
            and not src.startswith("--", j)
            and not src.startswith("/-", j)
        ):
            j += 1
        tokens.append(Token("code", i, j, src[i:j]))
        i = j
    return tokens


def next_sig(tokens: list[Token], idx: int) -> int:
    while idx < len(tokens) and tokens[idx].kind in ("ws", "comment"):
        idx += 1
    return idx


def guards_assay(tokens: list[Token], guard_idx: int) -> bool:
    """Return True if `#guard_msgs` at `guard_idx` guards an `#assay` command."""
    idx = guard_idx + 1
    saw_in = False
    while idx < len(tokens):
        idx = next_sig(tokens, idx)
        if idx >= len(tokens):
            return False
        tok = tokens[idx]
        if tok.kind == "doc":
            return False
        if tok.kind == "code" and tok.text == "in":
            saw_in = True
            idx += 1
            break
        idx += 1
    if not saw_in:
        return False
    while True:
        idx = next_sig(tokens, idx)
        if idx >= len(tokens):
            return False
        tok = tokens[idx]
        if tok.kind == "code" and tok.text == "#assay":
            return True
        if tok.kind == "code" and tok.text == "set_option":
            idx += 1
            found_opt_in = False
            while idx < len(tokens):
                idx = next_sig(tokens, idx)
                if idx >= len(tokens):
                    return False
                if tokens[idx].kind == "doc":
                    return False
                if tokens[idx].kind == "code" and tokens[idx].text == "in":
                    found_opt_in = True
                    idx += 1
                    break
                idx += 1
            if not found_opt_in:
                return False
            continue
        return False


@dataclass(frozen=True)
class AssayBlock:
    replace_start: int
    guard_start: int


def find_assay_blocks(src: str) -> list[AssayBlock]:
    tokens = tokenize(src)
    blocks: list[AssayBlock] = []
    for idx, tok in enumerate(tokens):
        if tok.kind != "code" or tok.text != "#guard_msgs":
            continue
        if not guards_assay(tokens, idx):
            continue
        replace_start = tok.start
        prev = idx - 1
        while prev >= 0 and tokens[prev].kind == "ws":
            prev -= 1
        if prev >= 0 and tokens[prev].kind == "doc":
            replace_start = tokens[prev].start
        blocks.append(AssayBlock(replace_start=replace_start, guard_start=tok.start))
    return blocks


def parse_guard_diff(data: str) -> str | None:
    idx = data.find(DIFF_MARKER)
    if idx < 0:
        return None
    body = data[idx + len(DIFF_MARKER) :]
    lines: list[str] = []
    for line in body.splitlines():
        if line.startswith("-"):
            continue
        if line.startswith("+ ") or line.startswith("  "):
            lines.append(line[2:])
        elif line in ("+", " "):
            lines.append("")
        else:
            return None
    return "\n".join(lines)


def run_lean_json(path: str) -> tuple[int, list[dict], str]:
    proc = subprocess.run(
        ["lake", "env", "lean", "--json", path],
        capture_output=True,
        text=True,
        check=False,
    )
    diagnostics: list[dict] = []
    other_lines: list[str] = []
    for raw in proc.stdout.splitlines():
        stripped = raw.strip()
        if not stripped:
            continue
        try:
            diagnostics.append(json.loads(stripped))
        except json.JSONDecodeError:
            other_lines.append(raw)
    if proc.stderr.strip():
        other_lines.append(proc.stderr.strip())
    return proc.returncode, diagnostics, "\n".join(other_lines)


def update_file(path: str) -> bool:
    if not os.path.isfile(path):
        print(f"error: file not found: {path}", file=sys.stderr)
        return False
    with open(path, "r", encoding="utf-8") as fh:
        orig = fh.read()

    blocks = find_assay_blocks(orig)
    if not blocks:
        rc, diags, extra = run_lean_json(path)
        errors = [d for d in diags if d.get("severity") == "error"]
        if rc != 0 or errors:
            for err in errors:
                pos = err.get("pos") or {}
                line = pos.get("line", "?")
                col = pos.get("column", "?")
                print(f"{path}:{line}:{col}: error: {err.get('data', '')}", file=sys.stderr)
            if extra:
                print(extra, file=sys.stderr)
            return False
        return True

    stripped_parts: list[str] = []
    guard_lines: list[int] = []
    built_len = 0
    built_newlines = 0
    cursor = 0
    for blk in blocks:
        chunk = orig[cursor : blk.replace_start]
        stripped_parts.append(chunk)
        built_len += len(chunk)
        built_newlines += chunk.count("\n")
        guard_lines.append(built_newlines + 1)
        cursor = blk.guard_start
    stripped_parts.append(orig[cursor:])
    stripped_src = "".join(stripped_parts)

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp_lean = os.path.join(tmpdir, os.path.basename(path))
        with open(tmp_lean, "w", encoding="utf-8") as fh:
            fh.write(stripped_src)
        rc, diags, extra = run_lean_json(tmp_lean)

    expected_lines = set(guard_lines)
    captured: dict[int, str] = {}
    unexpected_errors: list[str] = []

    for diag in diags:
        if diag.get("severity") != "error":
            continue
        pos = diag.get("pos") or {}
        line_no = pos.get("line")
        col_no = pos.get("column", 0)
        data = diag.get("data", "")
        parsed = parse_guard_diff(data)
        if parsed is not None and line_no in expected_lines and line_no not in captured:
            captured[line_no] = parsed
        else:
            unexpected_errors.append(f"{path}:{line_no}:{col_no}: error: {data}")

    if len(captured) != len(guard_lines):
        for msg in unexpected_errors:
            print(msg, file=sys.stderr)
        missing = [ln for ln in guard_lines if ln not in captured]
        print(
            f"error: {path}: missing generated `#guard_msgs` output at stripped line(s) {missing}",
            file=sys.stderr,
        )
        if extra:
            print(extra, file=sys.stderr)
        if rc != 0:
            print(f"error: lean exited with status {rc}", file=sys.stderr)
        return False

    for ln in guard_lines:
        if not captured[ln].strip():
            print(
                f"error: {path}: empty `#guard_msgs` output at stripped line {ln}",
                file=sys.stderr,
            )
            return False

    rebuilt: list[str] = []
    cursor = 0
    for blk, ln in zip(blocks, guard_lines):
        rebuilt.append(orig[cursor : blk.replace_start])
        rebuilt.append(f"/--\n{captured[ln]}\n-/\n")
        cursor = blk.guard_start
    rebuilt.append(orig[cursor:])
    updated = "".join(rebuilt)

    # Lean 4's `#guard_msgs` re-emits guarded `error:` diagnostics alongside its diff diagnostic
    # when a docstring mismatches (e.g. `FailOnHole.lean`, `Errors.lean`). Whenever extra errors
    # appeared during capture, verify the rebuilt file cleanly passes Lean with zero errors.
    if unexpected_errors:
        with tempfile.TemporaryDirectory() as tmpdir:
            tmp_verify = os.path.join(tmpdir, os.path.basename(path))
            with open(tmp_verify, "w", encoding="utf-8") as fh:
                fh.write(updated)
            v_rc, v_diags, v_extra = run_lean_json(tmp_verify)
        v_errors = [d for d in v_diags if d.get("severity") == "error"]
        if v_rc != 0 or v_errors:
            for err in v_errors:
                pos = err.get("pos") or {}
                line = pos.get("line", "?")
                col = pos.get("column", "?")
                print(f"{path}:{line}:{col}: error: {err.get('data', '')}", file=sys.stderr)
            if v_extra:
                print(v_extra, file=sys.stderr)
            return False

    if updated != orig:
        mode = stat.S_IMODE(os.stat(path).st_mode)
        parent = os.path.dirname(os.path.abspath(path)) or "."
        fd, tmp_out = tempfile.mkstemp(prefix=".update-expected-", suffix=".lean", dir=parent)
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as fh:
                fh.write(updated)
            os.chmod(tmp_out, mode)
            os.replace(tmp_out, path)
        except Exception:
            if os.path.exists(tmp_out):
                os.unlink(tmp_out)
            raise
    return True


def main(argv: list[str]) -> int:
    paths = argv if argv else sorted(glob.glob("LeanassayTest/*.lean"))
    if not paths:
        print("error: no test files matched", file=sys.stderr)
        return 1
    ok = True
    for path in paths:
        if not update_file(path):
            ok = False
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
