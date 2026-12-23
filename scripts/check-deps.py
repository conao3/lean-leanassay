#!/usr/bin/env python3
"""Verify that `plausible` revisions in `flake.lock` and `lake-manifest.json` match."""

from __future__ import annotations

import json
import sys


def main(argv: list[str]) -> int:
    if len(argv) not in (0, 2):
        print("usage: check-deps.py [FLAKE_LOCK LAKE_MANIFEST]", file=sys.stderr)
        return 2
    flake_lock_path = argv[0] if argv else "flake.lock"
    manifest_path = argv[1] if argv else "lake-manifest.json"

    with open(flake_lock_path, "r", encoding="utf-8") as fh:
        flake_lock = json.load(fh)
    nodes = flake_lock.get("nodes") or {}
    root_name = flake_lock.get("root", "root")
    root_inputs = (nodes.get(root_name) or {}).get("inputs") or {}
    plausible_node_key = root_inputs.get("plausible", "plausible")
    if isinstance(plausible_node_key, list):
        plausible_node_key = plausible_node_key[-1]
    flake_rev = ((nodes.get(plausible_node_key) or {}).get("locked") or {}).get("rev")

    with open(manifest_path, "r", encoding="utf-8") as fh:
        manifest = json.load(fh)
    manifest_rev = None
    for pkg in manifest.get("packages") or []:
        if pkg.get("name") == "plausible":
            manifest_rev = pkg.get("rev")
            break

    if not flake_rev or not manifest_rev:
        print(
            f"error: missing plausible rev (flake.lock={flake_rev!r}, lake-manifest.json={manifest_rev!r})",
            file=sys.stderr,
        )
        return 1
    if flake_rev != manifest_rev:
        print(
            f"error: plausible rev mismatch: flake.lock has {flake_rev}, lake-manifest.json has {manifest_rev}",
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
