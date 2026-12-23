#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lake build Leanassay Examples
exec python3 scripts/update-expected.py "$@"
