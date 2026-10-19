#!/usr/bin/env bash
set -euo pipefail

if [[ ${1:-core} != core || $# -gt 1 ]]; then
  echo "usage: $0 [core]" >&2
  exit 2
fi

# The complete remaining library is the ordinary TinyMemory implementation.
lake build
