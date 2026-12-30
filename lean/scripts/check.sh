#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
# version 0.30 - Verify the library and report the assumptions of all nine numbered results.
set -euo pipefail
cd "$(dirname "$0")/.."

if [[ ${1:-} == --test ]]; then
  bash -n "$0"
  test -s comparator.json && test -s RegistryChallenge.lean && test -s PrintAxioms.lean
  exit
fi
lake build Finn RegistrySolution
lake env lean PrintAxioms.lean

# The comparison challenge deliberately omits the five proofs.
if grep -rnE '^[[:space:]]*((private|public|protected|noncomputable)[[:space:]]+)*axiom\b|\b(sorry|sorryAx|admit|native_decide)\b' \
    --include='*.lean' Finn/ Finn.lean RegistrySolution.lean PrintAxioms.lean; then
  echo "Unproved declaration or disallowed proof method found" >&2
  exit 1
else
  code=$?
  [[ $code -eq 1 ]] || exit "$code"
fi
echo "Library build and source checks passed"
