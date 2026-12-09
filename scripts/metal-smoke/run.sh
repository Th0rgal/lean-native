#!/usr/bin/env bash
# Run from a checkout on a Mac with a Metal 3 device and the pinned Lean toolchain.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
xcrun --find swiftc >/dev/null
lake build LeanNative.Metal.MapLowerProofs
lake env lean --run scripts/metal-smoke/Emit.lean "$work/map.metal"
git rev-parse HEAD
shasum -a 256 "$work/map.metal"
xcrun swiftc scripts/metal-smoke/Run.swift -o "$work/check-map"
"$work/check-map" "$work/map.metal"
