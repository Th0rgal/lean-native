#!/usr/bin/env bash
# Wave 1 hybrid coverage census over a built Lean project.
#
# usage: scripts/wave1_census.sh <project-root> <out.jsonl> <src-dir-or-file>...
#
# Runs `lean-native census` on every `.lean` module under each argument (relative to
# <project-root>, which must already be built with `lake build`), 3 modules at a time with a
# 45 s per-module timeout, and writes one JSON object per module to <out.jsonl>. A module that
# times out in the parallel pass is retried once on its own with the same timeout (`"retried":
# true`); a module that still times out or fails to elaborate is recorded with an `error` field,
# never dropped. Elaboration messages and `#eval` output share stdout with the census JSON, so the
# last JSON object carrying a `module` key is taken as the result; if there is none the module is
# recorded with an error, and the run fails if the row count differs from the file count.
set -euo pipefail

root="$(cd "$1" && pwd)"; out="$2"; shift 2
bin="${LEAN_NATIVE_BIN:-$(cd "$(dirname "$0")/.." && pwd)/.lake/build/bin/lean-native}"
jobs="${CENSUS_JOBS:-3}"; per="${CENSUS_TIMEOUT:-45}"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT

cd "$root"
for d in "$@"; do find "$d" -name '*.lean' -type f; done | sort -u > "$tmp/files"

# census_one <file> <retried>: writes "$tmp/<key>.line"; exit status 124 on timeout.
census_one() {
  local f="$1" retried="$2" mod key start end rc=0
  mod="${f%.lean}"; mod="${mod//\//.}"
  key="$(printf %s "$mod" | tr -c "A-Za-z0-9._" _)"
  start=$(date +%s.%N)
  timeout "$per" "$bin" census "$f" --module "$mod" > "$tmp/$key.json" 2> "$tmp/$key.err" || rc=$?
  end=$(date +%s.%N)
  if [ "$rc" -ne 0 ]; then
    printf '{"module":"%s","error":"exit %s"}\n' "$mod" "$rc" > "$tmp/$key.json"
  fi
  python3 -I -c '
import json, sys
o = {"module": sys.argv[6], "error": "unparseable census output"}
for line in reversed(open(sys.argv[1]).read().splitlines()):
    try:
        cand = json.loads(line)
    except ValueError:
        continue
    if isinstance(cand, dict) and "module" in cand:
        o = cand
        break
o["file"] = sys.argv[2]
o["seconds"] = round(float(sys.argv[3]) - float(sys.argv[4]), 2)
if sys.argv[5] == "1":
    o["retried"] = True
print(json.dumps(o))' "$tmp/$key.json" "$f" "$end" "$start" "$retried" "$mod" > "$tmp/$key.line"
  [ "$rc" -ne 124 ] || echo "$f" >> "$tmp/timeouts.$retried"
}
export -f census_one
export bin per tmp

xargs -a "$tmp/files" -P "$jobs" -I{} bash -c 'census_one "$1" 0' _ {}
if [ -f "$tmp/timeouts.0" ]; then
  while read -r f; do census_one "$f" 1; done < "$tmp/timeouts.0"
fi
cat "$tmp"/*.line > "$out"
if [ "$(wc -l < "$out")" -ne "$(wc -l < "$tmp/files")" ]; then
  echo "[census] FAIL: $(wc -l < "$tmp/files") source files but $(wc -l < "$out") census rows" >&2
  exit 1
fi
echo "[census] $(wc -l < "$out") modules -> $out"
