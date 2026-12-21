#!/bin/sh
set -eu

# Usage: verify.sh [--six] [path/to/formal-papers]
# --plan prints the same ordered sources for the parallel Modal runner.
here=$(CDPATH= cd -- "$(dirname "$0")" && pwd)
src=$here/..
audit=SurfaceAudit
if [ "${1:-}" = --six ]; then audit=SixAudit; shift; fi

# This project uses one module per file and one import per line. Visit
# the requested audit last. The full audit must cover all of paperlib.
plan() (
  cd "$src"
  LC_ALL=C awk -v root="$audit" '
    function fail(msg) { print msg > "/dev/stderr"; failed = 1; exit 1 }
    function visit(m, i) {
      if (done[m]) return
      if (active[m]) fail("Import cycle at " m)
      if (!(m in file)) fail("Missing project module " m)
      active[m] = 1
      for (i = 1; i <= n[m]; i++) visit(dep[m,i])
      active[m] = 0
      done[m] = 1
      print file[m]
    }
    FNR == 1 {
      m = FILENAME
      sub(/^.*\//, "", m)
      sub(/\.lean$/, "", m)
      if (m in file) fail("Duplicate project module " m)
      file[m] = FILENAME
    }
    $1 == "import" || ($1 == "public" && $2 == "import") {
      d = ($1 == "import" ? $2 : $3)
      if (d !~ /^(Mathlib|PaperLib|TauCeti|Lean)\./) {
        n[m]++
        dep[m,n[m]] = d
      }
    }
    END {
      if (failed) exit 1
      visit(root)
      if (root == "SurfaceAudit")
        for (m in file)
          if (file[m] ~ /^paperlib\// && !done[m]) fail("Not audited: " m)
    }' ./*.lean paperlib/*.lean
)

if [ "$#" -eq 1 ] && [ "$1" = --plan ]; then plan; exit; fi
if [ "$#" -eq 1 ]; then
  cd "$1"
  pin=73c76b4ba5589d4214cc55baeacc7d3984d29c86
  [ "$(git rev-parse HEAD)" = "$pin" ] || {
    echo "Expected formal-papers v4.36.0 ($pin)" >&2
    exit 1
  }
  set --
  if [ "$audit" = SixAudit ]; then set -- --six; fi
  exec lake env sh "$here/verify.sh" "$@"
fi
[ "$#" -eq 0 ] || { echo "Usage: verify.sh [--six] [path/to/formal-papers]" >&2; exit 1; }
case "$(lean --version)" in
  *"version 4.36.0,"*) ;;
  *) echo "Use the Lean 4.36.0 toolchain from formal-papers" >&2; exit 1 ;;
esac
files=$(plan)
work="$src/../.lake/build/matheron-4.36"
if [ "$audit" = SixAudit ]; then work="$work-six"; fi
mkdir -p "$work"
export LEAN_PATH="$work:${LEAN_PATH:-}"
for file in $files; do
  mod=${file##*/}
  lean -DwarningAsError=true -R "$src/${file%/*}" -o "$work/${mod%.lean}.olean" "$src/$file"
done
