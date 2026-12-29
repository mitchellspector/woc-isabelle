#!/bin/sh
# Stage 5 replay revision 1. All sessions, including Pure and ZF, must
# contain their full proofs for the transitive proof audits.
set -eu
cd "$(dirname "$0")"
if [ -n "${ISABELLE_BIN:-}" ]; then
  isa="$ISABELLE_BIN"
elif [ -x /Applications/Isabelle2026.app/bin/isabelle ]; then
  isa=/Applications/Isabelle2026.app/bin/isabelle
elif command -v isabelle >/dev/null 2>&1; then
  isa=isabelle
else
  echo "Set ISABELLE_BIN to the full path of the Isabelle2026 executable." >&2
  exit 1
fi

"$isa" version
# A project-specific identifier leaves the ordinary Isabelle user heaps alone.
export ISABELLE_IDENTIFIER=Isabelle2026-WOC-Stage5
case "$#" in
  0) set -- -f ;;
  1) if [ "$1" = "--incremental" ]; then set --; else echo "Usage: sh build.sh [--incremental]" >&2; exit 2; fi ;;
  *) echo "Usage: sh build.sh [--incremental]" >&2; exit 2 ;;
esac

"$isa" build "$@" -v -o build_thorough=true -o record_proofs=2 -o prune_proofs=false \
  -o skip_proofs=false -o quick_and_dirty=false -o threads=5 \
  -d WOC_Stage4/WOC_Isabelle -d WOC_Stage4/WOC_Supplements -D WOC_Stage5
echo "SUCCESS: WOC, WOC_Supplements and WOC_Stage5 with full proof recording."
