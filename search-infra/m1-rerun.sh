#!/bin/bash
# Milestone 1 rerun on the latest upstream tree (per the fetch-first workflow).
set -u
export PATH="$HOME/workspace/pequalnp-muse/bin:$HOME/.elan/bin:$PATH"
BASE="$HOME/workspace/pequalnp-muse"
REPO="$BASE/pequalnp-proofs"
LOG="$BASE/search-infra/m1-rerun.log"
exec >>"$LOG" 2>&1
echo "=== m1 rerun start $(date -Is) ==="
cd "$REPO" || exit 1
git checkout -q main || { echo "checkout main FAILED"; exit 1; }
git fetch -q upstream main || { echo "fetch FAILED"; exit 1; }
git merge -q --ff-only upstream/main || { echo "ff-merge FAILED"; exit 1; }
git log --oneline -1
tools/pnp.sh setup 2>&1 | tail -2
rm -f "$BASE/search-infra/work/A.done" "$BASE/search-infra/work/B.done"
"$BASE/search-infra/m1-repro.sh"
echo "=== m1 rerun end $(date -Is) ==="
