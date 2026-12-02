#!/usr/bin/env bash
# Run from the root of your EXISTING Mathlib Lake project.
# These six new files import only Mathlib, so old local patches are not overwritten.
set -euo pipefail
here="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p "$here/check-logs"
for f in MazyaDirectRestricted MazyaDirectCotlar MazyaDirectMaximal MazyaDirectAtomic MazyaDirectInterpolation MazyaDirectTarget; do
  printf '\n=== %s ===\n' "$f"
  lake env lean "$here/$f.lean" 2>&1 | tee "$here/check-logs/$f.log"
  if grep -Eq 'sorryAx|declaration uses .sorry.' "$here/check-logs/$f.log"; then
    echo "Rejected: unproved declaration detected in $f" >&2
    exit 1
  fi
done
printf '\nAll six new modules checked. This does NOT yet prove Problem60Goal.\n'
